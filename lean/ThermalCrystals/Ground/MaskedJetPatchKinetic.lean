import ThermalCrystals.Ground.MaskedJetBudgetInterface
import ThermalCrystals.Ground.FieldWeightedJetStatements
import ThermalCrystals.Ground.MovingSmearFieldBasic
import ThermalCrystals.Ground.ShellRadialPacket
import ThermalCrystals.Ground.ShellFamilyGates
import ThermalCrystals.Ground.ColdCountCalibratedComparison
import ThermalCrystals.Ground.ColdCountCoreShape
import ThermalCrystals.Ground.GroundLocalBudgetKinetic
import ThermalCrystals.Ground.GroundLocalBudgetPair
import ThermalCrystals.GibbsFarFieldTagged
import ThermalCrystals.ShellPoleHardy
import ThermalCrystals.SharedTaggedHessianShortTagCost
import ThermalCrystals.SharedTaggedHessianWindows
import ThermalCrystals.SharedCountCalibratedSlater

/-!
# Fixed-patch localized kinetic bounds for masked hole-spectator columns

First half of Layer A (arbitrary `Z ≥ 0` nuclear or interstitial centre `c : Phys`):
from `JetPatchMomentInputs` on a masked column `z` with hole `radialCoreBall S c b` (`4 * r_η ≤ b`,
`ChartFits S (8 * b)`), establishes uniform fixed-patch `(1 + N_patch)`-weighted and unweighted
spectator kinetic energy bounds around every physical patch centre `y₀ : Phys`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff InnerProductSpace BigOperators ComplexConjugate

namespace ThermalCrystals.Ground.FieldWeightedJets

open PhysicalBoundary GateKinetic Transport LocalBudget RadialCountGate BlobBudget
open PhysicalSpectator TaggedHessian ShellExcision

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant :=
  ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-! ## 1. Chart geometry, single-source field energy, and packet-avoiding collar interval -/

theorem greenInjectivityRadius_gt_of_chartFits {S : Lattice} {b : ℝ}
    (hfit : ChartFits S (8 * b)) :
    16 * b < greenInjectivityRadius S := by
  obtain ⟨_, ⟨m, hm, heq⟩, _⟩ := greenInjectivityRadius_spec S
  have hgap := chartFits_gap S (8 * b) hfit m hm
  change 4 * (8 * b) < ‖greenLatticeVector S m‖ at hgap
  linarith

theorem windowFit_four_mul_of_chartFits {S : Lattice} {b : ℝ}
    (hfit : ChartFits S (8 * b)) :
    WindowFit S (4 * b) where
  fit := by
    have h := greenInjectivityRadius_gt_of_chartFits hfit
    linarith
  coord v hv d :=
    chartFits_abs_lt_half hfit (hv.trans (by linarith [norm_nonneg v])) d

theorem windowFit_of_le_four_mul {S : Lattice} {b a : ℝ}
    (hfit : ChartFits S (8 * b)) (ha : a ≤ 4 * b) :
    WindowFit S a where
  fit := by
    have h16 := greenInjectivityRadius_gt_of_chartFits hfit
    linarith
  coord v hv d :=
    (windowFit_four_mul_of_chartFits hfit).coord v (hv.trans (by linarith)) d

private theorem smearedCharge_singleton (S : Lattice) (η : NeutralSmear)
    (q : ℝ) (z₀ θ : Cell) :
    smearedCharge S η [(q, z₀)] θ = q * periodizedSmear S η.profile (θ - z₀) := by
  simp [smearedCharge]

private theorem smearedPotential_singleton (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (q : ℝ) (z₀ θ : Cell) :
    smearedPotential S G η [(q, z₀)] θ =
      q * smearedPotential S G η [(1, (0 : Cell))] (θ - z₀) := by
  unfold smearedPotential
  simp only [smearedCharge_singleton, sub_zero, one_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hsub : θ - y - z₀ = θ - z₀ - y := by abel
  rw [hsub]
  ring

private theorem cellMeasure_integral_eq (S : Lattice) (f : Cell → ℝ) :
    (∫ θ, f θ ∂cellMeasure S) = S.vol * ∫ θ, f θ ∂μcell := by
  rw [cellMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ S.vol from abs_nonneg _), smul_eq_mul]

/-- Total torus Dirichlet field energy of a single smeared charge `(q, z₀)`. -/
theorem single_source_torus_fieldEnergy_eq (S : Lattice) {G : Cell → ℝ}
    (hG : IsPeriodicGreen S G) (η : NeutralSmear) (q : ℝ) (z₀ : Cell) :
    (∫ θ, ‖neutralField S G η [(q, z₀)] θ‖ ^ 2 ∂cellMeasure S) =
      4 * Real.pi * q ^ 2 * symmetricSmearPair S G η 0 := by
  rw [dirichletFieldEnergy_list S hG η [(q, z₀)]]
  have hpoint (θ : Cell) :
      smearedCharge S η [(q, z₀)] θ * smearedPotential S G η [(q, z₀)] θ =
        q ^ 2 * (periodizedSmear S η.profile ((θ - z₀) - toCell (toCoord S (0 : Phys))) *
          smearedPotential S G η [(1, (0 : Cell))] (θ - z₀)) := by
    have hz0 : toCell (toCoord S (0 : Phys)) = 0 := by
      change toCell (S.A⁻¹.mulVec (0 : Fin 3 → ℝ)) = 0
      rw [Matrix.mulVec_zero]
      rfl
    rw [smearedCharge_singleton, smearedPotential_singleton, hz0, sub_zero]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hshift :
      (∫ θ, periodizedSmear S η.profile ((θ - z₀) - toCell (toCoord S (0 : Phys))) *
          smearedPotential S G η [(1, (0 : Cell))] (θ - z₀) ∂cellMeasure S) =
        restoredSelf S G η 0 := by
    unfold restoredSelf
    rw [cellMeasure_integral_eq, cellMeasure_integral_eq]
    refine congrArg (S.vol * ·) ?_
    exact integral_sub_right_eq_self
      (fun θ : Cell => periodizedSmear S η.profile (θ - toCell (toCoord S (0 : Phys))) *
        smearedPotential S G η [(1, (0 : Cell))] θ) z₀
  have hself0 : symmetricSmearPair S G η 0 = restoredSelf S G η 0 := by
    have h0 : toCell (toCoord S (0 : Phys)) = 0 := by
      change toCell (S.A⁻¹.mulVec (0 : Fin 3 → ℝ)) = 0
      rw [Matrix.mulVec_zero]
      rfl
    simpa [h0] using symmetricSmearPair_at_physical S hG η 0
  rw [hshift, ← hself0]
  ring

/-- On any ball `closedBall v₀ R` with `R ≤ 16 * b` inside a `ChartFits S (8 * b)` supercell,
the local `WardShell.fieldEnergy` of any charge list `X` is bounded by the full torus field
integral `∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂cellMeasure S`. -/
theorem fieldEnergy_closedBall_le_torus_of_chartFits {S : Lattice} {b R : ℝ}
    (hfit : ChartFits S (8 * b)) (hR : R ≤ 16 * b)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (p : Fin 3 → ℝ) (v₀ : Phys) :
    WardShell.fieldEnergy (closedBall v₀ R) (smearChart S G η X p) ≤
      ∫ θ, ‖neutralField S G η X θ‖ ^ 2 ∂cellMeasure S := by
  rcases lt_or_ge R 0 with hRneg | hR0
  · have hemp : closedBall v₀ R = ∅ := closedBall_eq_empty.mpr hRneg
    rw [WardShell.fieldEnergy, hemp, Measure.restrict_empty, integral_zero_measure]
    exact integral_nonneg fun _ => sq_nonneg _
  let c₀ : Phys := fromCoord S p + v₀
  let F : Cell → ℝ := fun θ => ‖neutralField S G η X θ‖ ^ 2
  have hF_cont : Continuous F := ((neutralField_continuous S hG η X).norm).pow 2
  have hcell_cont : Continuous (fun x : Phys => F (cellPoint S x)) :=
    hF_cont.comp (continuous_cellPoint S)
  have hchart_eq (v : Phys) :
      ‖gradient (smearChart S G η X p) v‖ ^ 2 = F (cellPoint S (fromCoord S p + v)) := by
    have hgrad := smeared_chart_gradient S hG η X p v
    unfold smearChart
    rw [hgrad, norm_neg]
    have hcell : toCell (p + toCoord S v) = cellPoint S (fromCoord S p + v) := by
      unfold cellPoint
      have hlin : toCoord S (fromCoord S p + v) = toCoord S (fromCoord S p) + toCoord S v := by
        unfold toCoord
        rw [WithLp.ofLp_add, Matrix.mulVec_add]
      rw [hlin, toCoord_fromCoord]
    rw [hcell]
  have hshift_int :
      WardShell.fieldEnergy (closedBall v₀ R) (smearChart S G η X p) =
        ∫ x in closedBall c₀ R, F (cellPoint S x) := by
    unfold WardShell.fieldEnergy
    simp_rw [hchart_eq]
    have hmp : MeasurePreserving (fun v : Phys => fromCoord S p + v) volume volume :=
      measurePreserving_add_left volume (fromCoord S p)
    have hemb : MeasurableEmbedding (fun v : Phys => fromCoord S p + v) :=
      (Homeomorph.addLeft (fromCoord S p)).measurableEmbedding
    have himg : (fun v : Phys => fromCoord S p + v) '' closedBall v₀ R = closedBall c₀ R := by
      ext x
      simp only [mem_image, mem_closedBall, dist_eq_norm, c₀]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hsub : fromCoord S p + v - (fromCoord S p + v₀) = v - v₀ := by abel
        rwa [hsub]
      · intro hx
        refine ⟨x - fromCoord S p, ?_, by abel⟩
        have hsub : x - fromCoord S p - v₀ = x - (fromCoord S p + v₀) := by abel
        rwa [hsub]
    rw [← himg]
    exact (hmp.setIntegral_image_emb hemb (fun x => F (cellPoint S x)) (closedBall v₀ R)).symm
  rw [hshift_int]
  have hR' : R ≤ 2 * (8 * b) := by linarith
  have hsub_reg : closedBall c₀ R ⊆ hardyChartRegion S (centredChart S c₀) :=
    (closedBall_subset_closedBall hR').trans (closedBall_subset_chartRegion hfit c₀)
  have hreg_int :
      (∫ θ, F θ ∂cellMeasure S) =
        ∫ x in hardyChartRegion S (centredChart S c₀), F (cellPoint S x) := by
    have hcomp := integral_comp_chartPoint S c₀ hcell_cont
    simpa only [cellPoint_chartPoint] using hcomp
  rw [hreg_int]
  exact setIntegral_mono_set (integrableOn_chartRegion S (centredChart S c₀) hcell_cont)
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub_reg)

/-- Single-charge local `fieldEnergy` bound on any `closedBall v₀ R` (`R ≤ 16 * b`). -/
theorem single_source_fieldEnergy_le_of_chartFits {S : Lattice} {b R : ℝ}
    (hfit : ChartFits S (8 * b)) (hR : R ≤ 16 * b)
    {G : Cell → ℝ} (hG : IsPeriodicGreen S G) (η : NeutralSmear)
    (q : ℝ) (z₀ : Cell) (p : Fin 3 → ℝ) (v₀ : Phys) :
    WardShell.fieldEnergy (closedBall v₀ R) (smearChart S G η [(q, z₀)] p) ≤
      4 * Real.pi * q ^ 2 * symmetricSmearPair S G η 0 :=
  (fieldEnergy_closedBall_le_torus_of_chartFits hfit hR hG η [(q, z₀)] p v₀).trans_eq
    (single_source_torus_fieldEnergy_eq S hG η q z₀)

/-- Packet-avoiding collar sub-interval: for any centres `c y₀ : Phys` in a `ChartFits S (8 * b)`
supercell (`0 < b`), one of `lo = b` or `lo = (3 / 2) * b` gives an interval `[lo, lo + b / 4] ⊆
[b, (7 / 4) * b]` whose `b / 16`-fattened spherical shell around `y₀` is completely disjoint from
the projected hole packet ball `radialCoreBall S c (b / 32)`. -/
theorem exists_packet_avoiding_collar_interval {S : Lattice} {b : ℝ}
    (hb : 0 < b) (hfit : ChartFits S (8 * b)) (c y₀ : Phys) :
    ∃ lo : ℝ, b ≤ lo ∧ lo + b / 4 ≤ (7 / 4 : ℝ) * b ∧
      ∀ x ∈ closedBall y₀ (3 * b),
        cellPoint S x ∈ radialCoreBall S c (b / 32) →
        ¬ (lo - b / 16 ≤ ‖x - y₀‖ ∧ ‖x - y₀‖ ≤ lo + b / 4 + b / 16) := by
  by_cases hhit : ∃ x₁ ∈ closedBall y₀ (3 * b),
      cellPoint S x₁ ∈ radialCoreBall S c (b / 32) ∧
      b - b / 16 ≤ ‖x₁ - y₀‖ ∧ ‖x₁ - y₀‖ ≤ b + b / 4 + b / 16
  · obtain ⟨x₁, hx₁_ball, hx₁_pkt, _, hx₁_hi⟩ := hhit
    refine ⟨(3 / 2 : ℝ) * b, by linarith, by linarith, fun x₂ hx₂_ball hx₂_pkt hband => ?_⟩
    obtain ⟨v₁, hv₁, hproj₁⟩ := hx₁_pkt
    obtain ⟨v₂, hv₂, hproj₂⟩ := hx₂_pkt
    rw [mem_closedBall, dist_eq_norm] at hx₁_ball hx₂_ball hv₁ hv₂
    have heq_cell : toCell (toCoord S ((x₂ - x₁) - (v₂ - v₁))) = 0 := by
      have hlin : toCoord S ((x₂ - x₁) - (v₂ - v₁)) =
          (toCoord S x₂ - toCoord S x₁) - (toCoord S v₂ - toCoord S v₁) := by
        unfold toCoord
        simp only [WithLp.ofLp_sub, Matrix.mulVec_sub]
      rw [hlin]
      have h1 : toCell (toCoord S v₁) = toCell (toCoord S x₁) := hproj₁
      have h2 : toCell (toCoord S v₂) = toCell (toCoord S x₂) := hproj₂
      change (toCell (toCoord S x₂) - toCell (toCoord S x₁)) -
        (toCell (toCoord S v₂) - toCell (toCoord S v₁)) = 0
      rw [h1, h2, sub_self]
    obtain ⟨m, hm_coord⟩ : ∃ m : Fin 3 → ℤ,
        toCoord S ((x₂ - x₁) - (v₂ - v₁)) = fun i => (m i : ℝ) := by
      choose m hm using fun i : Fin 3 =>
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (congrFun heq_cell i)
      exact ⟨m, funext fun i => by simpa [one_mul] using (hm i).symm⟩
    have hvec : (x₂ - x₁) - (v₂ - v₁) = fromCoord S (fun i => (m i : ℝ)) := by
      rw [← hm_coord, fromCoord_toCoord]
    have hnorm_diff : ‖(x₂ - x₁) - (v₂ - v₁)‖ ≤ 7 * b := by
      have h1 : ‖x₂ - x₁‖ ≤ 6 * b := by
        calc ‖x₂ - x₁‖ = ‖(x₂ - y₀) - (x₁ - y₀)‖ := by congr 1; abel
          _ ≤ ‖x₂ - y₀‖ + ‖x₁ - y₀‖ := norm_sub_le _ _
          _ ≤ 6 * b := by linarith
      have h2 : ‖v₂ - v₁‖ ≤ b / 16 := by
        calc ‖v₂ - v₁‖ = ‖(v₂ - c) - (v₁ - c)‖ := by congr 1; abel
          _ ≤ ‖v₂ - c‖ + ‖v₁ - c‖ := norm_sub_le _ _
          _ ≤ b / 16 := by linarith
      exact (norm_sub_le _ _).trans (by linarith)
    have hm0 : m = 0 := by
      by_contra hne
      have hgap := chartFits_gap S (8 * b) hfit m hne
      rw [← hvec] at hgap
      linarith
    have hx_eq_v : x₂ - x₁ = v₂ - v₁ := by
      rw [hm0] at hvec
      simp only [Pi.zero_apply, Int.cast_zero] at hvec
      have hz : fromCoord S (fun _ : Fin 3 => (0 : ℝ)) = 0 := by
        change WithLp.toLp 2 (S.A.mulVec (0 : Fin 3 → ℝ)) = 0
        rw [Matrix.mulVec_zero]
        rfl
      rw [hz] at hvec
      exact sub_eq_zero.mp hvec
    have hx_dist : ‖x₂ - x₁‖ ≤ b / 16 := by
      rw [hx_eq_v]
      calc ‖v₂ - v₁‖ = ‖(v₂ - c) - (v₁ - c)‖ := by congr 1; abel
        _ ≤ ‖v₂ - c‖ + ‖v₁ - c‖ := norm_sub_le _ _
        _ ≤ b / 16 := by linarith
    have htri : ‖x₂ - y₀‖ ≤ ‖x₂ - x₁‖ + ‖x₁ - y₀‖ := by
      calc ‖x₂ - y₀‖ = ‖(x₂ - x₁) + (x₁ - y₀)‖ := by congr 1; abel
        _ ≤ ‖x₂ - x₁‖ + ‖x₁ - y₀‖ := norm_add_le _ _
    linarith [hband.1]
  · push Not at hhit
    exact ⟨b, le_rfl, by linarith, fun x hx hpkt hband => by
      linarith [hhit x hx hpkt hband.1, hband.2]⟩

/-! ## 2. Single-slice gated residual form identity & arbitrary-`Z ≥ 0` empty-hole reinsertion -/

/-- Single-slice gated form identity: for any `H²` slice `w` satisfying the
hole-spectator residual equation `R_w = K_n w + (jetHoleCoulomb - E₀) w` a.e. and any real smooth
spectator gate `g : Rep n` (`G : Derivatives S g`), the gated hole form equals
`Re ⟪g w, g R_w⟫ + ½ ∑_{i, d} ‖(∂_{i, d} g) w‖ ^ 2`. -/
theorem slice_holeForm_mult_of_residual {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (z₀ : Cell)
    (w R_w : SpaceSpinL2 (Λ.supercell l hl) (spectators M l))
    (hw : sectorMemH2 (Λ.supercell l hl) w)
    (hres : ∀ᵐ q ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l),
      R_w q = sectorKinOp (Λ.supercell l hl) w hw q +
        ((jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy : ℝ) : ℂ) * w q)
    (g : Rep (spectators M l))
    (G : Derivatives (Λ.supercell l hl) g) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let u := mult S g w
    Integrable (fun q => (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖u q‖ ^ 2)
        (fermionConfigMeasure S n) ∧
      (sectorKin S u u).re +
        (∫ q, (jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy) * ‖u q‖ ^ 2
          ∂fermionConfigMeasure S n) =
        (inner ℂ u (mult S g R_w)).re +
          (1 / 2 : ℝ) * ∑ i : Fin n, ∑ d : Fin 3, ‖mult S (G.d i d) w‖ ^ 2 := by
  intro S n u
  obtain ⟨hu2, hK⟩ := GateKinetic.graph_mult S G w hw
  let H : SpaceSpinL2 S n := mult S g R_w + correction S G w
  let V : SectorConfig n → ℝ := fun q => jetHoleCoulomb M l hl E.cell.green z₀ q - E.groundEnergy
  have hH_ae : ∀ᵐ q ∂fermionConfigMeasure S n,
      H q = sectorKinOp S u hu2 q + (V q : ℂ) * u q := by
    have hK_ae : ⇑(sectorKinOp S u hu2) =ᵐ[fermionConfigMeasure S n]
        ⇑(mult S g (sectorKinOp S w hw) + correction S G w) := by
      rw [hK]
    filter_upwards [Lp.coeFn_add (mult S g R_w) (correction S G w), hK_ae,
      Lp.coeFn_add (mult S g (sectorKinOp S w hw)) (correction S G w),
      mult_ae S g R_w, mult_ae S g (sectorKinOp S w hw), mult_ae S g w, hres]
      with q hHa hKa hKadd hR hKw huq hresq
    change (mult S g R_w + correction S G w) q = _
    rw [hHa, Pi.add_apply, hKa, hKadd, Pi.add_apply, hR, hKw, huq, hresq]
    dsimp only [V]
    ring
  obtain ⟨hint, hsplit⟩ := graph_form_split V u H hu2 hH_ae
  refine ⟨hint, ?_⟩
  rw [hsplit]
  change (inner ℂ u (mult S g R_w + correction S G w)).re = _
  rw [inner_add_right, Complex.add_re, GateKinetic.correction_pair S G w hw]

/-- Uniform fixed-radius empty-hole radial packet profile on Euclidean space `Phys`:
for any `0 < b`, constructs a smooth radial unit-`L²` function `ψ : Phys → ℝ` supported inside the
closed annulus `radialBand` contained in `ball 0 (b / 32)` together with its associated
`NeutralSmear` `η_pkt` (`η_pkt.profile x = ψ x ^ 2`, `GreenSmear (b / 32) η_pkt.profile`) and
kinetic constant, chosen from `(Λ, M, b)` alone before `(l, hl, E, c, z)`. -/
theorem exists_holePacket_profile {Λ : Lattice} (M : NeutralMotif Λ) {b : ℝ} (hb : 0 < b) :
    ∃ (A_pkt : Set Phys) (ψ_pkt : Phys → ℝ) (η_pkt : NeutralSmear) (C_ins : ℝ),
      0 ≤ C_ins ∧
      IsClosed A_pkt ∧
      A_pkt ⊆ ball (0 : Phys) (b / 32) ∧
      ContDiff ℝ ∞ ψ_pkt ∧
      (∀ x y : Phys, ‖x‖ = ‖y‖ → ψ_pkt x = ψ_pkt y) ∧
      Function.support ψ_pkt ⊆ A_pkt ∧
      (∫ x, ψ_pkt x ^ 2) = 1 ∧
      (∀ x, η_pkt.profile x = ψ_pkt x ^ 2) ∧
      GreenSmear (b / 32) η_pkt.profile ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ (z₀ : Cell) {f : OneMode (Λ.supercell l hl)}
          (_ : IsRadialPacket (Λ.supercell l hl) z₀ (b / 32) (fun x => ψ_pkt x ^ 2) f)
          (H : sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) f)),
          (inner ℂ f (probeKinOp (Λ.supercell l hl) f H)).re =
            (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x, (packetAxisDerivative ψ_pkt j x) ^ 2 →
          ∀ (u : SpaceSpinL2 (Λ.supercell l hl) (spectators M l)),
            sectorMemH2 (Λ.supercell l hl) u →
            ∀ (Y : SpaceSpinL2 (Λ.supercell l hl) (spectators M l + 1)),
              (Y =ᵐ[fermionConfigMeasure (Λ.supercell l hl) (spectators M l + 1)]
                fun q => (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) *
                  insertMode (Λ.supercell l hl) (spectators M l) f u q) →
              (inner ℂ f (probeKinOp (Λ.supercell l hl) f H)).re * ‖u‖ ^ 2 +
                  (inner ℂ (insertMode (Λ.supercell l hl) (spectators M l) f u) Y).re ≤
                (∫ q, jetHoleCoulomb M l hl G z₀ q * ‖u q‖ ^ 2
                    ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l)) +
                  C_ins * ‖u‖ ^ 2 := by
  classical
  let _ := M.fintypeSite
  let r_p : ℝ := b / 32
  have hr_p : 0 < r_p := by dsimp [r_p]; positivity
  let s : ℝ := b / 64
  let w : ℝ := b / 256
  have hw : 0 < w := by dsimp [w]; positivity
  have hsw : w < s := by dsimp [w, s]; linarith
  let A_pkt : Set Phys := {x : Phys | |‖x‖ - s| ≤ w}
  have hA_closed : IsClosed A_pkt :=
    isClosed_le (continuous_norm.sub continuous_const).abs continuous_const
  have hA_sub : A_pkt ⊆ ball (0 : Phys) r_p := by
    intro x hx
    change |‖x‖ - s| ≤ w at hx
    rw [mem_ball_zero_iff]
    dsimp [s, w, r_p] at hx ⊢
    linarith [(abs_le.mp hx).2]
  let u₀ : Phys → ℝ := annulusBump 0 s w
  have hu₀_sm : ContDiff ℝ ∞ u₀ := annulusBump_smooth 0 hw hsw
  have hu₀_supp : Function.support u₀ ⊆ A_pkt := by
    intro x hx
    by_contra hoff
    exact hx (annulusBump_zero 0 hw (by
      simpa only [sub_zero] using (not_le.mp (show ¬ |‖x‖ - s| ≤ w from hoff)).le))
  have hu₀_cp : HasCompactSupport u₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) r_p)
      (hu₀_supp.trans (hA_sub.trans ball_subset_closedBall))
  have hu₀_sq_int : Integrable (fun x => u₀ x ^ 2) volume :=
    (show Continuous (fun x => u₀ x ^ 2) from hu₀_sm.continuous.pow 2).integrable_of_hasCompactSupport
      (show HasCompactSupport ((fun t : ℝ => t ^ 2) ∘ u₀) from hu₀_cp.comp_left (by norm_num))
  let N_mass : ℝ := ∫ x, u₀ x ^ 2
  have hN_pos : 0 < N_mass := by
    let x₀ : Phys := s • EuclideanSpace.single 0 (1 : ℝ)
    have hx₀_norm : ‖x₀‖ = s := by
      simp [x₀, norm_smul, EuclideanSpace.single, PiLp.norm_single, abs_of_pos (show 0 < s by dsimp [s]; positivity)]
    have hu₀_x₀ : u₀ x₀ ^ 2 = 1 := by
      have hcore : u₀ x₀ = 1 := annulusBump_core 0 hw (by simp [hx₀_norm]; positivity)
      rw [hcore, one_pow]
    have hcont_sq : Continuous (fun x => u₀ x ^ 2) := hu₀_sm.continuous.pow 2
    have hnhds : {x : Phys | (1 / 2 : ℝ) < u₀ x ^ 2} ∈ 𝓝 x₀ :=
      (isOpen_lt continuous_const hcont_sq).mem_nhds (show (1 / 2 : ℝ) < u₀ x₀ ^ 2 by rw [hu₀_x₀]; norm_num)
    obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    have hvol_pos : 0 < volume.real (ball x₀ ε) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume x₀ hε).ne' measure_ball_lt_top.ne
    have hlow : (1 / 2 : ℝ) * volume.real (ball x₀ ε) ≤ N_mass := by
      calc (1 / 2 : ℝ) * volume.real (ball x₀ ε)
          = ∫ _ in ball x₀ ε, (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in ball x₀ ε, u₀ x ^ 2 :=
            setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne))
              hu₀_sq_int.integrableOn measurableSet_ball fun x hx => (hball_sub hx).le
        _ ≤ N_mass :=
            integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hu₀_sq_int
    nlinarith
  let κ : ℝ := (Real.sqrt N_mass)⁻¹
  let ψ_pkt : Phys → ℝ := fun x => κ * u₀ x
  have hψ_sm : ContDiff ℝ ∞ ψ_pkt := contDiff_const.mul hu₀_sm
  have hψ_rad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ_pkt x = ψ_pkt y := by
    intro x y he
    simp [ψ_pkt, u₀, annulusBump, he]
  have hψ_supp : Function.support ψ_pkt ⊆ A_pkt :=
    fun x hx => hu₀_supp fun h0 => hx (by simp [ψ_pkt, h0])
  have hψ_cp : HasCompactSupport ψ_pkt := hu₀_cp.mul_left
  have hψ_sq_cp : HasCompactSupport (fun x => ψ_pkt x ^ 2) :=
    show HasCompactSupport ((fun t : ℝ => t ^ 2) ∘ ψ_pkt) from hψ_cp.comp_left (by norm_num)
  have hψ_sq_int : Integrable (fun x => ψ_pkt x ^ 2) volume :=
    (show Continuous (fun x => ψ_pkt x ^ 2) from hψ_sm.continuous.pow 2).integrable_of_hasCompactSupport
      hψ_sq_cp
  have hψ_unit : (∫ x, ψ_pkt x ^ 2) = 1 := by
    simp only [ψ_pkt, mul_pow, integral_const_mul]
    change κ ^ 2 * N_mass = 1
    rw [show κ ^ 2 = N_mass⁻¹ by simp [κ, inv_pow, Real.sq_sqrt hN_pos.le],
      inv_mul_cancel₀ hN_pos.ne']
  have hρ_rad : ∀ x y : Phys, ‖x‖ = ‖y‖ → ψ_pkt x ^ 2 = ψ_pkt y ^ 2 :=
    fun x y he => congrArg (· ^ 2) (hψ_rad x y he)
  have hρ_smear : GreenSmear r_p (fun x => ψ_pkt x ^ 2) := by
    refine ⟨hr_p, hψ_sm.pow 2, hρ_rad, fun x => sq_nonneg _, ?_, hψ_sq_int, hψ_unit⟩
    intro x hx
    exact hA_sub (hψ_supp fun h0 => hx (by simp [h0]))
  let η_pkt : NeutralSmear :=
    { profile := fun x => ψ_pkt x ^ 2
      smooth := hρ_smear.smooth
      compact := hψ_sq_cp
      nonneg := hρ_smear.nonneg
      radial := hρ_rad
      mass := hψ_unit }
  let K_pkt : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ x, (packetAxisDerivative ψ_pkt j x) ^ 2
  have hK_nn : 0 ≤ K_pkt :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨G₁, hG₁, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨B_nuc, hB_nuc⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_of_isSmoothCell (smearedPotential_contDiff Λ hG₁ η_pkt (motifCharges M))).continuousOn
  have hvol_pos : 0 < Λ.vol := abs_pos.mpr Λ.det_ne_zero
  let C_bg : ℝ := (M.q : ℝ) * max (pointShortMass η_pkt.profile) 0 / Λ.vol
  let C_ins : ℝ := K_pkt + max B_nuc 0 + C_bg
  have hC_ins_nn : 0 ≤ C_ins := by
    have : 0 ≤ C_bg := by dsimp [C_bg]; positivity
    dsimp [C_ins]
    positivity
  refine ⟨A_pkt, ψ_pkt, η_pkt, C_ins, hC_ins_nn, hA_closed, hA_sub, hψ_sm, hψ_rad,
    hψ_supp, hψ_unit, fun _ => rfl, hρ_smear, ?_⟩
  intro l hl G hG z₀ f hf H hK_eq u hu Y hY
  let S := Λ.supercell l hl
  let n := spectators M l
  let μ₁ := spaceSpinMeasure S
  let μ_n := fermionConfigMeasure S n
  let μ_succ := fermionConfigMeasure S (n + 1)
  let G' := evenGreen hG
  have hG'm : Measurable G' := evenGreen_measurable hG
  have hG'1 : Integrable G' μcell := hG.1.congr (evenGreen_ae hG).symm
  let m_bg : ℝ := pointShortMass (fun x => ψ_pkt x ^ 2) / S.vol
  have hf_norm : Integrable (fun p => ‖f p‖ ^ 2) μ₁ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hu_norm : Integrable (fun q => ‖u q‖ ^ 2) μ_n :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  have hu_norm_eq : ‖u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂μ_n := by
    have h := norm_sq_toLp (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at h
  let Ψ := insertMode S n f u
  have hinner : (inner ℂ Ψ Y).re =
      ∫ q, coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) *
        (‖f (q 0)‖ ^ 2 * ‖u (q ∘ Fin.succ)‖ ^ 2) ∂μ_succ := by
    rw [L2.inner_def]
    change RCLike.re (∫ q, inner ℂ (Ψ q) (Y q) ∂μ_succ) = _
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) Ψ Y)]
    refine integral_congr_ae ?_
    filter_upwards [hY, insertMode_ae S f u] with q hYq hΨq
    change (inner ℂ (Ψ q) (Y q)).re = _
    rw [hYq, show (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) * Ψ q =
      (coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) : ℂ) • Ψ q from rfl,
      inner_smul_right, Complex.re_ofReal_mul]
    change coulomb M l hl G (q ∘ Fin.cast (particles_succ M hl)) *
      RCLike.re (inner ℂ (Ψ q) (Ψ q)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (Ψ q), hΨq, norm_mul, mul_pow]
  have hd := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ₁) (0 : Fin (n + 1))
  let F_raw : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ((∑ k : Fin n, G ((p.2 k).1 - p.1.1)) -
      (∑ j : Fin 3 → Fin l, ∑ a : M.Site, M.charge a * G (p.1.1 - nucleusCell M l hl j a)) +
      spectatorCoulomb M l hl G p.2) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2)
  have hpull : (inner ℂ Ψ Y).re = ∫ p, F_raw p ∂(μ₁.prod μ_n) := by
    rw [hinner, ← hd.integral_comp' F_raw]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [Function.comp_apply, F_raw]
    rw [coulomb_cast_split]
    rfl
  let T₁' : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ∑ k : Fin n, G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2)
  let T₂' : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
      ((M.charge a * (G' (p.1.1 - nucleusCell M l hl j a) * ‖f p.1‖ ^ 2)) * ‖u p.2‖ ^ 2)
  let T₃ : (Cell × Fin 2) × (Fin n → Cell × Fin 2) → ℝ := fun p =>
    ‖f p.1‖ ^ 2 * (spectatorCoulomb M l hl G p.2 * ‖u p.2‖ ^ 2)
  have hqmp_csub (y : Cell) :
      QuasiMeasurePreserving (fun p₁ : Cell × Fin 2 => y - p₁.1) μ₁ μcell := by
    have hm : MeasurePreserving (fun θ : Cell => y + -θ) μcell μcell :=
      (measurePreserving_add_left μcell y).comp (Measure.measurePreserving_neg μcell)
    have hp : QuasiMeasurePreserving Prod.fst μ₁ μcell :=
      ⟨measurable_fst.aemeasurable,
        Measure.quasiMeasurePreserving_fst.absolutelyContinuous.trans
          Measure.smul_absolutelyContinuous⟩
    simpa only [sub_eq_add_neg, Function.comp_def] using hm.quasiMeasurePreserving.comp hp
  have hqmp_rsub (R : Cell) :
      QuasiMeasurePreserving (fun p₁ : Cell × Fin 2 => p₁.1 - R) μ₁ μcell := by
    have hm : MeasurePreserving (fun θ : Cell => θ + -R) μcell μcell :=
      measurePreserving_add_right μcell (-R)
    have hp : QuasiMeasurePreserving Prod.fst μ₁ μcell :=
      ⟨measurable_fst.aemeasurable,
        Measure.quasiMeasurePreserving_fst.absolutelyContinuous.trans
          Measure.smul_absolutelyContinuous⟩
    simpa only [sub_eq_add_neg, Function.comp_def] using hm.quasiMeasurePreserving.comp hp
  have hae_el : ∀ᵐ p ∂(μ₁.prod μ_n), ∀ k : Fin n,
      G ((p.2 k).1 - p.1.1) = G' ((p.2 k).1 - p.1.1) := by
    rw [ae_all_iff]; intro k
    have hqmp : QuasiMeasurePreserving
        (fun p : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => (p.2 k).1 - p.1.1)
        (μ₁.prod μ_n) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop)
        (ae_of_all _ fun p₂ => hqmp_csub (p₂ k).1)
    exact hqmp.ae_eq_comp (evenGreen_ae hG).symm
  have hae_nuc : ∀ᵐ p ∂(μ₁.prod μ_n), ∀ (j : Fin 3 → Fin l) (a : M.Site),
      G (p.1.1 - nucleusCell M l hl j a) = G' (p.1.1 - nucleusCell M l hl j a) := by
    rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro a
    exact ((hqmp_rsub (nucleusCell M l hl j a)).comp
      Measure.quasiMeasurePreserving_fst).ae_eq_comp (evenGreen_ae hG).symm
  have hF_ae : F_raw =ᵐ[μ₁.prod μ_n] fun p => T₁' p - T₂' p + T₃ p := by
    filter_upwards [hae_el, hae_nuc] with p hel hnuc
    have hel' : (∑ k : Fin n, G ((p.2 k).1 - p.1.1)) = ∑ k : Fin n, G' ((p.2 k).1 - p.1.1) :=
      Finset.sum_congr rfl fun k _ => hel k
    have hnuc' : (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
        M.charge a * G (p.1.1 - nucleusCell M l hl j a)) =
        ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * G' (p.1.1 - nucleusCell M l hl j a) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
        congrArg (M.charge a * ·) (hnuc j a)
    dsimp only [F_raw, T₁', T₂', T₃]
    rw [hel', hnuc']
    simp only [sub_mul, add_mul, Finset.sum_mul, mul_assoc]
    ring
  have hT₁_int : Integrable T₁' (μ₁.prod μ_n) :=
    integrable_finsetSum _ fun k _ => hf.integrable_electronic_prod hG'm hG'1 k u
  have hT₂_int : Integrable T₂' (μ₁.prod μ_n) :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      ((hf.integrable_nuclear_slice hG'1 (nucleusCell M l hl j a)).const_mul
        (M.charge a)).mul_prod hu_norm
  have hspec_int : Integrable (fun q => spectatorCoulomb M l hl G q * ‖u q‖ ^ 2) μ_n :=
    integrable_spectatorCoulomb_mul_norm_sq hG u hu
  have hT₃_int : Integrable T₃ (μ₁.prod μ_n) := hf_norm.mul_prod hspec_int
  have hsplit_int : (inner ℂ Ψ Y).re =
      (∫ p, T₁' p ∂(μ₁.prod μ_n)) - (∫ p, T₂' p ∂(μ₁.prod μ_n)) +
        (∫ p, T₃ p ∂(μ₁.prod μ_n)) := by
    rw [hpull, integral_congr_ae hF_ae,
      integral_add (f := fun p => T₁' p - T₂' p) (g := T₃) (hT₁_int.sub hT₂_int) hT₃_int,
      integral_sub hT₁_int hT₂_int]
  have hel_each_int : ∀ k : Fin n,
      Integrable (fun q => G ((q k).1 - z₀) * ‖u q‖ ^ 2) μ_n := fun k => by
    have hmLp := memLp_green_sub_const_mul hG k z₀ u hu
    refine ((L2.integrable_inner (𝕜 := ℂ) u (hmLp.toLp _)).re).congr ?_
    filter_upwards [hmLp.coeFn_toLp] with q hq
    change (inner ℂ (u q) (hmLp.toLp _ q)).re = _
    rw [hq, show (G ((q k).1 - z₀) : ℂ) * u q = (G ((q k).1 - z₀) : ℂ) • u q from rfl,
      inner_smul_right, Complex.re_ofReal_mul]
    change G ((q k).1 - z₀) * RCLike.re (inner ℂ (u q) (u q)) = _
    rw [inner_self_eq_norm_sq (𝕜 := ℂ) (u q)]
  have hel_bound : (∫ p, T₁' p ∂(μ₁.prod μ_n)) ≤
      (∫ q, (∑ k : Fin n, G ((q k).1 - z₀)) * ‖u q‖ ^ 2 ∂μ_n) +
        (n : ℝ) * m_bg * ‖u‖ ^ 2 := by
    rw [integral_finsetSum _ fun k _ => hf.integrable_electronic_prod hG'm hG'1 k u]
    have hk_le : ∀ k : Fin n,
        (∫ p, G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2) ∂(μ₁.prod μ_n)) ≤
          (∫ q, G ((q k).1 - z₀) * ‖u q‖ ^ 2 ∂μ_n) + m_bg * ‖u‖ ^ 2 := by
      intro k
      have hprod_k := hf.integrable_electronic_prod hG'm hG'1 k u
      have hslice_eq : ∀ q : Fin n → Cell × Fin 2,
          (∫ p₁, G' ((q k).1 - p₁.1) * (‖f p₁‖ ^ 2 * ‖u q‖ ^ 2) ∂μ₁) =
            smearPotential S G (fun x => ψ_pkt x ^ 2) ((q k).1 - z₀) * ‖u q‖ ^ 2 := fun q => by
        simp_rw [← mul_assoc]
        rw [integral_mul_const, hf.integral_electronic hG'1,
          smearPotential_congr_ae S (evenGreen_ae hG)]
      rw [integral_prod_symm _ hprod_k, integral_congr_ae (Eventually.of_forall hslice_eq)]
      have hsm_int : Integrable
          (fun q => smearPotential S G (fun x => ψ_pkt x ^ 2) ((q k).1 - z₀) * ‖u q‖ ^ 2) μ_n :=
        hprod_k.integral_prod_right.congr (Eventually.of_forall hslice_eq)
      have hrhs_int : Integrable (fun q => (G ((q k).1 - z₀) + m_bg) * ‖u q‖ ^ 2) μ_n := by
        simp_rw [add_mul]
        exact (hel_each_int k).add (hu_norm.const_mul m_bg)
      calc (∫ q, smearPotential S G (fun x => ψ_pkt x ^ 2) ((q k).1 - z₀) * ‖u q‖ ^ 2 ∂μ_n)
          ≤ ∫ q, (G ((q k).1 - z₀) + m_bg) * ‖u q‖ ^ 2 ∂μ_n := by
            refine integral_mono_ae hsm_int hrhs_int ?_
            filter_upwards [ae_electronic_smearPotential_le hG z₀ hf.1] with q hq
            exact mul_le_mul_of_nonneg_right (hq k) (sq_nonneg _)
        _ = (∫ q, G ((q k).1 - z₀) * ‖u q‖ ^ 2 ∂μ_n) + m_bg * ‖u‖ ^ 2 := by
            simp_rw [add_mul]
            rw [integral_add (hel_each_int k) (hu_norm.const_mul m_bg), integral_const_mul,
              ← hu_norm_eq]
    calc (∑ k : Fin n, ∫ p, G' ((p.2 k).1 - p.1.1) * (‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2) ∂(μ₁.prod μ_n))
        ≤ ∑ k : Fin n, ((∫ q, G ((q k).1 - z₀) * ‖u q‖ ^ 2 ∂μ_n) + m_bg * ‖u‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = (∫ q, (∑ k : Fin n, G ((q k).1 - z₀)) * ‖u q‖ ^ 2 ∂μ_n) +
            (n : ℝ) * m_bg * ‖u‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← integral_finsetSum _ fun k _ => hel_each_int k,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          simp_rw [← Finset.sum_mul]
          ring
  -- Nuclear term for arbitrary Z ≥ 0 centre z₀: equals smearedPotential S G η_pkt (clampedCharges M l hl) z₀ * ‖u‖^2!
  have hnuc_eq : (∫ p, T₂' p ∂(μ₁.prod μ_n)) =
      smearedPotential S G η_pkt (clampedCharges M l hl) z₀ * ‖u‖ ^ 2 := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      ((hf.integrable_nuclear_slice hG'1 (nucleusCell M l hl j a)).const_mul
        (M.charge a)).mul_prod hu_norm]
    have hja : ∀ (j : Fin 3 → Fin l) (a : M.Site),
        (∫ p, (M.charge a * (G' (p.1.1 - nucleusCell M l hl j a) * ‖f p.1‖ ^ 2)) * ‖u p.2‖ ^ 2
          ∂(μ₁.prod μ_n)) =
          (M.charge a * smearPotential S G η_pkt.profile (z₀ - nucleusCell M l hl j a)) *
            ‖u‖ ^ 2 := by
      intro j a
      rw [integral_prod_mul (μ := μ₁) (ν := μ_n)
          (fun p₁ : Cell × Fin 2 => M.charge a * (G' (p₁.1 - nucleusCell M l hl j a) * ‖f p₁‖ ^ 2))
          (fun p₂ : Fin n → Cell × Fin 2 => ‖u p₂‖ ^ 2),
        integral_const_mul, hf.integral_nuclear hG'1,
        smearPotential_congr_ae S (evenGreen_ae hG), ← hu_norm_eq]
    have hsum_ja :
        (∑ j : Fin 3 → Fin l, ∑ a : M.Site,
          M.charge a * smearPotential S G η_pkt.profile (z₀ - nucleusCell M l hl j a)) =
        smearedPotential S G η_pkt (clampedCharges M l hl) z₀ := by
      unfold smearedPotential smearedCharge
      have hG_int : Integrable G (cellMeasure S) := hG.1.smul_measure ENNReal.ofReal_ne_top
      have hper_cont : Continuous (periodizedSmear S η_pkt.profile) :=
        continuous_of_isSmoothCell (periodizedSmear_smooth S η_pkt.smooth η_pkt.compact)
      let F_ja (j : Fin 3 → Fin l) (a : M.Site) (y : Cell) : ℝ :=
        G y * (M.charge a * periodizedSmear S η_pkt.profile (z₀ - y - nucleusCell M l hl j a))
      have hF_ja_int (j : Fin 3 → Fin l) (a : M.Site) : Integrable (F_ja j a) (cellMeasure S) := by
        have hc : Continuous (fun y : Cell =>
            M.charge a * periodizedSmear S η_pkt.profile (z₀ - y - nucleusCell M l hl j a)) :=
          (hper_cont.comp ((continuous_const.sub continuous_id).sub continuous_const)).const_mul _
        obtain ⟨Mp, hMp⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
        exact hG_int.mul_bdd hc.aestronglyMeasurable (ae_of_all _ fun y => hMp y (mem_univ y))
      have hclamped_sum (y : Cell) :
          G y * ((clampedCharges M l hl).map
            fun q => q.1 * periodizedSmear S η_pkt.profile ((z₀ - y) - q.2)).sum =
            ∑ j : Fin 3 → Fin l, ∑ a : M.Site, F_ja j a y := by
        have hs : ((clampedCharges M l hl).map
            fun q => q.1 * periodizedSmear S η_pkt.profile ((z₀ - y) - q.2)).sum =
            ∑ j : Fin 3 → Fin l, ∑ a : M.Site,
              M.charge a * periodizedSmear S η_pkt.profile ((z₀ - y) - nucleusCell M l hl j a) := by
          simp [clampedCharges, nucleusCell, Finset.sum_map_toList, Fintype.sum_prod_type,
            Function.comp_def]
        rw [hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      simp_rw [hclamped_sum]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ => hF_ja_int j a]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun a _ => hF_ja_int j a]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpull_c : (∫ y, F_ja j a y ∂cellMeasure S) =
          M.charge a * ∫ y, G y * periodizedSmear S η_pkt.profile
            (z₀ - y - nucleusCell M l hl j a) ∂cellMeasure S := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [F_ja]; ring)
      rw [hpull_c]
      refine congrArg (M.charge a * ·) ?_
      let R := nucleusCell M l hl j a
      unfold smearPotential greenPhysicalConvolution
      change (∫ ζ, G (z₀ - R - ζ) * greenPeriodize S η_pkt.profile ζ ∂cellMeasure S) = _
      rw [cellMeasure_integral_eq, cellMeasure_integral_eq]
      refine congrArg (S.vol * ·) ?_
      have hmp : MeasurePreserving (MeasurableEquiv.subLeft (z₀ - R)) μcell μcell := by
        change MeasurePreserving (fun y : Cell => z₀ - R - y) μcell μcell
        simpa only [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_left μcell (z₀ - R)).comp (Measure.measurePreserving_neg μcell)
      rw [← hmp.integral_comp' (fun y => G y * periodizedSmear S η_pkt.profile (z₀ - y - R))]
      refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
      change G (z₀ - R - ζ) * greenPeriodize S η_pkt.profile ζ =
        G (z₀ - R - ζ) * periodizedSmear S η_pkt.profile (z₀ - (z₀ - R - ζ) - R)
      rw [greenPeriodize_eq_periodizedSmear]
      have h1 : z₀ - (z₀ - R - ζ) - R = ζ := by abel
      rw [h1]
    rw [Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun a _ =>
        ((hf.integrable_nuclear_slice hG'1 (nucleusCell M l hl j a)).const_mul
          (M.charge a)).mul_prod hu_norm,
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => hja j a]
    simp_rw [← Finset.sum_mul]
    rw [hsum_ja]
  have hnuc_abs :
      |smearedPotential S G η_pkt (clampedCharges M l hl) z₀| ≤ max B_nuc 0 := by
    rw [clamped_potential_fold M η_pkt l hl hG hG₁]
    have hb := hB_nuc (l • z₀) (mem_univ _)
    rw [Real.norm_eq_abs] at hb
    exact hb.trans (le_max_left _ _)
  have hspec_eq : (∫ p, T₃ p ∂(μ₁.prod μ_n)) =
      ∫ q, spectatorCoulomb M l hl G q * ‖u q‖ ^ 2 ∂μ_n := by
    rw [integral_prod_mul (μ := μ₁) (ν := μ_n)
        (fun p₁ : Cell × Fin 2 => ‖f p₁‖ ^ 2)
        (fun p₂ : Fin n → Cell × Fin 2 => spectatorCoulomb M l hl G p₂ * ‖u p₂‖ ^ 2),
      hf.norm_sq_eq_one, one_mul]
  have hel_sum_int : Integrable (fun q => (∑ k : Fin n, G ((q k).1 - z₀)) * ‖u q‖ ^ 2) μ_n := by
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun k _ => hel_each_int k
  have hhole_eq :
      (∫ q, (∑ k : Fin n, G ((q k).1 - z₀)) * ‖u q‖ ^ 2 ∂μ_n) +
        (∫ q, spectatorCoulomb M l hl G q * ‖u q‖ ^ 2 ∂μ_n) =
      ∫ q, jetHoleCoulomb M l hl G z₀ q * ‖u q‖ ^ 2 ∂μ_n := by
    rw [← integral_add hel_sum_int hspec_int]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only [jetHoleCoulomb]
    ring
  have hbg_le : (n : ℝ) * m_bg ≤ C_bg := by
    dsimp only [m_bg, C_bg]
    have hSvol : S.vol = (l : ℝ) ^ 3 * Λ.vol := supercell_volume Λ l hl
    rw [hSvol]
    have hn_le : (n : ℝ) ≤ (M.q : ℝ) * (l : ℝ) ^ 3 := by
      have hsucc := particles_succ M hl
      have : (n : ℝ) + 1 = (M.q : ℝ) * (l : ℝ) ^ 3 := by
        exact_mod_cast hsucc.symm
      linarith
    have hl3_pos : (0 : ℝ) < (l : ℝ) ^ 3 := by
      have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      positivity
    have hpm : pointShortMass (fun x => ψ_pkt x ^ 2) ≤ max (pointShortMass η_pkt.profile) 0 :=
      le_max_left _ _
    have hpm0 : 0 ≤ max (pointShortMass η_pkt.profile) 0 := le_max_right _ _
    calc (n : ℝ) * (pointShortMass (fun x => ψ_pkt x ^ 2) / ((l : ℝ) ^ 3 * Λ.vol))
        ≤ (n : ℝ) * (max (pointShortMass η_pkt.profile) 0 / ((l : ℝ) ^ 3 * Λ.vol)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          exact div_le_div_of_nonneg_right hpm (mul_pos hl3_pos hvol_pos).le
      _ ≤ ((M.q : ℝ) * (l : ℝ) ^ 3) *
            (max (pointShortMass η_pkt.profile) 0 / ((l : ℝ) ^ 3 * Λ.vol)) := by
          exact mul_le_mul_of_nonneg_right hn_le (div_nonneg hpm0 (mul_pos hl3_pos hvol_pos).le)
      _ = (M.q : ℝ) * max (pointShortMass η_pkt.profile) 0 / Λ.vol := by
          field_simp [hl3_pos.ne', hvol_pos.ne']
  have hnuc_lower : -(max B_nuc 0) * ‖u‖ ^ 2 ≤
      smearedPotential S G η_pkt (clampedCharges M l hl) z₀ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_of_abs_le hnuc_abs) (sq_nonneg ‖u‖)
  have hbg_mul : (n : ℝ) * m_bg * ‖u‖ ^ 2 ≤ C_bg * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hbg_le (sq_nonneg ‖u‖)
  rw [hK_eq, hsplit_int, hnuc_eq, hspec_eq]
  change K_pkt * ‖u‖ ^ 2 + ((∫ p, T₁' p ∂(μ₁.prod μ_n)) -
      smearedPotential S G η_pkt (clampedCharges M l hl) z₀ * ‖u‖ ^ 2 +
      ∫ q, spectatorCoulomb M l hl G q * ‖u q‖ ^ 2 ∂μ_n) ≤
    (∫ q, jetHoleCoulomb M l hl G z₀ q * ‖u q‖ ^ 2 ∂μ_n) +
      (K_pkt + max B_nuc 0 + C_bg) * ‖u‖ ^ 2
  linarith [hel_bound, hhole_eq, hnuc_lower, hbg_mul]

end ThermalCrystals.Ground.FieldWeightedJets
