import ThermalCrystals.ShellPoleHardy
import ThermalCrystals.SharedCountCalibratedHardy
import ThermalCrystals.GibbsMeanKinetic
import ThermalCrystals.EuclideanWeyl
import ThermalCrystals.NewtonPoint
import ThermalCrystals.NewtonShellLaw
import ThermalCrystals.LocalBlobWindowMeasurable

/-!
# The quantum Hardy core of the calibrated trial (H2)

This module proves `CalibratedPoleHardy` (`calibrated_pole_hardy`): for every
motif and temperature there is a constant `CH(A, r) = 2 A C(r)` such that at
every calibrated window

`∫⁻ gate² Σ_{inside} nuclearPoleField (W r) dν ≤ insideKinetic/2 + CH(A, r) K p`.

With the classical pole cover H1 (`HardyPoleCover`) and the measurability of
the gated near-nuclear loss, `calibrated_hardy_loss_of_cover` then gives
`CalibratedHardyLoss`.

The proof runs per Gibbs level `n` and per electron `i`, on the gated ket
`φ_n = gate · ψ_n` (`gatedKet`), and applies `shell_pole_hardy`:

* **Charts** (`supercell_chart_radius`): a radius `ρ₀`, uniform over all
  supercells, such that every ball of radius `ρ₀` lies in one fundamental chart.
* **Poles** (`nuclearPoleField_cover`): on `B(z, t)` the periodized truncated
  nuclear field is at most `Σ_k Z_k / |y - a_k|` over the crystal nuclei
  `a_k = crystalNucleus` within `t + W r` of `z`; their number is bounded
  uniformly in the supercell and the centre.
* **Shell** (`gatedKet_shell`): the restricted gate vanishes when one electron
  is in the collar strip `|‖y - z‖ - t| ≤ ℓ` (the collar profile exceeds `1/2`
  there), so `φ_n` and its gradients in that electron vanish on
  `t ≤ ‖y - z‖ ≤ t + ℓ/2`.
* **H¹** (`gatedKet_memH1`): `φ_n` is in the Fourier graph, so
  `sectorGradient = hardySectorGradient` on it.
* **Counting** (`inside_count_lt`): on the gate support fewer than `2 A K`
  electrons are inside, so the per-electron `C ∫ 1_U |φ_n|²` terms sum to at
  most `2 A K C ∫ gate² |ψ_n|²`.
* **Summation** (`level_bound`, `poleLoad_lintegral_le`): the levels are summed
  against the Gibbs weights; the inside kinetic series is summable
  (`insideKinetic_summable`) by the product rule and `physical_mean_kinetic`.
-/

noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice}
open RadialCountGate

private theorem pc_fromCoord_add (S : Lattice) (a b : Fin 3 → ℝ) :
    fromCoord S (a + b) = fromCoord S a + fromCoord S b := by
  simp only [fromCoord, Matrix.mulVec_add]; rfl

theorem pc_toCoord_sub (S : Lattice) (u v : Phys) :
    toCoord S (u - v) = toCoord S u - toCoord S v := by
  simp only [toCoord]; rw [← Matrix.mulVec_sub]; rfl

private theorem pc_toCell_sub (a b : Fin 3 → ℝ) : toCell (a - b) = toCell a - toCell b := by
  funext i; simp [toCell]

/-- The position of the nucleus of site `s` in primitive cell `v` of the infinite crystal. -/
def crystalNucleus (M : NeutralMotif Λ) (k : (_ : M.Site) × (Fin 3 → ℤ)) : Phys :=
  M.site k.1 + fromCoord Λ (fun i => (k.2 i : ℝ))

theorem nuclearPosition_sub_fromCoord (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (j : Fin 3 → Fin l)
    (s : M.Site) (m : Fin 3 → ℤ) :
    M.nuclearPosition l j s - fromCoord (Λ.supercell l hl) (fun i => (m i : ℝ)) =
      crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l:ℤ) * m i⟩ := by
  ext i
  simp only [NeutralMotif.nuclearPosition, crystalNucleus, fromCoord, Lattice.supercell,
    PiLp.sub_apply, PiLp.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  ring_nf

theorem nuclearPoleField_lift (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (R : ℝ) (y : Phys) :
    letI := M.fintypeSite
    nuclearPoleField M l hl R ((Λ.supercell l hl).lift id y) =
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s * ∑' m : Fin 3 → ℤ,
        poleTruncCoulomb R (y - crystalNucleus M ⟨s, fun i => ((j i : ℕ) : ℤ) - (l:ℤ) * m i⟩) := by
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  unfold nuclearPoleField
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  refine congrArg (M.charge s * ·) ?_
  have hθ : S.lift id y - nucleusCell M l hl j s = toCell (toCoord S (y - M.nuclearPosition l j s)) := by
    rw [pc_toCoord_sub, pc_toCell_sub]
    rfl
  rw [hθ, greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  refine tsum_congr fun m => ?_
  rw [← nuclearPosition_sub_fromCoord M l hl j s m]
  show poleTruncCoulomb R (fromCoord S (toCoord S (y - M.nuclearPosition l j s) + fun i => (m i : ℝ))) = _
  rw [pc_fromCoord_add, fromCoord_toCoord]
  congr 1
  abel

theorem poleTruncCoulomb_nonneg (R : ℝ) (v : Phys) : 0 ≤ poleTruncCoulomb R v := by
  unfold poleTruncCoulomb; split_ifs <;> positivity

theorem poleTruncCoulomb_le (R : ℝ) (v : Phys) : poleTruncCoulomb R v ≤ ‖v‖⁻¹ := by
  unfold poleTruncCoulomb; split_ifs <;> first | rfl | positivity

private theorem pc_split_injective (l : ℕ) (hl : 1 ≤ l) :
    Function.Injective fun p : (Fin 3 → Fin l) × (Fin 3 → ℤ) =>
      (fun i => ((p.1 i : ℕ) : ℤ) - (l:ℤ) * p.2 i : Fin 3 → ℤ) := by
  rintro ⟨j, m⟩ ⟨j', m'⟩ h
  have hl0 : (1:ℤ) ≤ l := by exact_mod_cast hl
  have hc (i) : ((j i : ℕ) : ℤ) - l * m i = ((j' i : ℕ) : ℤ) - l * m' i := congrFun h i
  have hm (i) : m i = m' i := by
    have a1 : ((j i : ℕ) : ℤ) < l := by exact_mod_cast (j i).isLt
    have a2 : ((j' i : ℕ) : ℤ) < l := by exact_mod_cast (j' i).isLt
    have b1 : (0:ℤ) ≤ ((j i : ℕ) : ℤ) := by positivity
    have b2 : (0:ℤ) ≤ ((j' i : ℕ) : ℤ) := by positivity
    have := hc i
    rcases lt_trichotomy (m i) (m' i) with h | h | h
    · exfalso
      have : l * m i + l ≤ l * m' i := by nlinarith
      linarith
    · exact h
    · exfalso
      have : l * m' i + l ≤ l * m i := by nlinarith
      linarith
  have hm' : m = m' := funext hm
  subst hm'
  have hj : j = j' := funext fun i => Fin.ext (by have := hc i; omega)
  rw [hj]

/-- **Uniform pole cover of the periodized truncated nuclear field.** On a
physical ball `B(z, t)`, the field at radius `R` is at most the sum of the
Coulomb potentials of the crystal nuclei within distance `t + R` of `z`,
whose number is bounded uniformly in the supercell, the centre and
`t + R ≤ R₀`. -/
theorem nuclearPoleField_cover (M : NeutralMotif Λ) (R₀ : ℝ) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (R t : ℝ), 0 ≤ R → t + R ≤ R₀ → ∀ z : Phys,
      ∃ J : Finset ((_ : M.Site) × (Fin 3 → ℤ)), (J.card : ℝ) ≤ m ∧ ∀ y ∈ closedBall z t,
        nuclearPoleField M l hl R ((Λ.supercell l hl).lift id y) ≤
          ∑ k ∈ J, M.charge k.1 / ‖y - crystalNucleus M k‖ := by
  let _ := M.fintypeSite
  have hW := translates_finite Λ 0 (2*R₀)
  refine ⟨Fintype.card M.Site * hW.toFinset.card, by positivity, fun l hl R t hR htR z => ?_⟩
  have hV (s : M.Site) : {v : Fin 3 → ℤ | ‖crystalNucleus M ⟨s, v⟩ - z‖ ≤ t + R}.Finite := by
    refine (translates_finite Λ (toCoord Λ (M.site s - z)) (t+R)).subset fun v hv => ?_
    simp only [mem_ofPred_eq] at hv ⊢
    rw [pc_fromCoord_add, fromCoord_toCoord]
    convert hv using 2
    simp only [crystalNucleus]
    abel
  let V := fun s => (hV s).toFinset
  refine ⟨Finset.univ.sigma V, ?_, fun y hy => ?_⟩
  · rw [Finset.card_sigma]
    have each (s : M.Site) : (V s).card ≤ hW.toFinset.card := by
      rcases (V s).eq_empty_or_nonempty with h | ⟨v₀, hv₀⟩
      · simp [h]
      · refine Finset.card_le_card_of_injOn (fun v => v - v₀) (fun v hv => ?_)
          (fun a _ b _ h => sub_left_injective h)
        simp only [V, Set.Finite.coe_toFinset, Set.Finite.mem_toFinset, mem_ofPred_eq] at hv hv₀ ⊢
        have e : fromCoord Λ (0 + fun i => (((v - v₀) i : ℤ) : ℝ)) =
            (crystalNucleus M ⟨s, v⟩ - z) - (crystalNucleus M ⟨s, v₀⟩ - z) := by
          have : (0 + fun i => (((v - v₀) i : ℤ) : ℝ)) = (fun i => (v i : ℝ)) - fun i => (v₀ i : ℝ) := by
            funext i; simp
          rw [this, show (fun i => (v i : ℝ)) - (fun i => (v₀ i : ℝ)) =
            (fun i => (v i : ℝ)) + -(fun i => (v₀ i : ℝ)) from sub_eq_add_neg _ _, pc_fromCoord_add]
          have hneg : fromCoord Λ (-(fun i => (v₀ i : ℝ))) = -fromCoord Λ (fun i => (v₀ i : ℝ)) := by
            have := pc_fromCoord_add Λ (fun i => (v₀ i : ℝ)) (-(fun i => (v₀ i : ℝ)))
            rw [add_neg_cancel] at this
            have h0 : fromCoord Λ 0 = 0 := by simp [fromCoord]
            rw [h0] at this
            exact (neg_eq_of_add_eq_zero_right this.symm).symm
          rw [hneg]
          simp only [crystalNucleus]
          abel
        show ‖fromCoord Λ (0 + fun i => (((v - v₀) i : ℤ) : ℝ))‖ ≤ 2*R₀
        rw [e]
        calc _ ≤ ‖crystalNucleus M ⟨s, v⟩ - z‖ + ‖crystalNucleus M ⟨s, v₀⟩ - z‖ := norm_sub_le _ _
          _ ≤ 2*R₀ := by linarith
    have := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => each s
    calc ((∑ s, (V s).card : ℕ) : ℝ) ≤ ((∑ _s : M.Site, hW.toFinset.card : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by simp
  · classical
    have hyz : dist y z ≤ t := hy
    rw [nuclearPoleField_lift, Finset.sum_sigma, Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    let φ := fun p : (Fin 3 → Fin l) × (Fin 3 → ℤ) => (fun i => ((p.1 i : ℕ) : ℤ) - (l:ℤ) * p.2 i : Fin 3 → ℤ)
    have φi := pc_split_injective l hl
    let f := fun v : Fin 3 → ℤ => poleTruncCoulomb R (y - crystalNucleus M ⟨s, v⟩)
    have off (v : Fin 3 → ℤ) (hv : v ∉ V s) : f v = 0 := by
      simp only [V, Set.Finite.mem_toFinset, mem_ofPred_eq, not_le] at hv
      have : R ≤ ‖y - crystalNucleus M ⟨s, v⟩‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (crystalNucleus M ⟨s, v⟩) y z
        rw [norm_sub_rev (crystalNucleus M ⟨s, v⟩) y, ← dist_eq_norm y z] at h1
        linarith
      simp only [f, poleTruncCoulomb, not_lt.mpr this, ite_false]
    let F := fun j : Fin 3 → Fin l => (V s).preimage (fun m => φ (j, m))
      (fun a _ b _ h => (Prod.ext_iff.mp (φi h)).2)
    have tsum_eq (j : Fin 3 → Fin l) : (∑' m : Fin 3 → ℤ, f (φ (j, m))) = ∑ m ∈ F j, f (φ (j, m)) := by
      refine tsum_eq_sum fun m hm => off _ ?_
      intro h
      exact hm (Finset.mem_preimage.mpr h)
    simp_rw [← Finset.mul_sum]
    show M.charge s * ∑ j, ∑' m : Fin 3 → ℤ, f (φ (j, m)) ≤ _
    simp_rw [tsum_eq]
    have prod : ∑ j, ∑ m ∈ F j, f (φ (j, m)) = ∑ p ∈ (V s).preimage φ φi.injOn, f (φ p) :=
      (Finset.sum_finset_product ((V s).preimage φ φi.injOn) Finset.univ F
        (f := fun p => f (φ p)) (fun p => by
          rw [Finset.mem_preimage]
          exact ⟨fun h => ⟨Finset.mem_univ _, (Finset.mem_preimage (f := fun m => φ (p.1, m))).mpr h⟩,
            fun h => (Finset.mem_preimage (f := fun m => φ (p.1, m))).mp h.2⟩)).symm
    rw [prod, Finset.sum_preimage' φ (V s) φi.injOn f]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (M.charge_pos s).le
    calc _ ≤ ∑ v ∈ V s, f v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun v _ _ => poleTruncCoulomb_nonneg _ _)
      _ ≤ _ := Finset.sum_le_sum fun v _ => poleTruncCoulomb_le _ _


theorem supercell_chart_radius (Λ : Lattice) : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (a : Phys),
    ∃ b, ball a ρ₀ ⊆ hardyChartRegion (Λ.supercell l hl) b := by
  let T := (Matrix.toLin' Λ.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hT (v : Phys) : T v = toCoord Λ v := rfl
  refine ⟨1/(2*(‖T‖+1)), by positivity, fun l hl a => ?_⟩
  let S := Λ.supercell l hl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have sc (v : Phys) : toCoord S v = (l:ℝ)⁻¹ • toCoord Λ v := by
    have h := toCoord_supercell_fromCoord Λ l hl (toCoord S v)
    rw [fromCoord_toCoord] at h
    rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  refine ⟨toCoord S a - fun _ => 1/2, fun y hy => ?_⟩
  refine ⟨toCoord S y, fun k => ?_, fromCoord_toCoord S y⟩
  have hd : dist y a < 1/(2*(‖T‖+1)) := hy
  have key : |toCoord S y k - toCoord S a k| < 1/2 := by
    have e : toCoord S y k - toCoord S a k = (l:ℝ)⁻¹ * T (y - a) k := by
      rw [sc, sc, map_sub, hT, hT]
      simp [mul_sub]
    rw [e, abs_mul, abs_of_pos (by positivity)]
    have h1 : |T (y - a) k| ≤ ‖T‖ * ‖y - a‖ :=
      (norm_le_pi_norm (T (y - a)) k).trans (T.le_opNorm _)
    have h2 : ‖T‖ * ‖y - a‖ ≤ ‖T‖ * (1/(2*(‖T‖+1))) :=
      mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hd.le) (norm_nonneg _)
    have h3 : ‖T‖ * (1/(2*(‖T‖+1))) < 1/2 := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg T]
    have h4 : (l:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl'
    calc (l:ℝ)⁻¹ * |T (y - a) k| ≤ 1 * |T (y - a) k| :=
          mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      _ < 1/2 := by linarith
  rw [abs_lt] at key
  simp only [Pi.sub_apply, mem_Ioc]
  constructor <;> linarith


private theorem pc_toCoord_add (S : Lattice) (u v : Phys) :
    toCoord S (u + v) = toCoord S u + toCoord S v := by
  simp only [toCoord]; rw [← Matrix.mulVec_add]; rfl

private theorem pc_toCell_add (a b : Fin 3 → ℝ) : toCell (a + b) = toCell a + toCell b := by
  funext i; simp [toCell]

theorem measurable_poleTruncCoulomb (R : ℝ) : Measurable (poleTruncCoulomb R) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_norm.inv measurable_const

theorem measurable_nuclearPoleField (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (R : ℝ) :
    Measurable (nuclearPoleField M l hl R) := by
  let _ := M.fintypeSite
  unfold nuclearPoleField
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ => ?_
  refine Measurable.const_mul ?_ _
  rw [greenPeriodize_eq_periodizedSmear]
  exact BlobBudget.measurable_periodized_family (X := Cell) _ (g := fun _ => poleTruncCoulomb R)
    ((measurable_poleTruncCoulomb R).comp measurable_snd) (measurable_id.sub_const _)

theorem nuclearPoleField_nonneg (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (R : ℝ) (θ : Cell) :
    0 ≤ nuclearPoleField M l hl R θ := by
  let _ := M.fintypeSite
  unfold nuclearPoleField
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s _ => ?_
  exact mul_nonneg (M.charge_pos s).le (tsum_nonneg fun _ => poleTruncCoulomb_nonneg _ _)

private theorem pc_norm_mass {S : Lattice} {n : ℕ} (u : SpaceSpinL2 S n) :
    (∫ x, ‖u x‖^2 ∂fermionConfigMeasure S n) = ‖u‖^2 := by
  calc
    _ = ∫ x, (inner ℂ (u x) (u x)).re ∂fermionConfigMeasure S n :=
      integral_congr_ae (ae_of_all _ fun x => (inner_self_eq_norm_sq (𝕜:=ℂ) (u x)).symm)
    _ = (inner ℂ u u).re := integral_re (L2.integrable_inner (𝕜:=ℂ) u u)
    _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) u

private theorem pc_integrable_sq {S : Lattice} {n : ℕ} (u : SpaceSpinL2 S n) :
    Integrable (fun x => ‖u x‖^2) (fermionConfigMeasure S n) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private theorem pc_measurable_sq {S : Lattice} {n : ℕ} (u : SpaceSpinL2 S n) :
    Measurable (fun x => ‖u x‖^2) :=
  (Lp.stronglyMeasurable u).measurable.norm.pow_const 2

private theorem pc_measurable_ind (U : Set Cell) (hU : MeasurableSet U) {n : ℕ} (i : Fin n) :
    Measurable (fun x : SectorConfig n => U.indicator (fun _ => (1:ℝ)) (x i).1) :=
  (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

theorem ell_pos : 0 < w.D.ℓ := by
  have hA := w.D.hA; have hK := w.D.hK; have hr := w.D.hr
  have : 0 ≤ ∫ s, collarProfile s := integral_nonneg fun s => (collarProfile_range s).1.le
  unfold CountWindow.ℓ; positivity

theorem ell_le : w.D.ℓ ≤ w.D.r := by
  have hA := w.D.hA; have hK := w.D.hK; have hr := w.D.hr
  have h0 : 0 ≤ ∫ s, collarProfile s := integral_nonneg fun s => (collarProfile_range s).1.le
  unfold CountWindow.ℓ
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 ≤ 32*(1+w.D.A*w.D.K)*(1+∫ s, collarProfile s) := by
    have : 1 ≤ 1 + w.D.A*w.D.K := by nlinarith
    nlinarith
  nlinarith

/-- The restricted gate vanishes when one electron sits in the collar strip
`|‖y - z‖ - t| ≤ ℓ`: there the collar profile exceeds `1/2`, and the collar
cap is zero from collar mass `1/2`. -/
theorem gate_eq_zero_of_collar (x : SectorConfig w.D.N) (i : Fin w.D.N) (y : Phys)
    (hy : w.D.S.lift id y = (x i).1) (hc : |‖y - w.D.z‖ - w.D.t| ≤ w.D.ℓ) : w.D.gate x = 0 := by
  rw [w.val x]
  split_ifs
  swap; · rfl
  let S := w.D.S
  let f := radialCollar w.D.z w.D.t w.D.r w.D.ℓ
  let R' := 2*((2*W+2)*w.D.r+3*w.D.r)
  have hℓ := w.ell_pos
  have hℓr := w.ell_le
  have ht := w.D.ht
  have ha := w.D.ha
  have hr := w.D.hr
  have supp : tsupport f ⊆ closedBall w.D.z R' :=
    (radialCollar_support w.D.z hr).trans (closedBall_subset_closedBall (by
      simp only [R']; linarith [ht.2]))
  have per (θ : Cell) : periodizedSmear S f θ = (greenProjection S '' closedBall w.D.z R').indicator
      (fun t => f (w.L t)) θ := chart_periodized S w.L (fun q hq => w.left q hq) supp θ
  have nn (θ : Cell) : 0 ≤ periodizedSmear S f θ := by
    rw [per]
    exact Set.indicator_nonneg (fun t _ => (collarWeight_range _ _ _).1) θ
  have big : 1/2 < periodizedSmear S f (x i).1 := by
    have hyz : ‖y - w.D.z‖ ≤ R' := by
      have := (abs_le.mp hc).2
      simp only [R']; linarith [ht.2]
    have hmem : y ∈ closedBall w.D.z R' := by rw [mem_closedBall, dist_eq_norm]; exact hyz
    rw [per, ← hy]
    change 1/2 < (greenProjection S '' closedBall w.D.z R').indicator (fun t => f (w.L t))
      (greenProjection S y)
    rw [indicator_of_mem (mem_image_of_mem _ hmem), w.left y hmem]
    change 1/2 < collarWeight w.D.r w.D.ℓ (‖y - w.D.z‖ - w.D.t)
    rw [collarWeight_plateau hr _ _ (hc.trans hℓr)]
    refine collarProfile_strip ?_
    rw [abs_div, abs_of_pos hℓ, div_le_one hℓ]
    exact hc
  change lowerCountGate _ _ _ * upperCountGate _ _ * upperCountGate (1/4) _ = 0
  refine mul_eq_zero_of_right _ (upperCountGate_zero (by norm_num) ?_)
  rw [profileCount_value]
  have := Finset.single_le_sum (f := fun k => periodizedSmear S f (x k).1) (fun k _ => nn _)
    (Finset.mem_univ i)
  change 2*(1/4:ℝ) ≤ ∑ k, periodizedSmear S f (x k).1
  linarith

/-- The gate derivative along electron `i` vanishes when electron `i` sits
in the open collar strip: there the gate is locally zero. -/
theorem d_eq_zero_of_collar (x : SectorConfig w.D.N) (i : Fin w.D.N) (j : Fin 3) (y : Phys)
    (hy : w.D.S.lift id y = (x i).1) (hc : |‖y - w.D.z‖ - w.D.t| < w.D.ℓ) : w.J.d i j x = 0 := by
  let S := w.D.S
  have h := w.J.first i j x 0
  change HasDerivAt (fun r => w.D.gate (sectorDisplace S (sectorAxis i j r) x))
    (w.J.d i j (sectorDisplace S (sectorAxis i j 0) x)) 0 at h
  have e0 : sectorDisplace S (sectorAxis i j 0) x = x := by
    funext k
    simp only [sectorDisplace, sectorAxis, zero_smul, Pi.single_zero, Pi.zero_apply]
    have h0 : toCoord S 0 = 0 := by
      simp only [toCoord]; exact Matrix.mulVec_zero _
    have : toCell (toCoord S 0) = 0 := by
      rw [h0]; funext a; simp [toCell]
    rw [this, zero_add]
  rw [e0] at h
  have ev : (fun r => w.D.gate (sectorDisplace S (sectorAxis i j r) x)) =ᶠ[𝓝 0] fun _ => 0 := by
    have hδ : 0 < w.D.ℓ - |‖y - w.D.z‖ - w.D.t| := by linarith
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with r hr
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hr
    let y' := r • EuclideanSpace.single j (1:ℝ) + y
    refine w.gate_eq_zero_of_collar _ i y' ?_ ?_
    · change toCell (toCoord S y') = toCell (toCoord S (sectorAxis i j r i)) + (x i).1
      rw [← hy]
      change toCell (toCoord S y') = toCell (toCoord S (sectorAxis i j r i)) + toCell (toCoord S y)
      rw [← pc_toCell_add, ← pc_toCoord_add]
      simp [sectorAxis, y']
    · have h1 : |‖y' - w.D.z‖ - ‖y - w.D.z‖| ≤ |r| := by
        have := abs_norm_sub_norm_le (y' - w.D.z) (y - w.D.z)
        have e : y' - w.D.z - (y - w.D.z) = r • EuclideanSpace.single j (1:ℝ) := by
          simp only [y']; abel
        rw [e, norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at this
        exact this
      have h2 := abs_sub_le (‖y' - w.D.z‖) (‖y - w.D.z‖) w.D.t
      linarith
  exact h.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ev)

theorem gatedKet_eq_mult (n : ℕ) :
    w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n =
      GateKinetic.mult w.D.S w.D.gate (w.D.B.ψ n) :=
  Lp.ext ((MemLp.coeFn_toLp _).trans (GateKinetic.mult_ae _ w.D.gate _).symm)

/-- Each gated Gibbs ket is H¹. -/
theorem gatedKet_memH1 (n : ℕ) :
    sectorMemH1 w.D.S (w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n) := by
  rw [gatedKet_eq_mult]
  exact (GateKinetic.graph_mult w.D.S w.J (w.D.B.ψ n) (w.D.B.graph n)).1.memH1

/-- The Fourier gradient of a gated Gibbs ket, pointwise: the product rule. -/
theorem gatedKet_gradient_ae (n : ℕ) (i : Fin w.D.N) :
    ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, ∀ j,
      hardySectorGradient w.D.S
        (w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n) i j x =
      (w.J.d i j x : ℂ) * w.D.B.ψ n x + (w.D.gate x : ℂ) * hardySectorGradient w.D.S (w.D.B.ψ n) i j x := by
  rw [ae_all_iff]
  intro j
  rw [gatedKet_eq_mult]
  have hp := (GateKinetic.directional_product w.D.S w.J (w.D.B.ψ n) (w.D.B.graph n) i j).1
  change hardySectorGradient _ _ i j = _ at hp
  rw [hp]
  filter_upwards [Lp.coeFn_add (GateKinetic.mult w.D.S (w.J.d i j) (w.D.B.ψ n))
      (GateKinetic.mult w.D.S w.D.gate (WardPilot.first w.D.S (w.D.B.ψ n) i j)),
    GateKinetic.mult_ae w.D.S (w.J.d i j) (w.D.B.ψ n),
    GateKinetic.mult_ae w.D.S w.D.gate (WardPilot.first w.D.S (w.D.B.ψ n) i j)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  rfl

/-- **Shell vanishing.** A gated Gibbs ket and its Cartesian gradients in
electron `i` vanish almost everywhere when electron `i` lies in the outer
half of the collar strip, `t ≤ ‖y - z‖ ≤ t + ℓ/2`. -/
theorem gatedKet_shell (n : ℕ) (i : Fin w.D.N) :
    ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N, ∀ y : Phys, w.D.S.lift id y = (x i).1 →
      w.D.t ≤ ‖y - w.D.z‖ → ‖y - w.D.z‖ ≤ w.D.t + w.D.ℓ/2 →
      w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n x = 0 ∧
      ∀ j, hardySectorGradient w.D.S
        (w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n) i j x = 0 := by
  have hv : ⇑(w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n)
      =ᵐ[fermionConfigMeasure w.D.S w.D.N] fun x => (w.D.gate x : ℂ) * w.D.B.ψ n x := by
    rw [gatedKet_eq_mult]; exact GateKinetic.mult_ae _ _ _
  filter_upwards [hv, w.gatedKet_gradient_ae n i] with x h1 h2 y hy ht1 ht2
  have hℓ := w.ell_pos
  have hc : |‖y - w.D.z‖ - w.D.t| < w.D.ℓ := by
    rw [abs_lt]; constructor <;> linarith
  have hg := w.gate_eq_zero_of_collar x i y hy hc.le
  refine ⟨by rw [h1, hg]; simp, fun j => ?_⟩
  rw [h2 j, hg, w.d_eq_zero_of_collar x i j y hy hc]
  simp

/-- The gated Gibbs ket of level `n`. -/
abbrev gatedKet (n : ℕ) : SpaceSpinL2 w.D.S w.D.N :=
  w.D.B.radialGatedKet w.D.gate w.D.gate.continuous.measurable w.D.gate_le n

theorem inside_sum_eq (x : SectorConfig w.D.N) (f : Cell → ℝ) :
    ∑ i ∈ w.D.inside x, f (x i).1 =
      ∑ i, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 * f (x i).1 := by
  classical
  simp only [CountWindow.inside, radialCoreLabels, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [Set.indicator_of_mem h, one_mul]
  · rw [Set.indicator_of_notMem h, zero_mul]

/-- On the gate support fewer than `2 A K` electrons are inside the collar sphere. -/
theorem inside_count_lt (x : SectorConfig w.D.N) (hg : w.D.gate x ≠ 0) :
    ∑ i, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 < 2*(w.D.A*w.D.K) := by
  have e := w.inside_sum_eq x (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at e
  rw [← e]
  let s := w.D.inside x
  refine (w.lists x hg (s.orderEmbOfFin rfl).toEmbedding (fun k => ?_)).1
  have hk : (s.orderEmbOfFin rfl) k ∈ s := Finset.orderEmbOfFin_mem s rfl k
  have hk' : (s.orderEmbOfFin rfl).toEmbedding k ∈ s := hk
  simpa [s, CountWindow.inside, radialCoreLabels] using hk'

/-- **One Gibbs level.** If every electron obeys the localized Hardy bound
with constant `C` for the gated ket of level `n`, then the pole load in the
level's density is at most a quarter of the gated inside kinetic energy plus
`2 A K C` times the level's accepted mass. -/
theorem level_bound {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hard : ∀ i : Fin w.D.N, ∫⁻ x, ENNReal.ofReal (‖w.gatedKet n x‖^2 *
        ((radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          nuclearPoleField M w.D.l w.D.hl (W*w.D.r) (x i).1)) ∂fermionConfigMeasure w.D.S w.D.N ≤
      ENNReal.ofReal ((1/4) * ∑ j, ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖hardySectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂fermionConfigMeasure w.D.S w.D.N +
        C * ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 * ‖w.gatedKet n x‖^2
          ∂fermionConfigMeasure w.D.S w.D.N)) :
    ∫⁻ x, ENNReal.ofReal (‖w.D.B.ψ n x‖^2) * ENNReal.ofReal (w.poleLoad x) ∂fermionConfigMeasure w.D.S w.D.N ≤
      ENNReal.ofReal ((1/4) * ∑ i, ∑ j, ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖sectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂fermionConfigMeasure w.D.S w.D.N +
        C * (2*(w.D.A*w.D.K)) * ∫ x, ‖w.D.B.ψ n x‖^2 * w.D.gate x^2 ∂fermionConfigMeasure w.D.S w.D.N) := by
  set μ := fermionConfigMeasure w.D.S w.D.N
  set U := radialCoreBall w.D.S w.D.z w.D.t
  set F := nuclearPoleField M w.D.l w.D.hl (W*w.D.r)
  set φ := w.gatedKet n
  set ψ := w.D.B.ψ n
  set g := w.D.gate
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have hv : ⇑φ =ᵐ[μ] fun x => (g x : ℂ) * ψ x := by
    show ⇑(w.gatedKet n) =ᵐ[μ] _
    rw [gatedKet, gatedKet_eq_mult]; exact GateKinetic.mult_ae _ _ _
  have I0 (x : SectorConfig w.D.N) (i : Fin w.D.N) : 0 ≤ U.indicator (fun _ => (1:ℝ)) (x i).1 :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have I1 (x : SectorConfig w.D.N) (i : Fin w.D.N) : U.indicator (fun _ => (1:ℝ)) (x i).1 ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  have F0 (θ : Cell) : 0 ≤ F θ := nuclearPoleField_nonneg _ _ _ _ _
  have step1 : (∫⁻ x, ENNReal.ofReal (‖ψ x‖^2) * ENNReal.ofReal (w.poleLoad x) ∂μ) =
      ∫⁻ x, ∑ i, ENNReal.ofReal (‖φ x‖^2 * (U.indicator (fun _ => (1:ℝ)) (x i).1 * F (x i).1)) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hv] with x hx
    rw [← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (mul_nonneg (I0 x i) (F0 _)))]
    congr 1
    rw [CalibratedWindow.poleLoad, inside_sum_eq, hx, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have meas (i : Fin w.D.N) : Measurable fun x : SectorConfig w.D.N =>
      ENNReal.ofReal (‖φ x‖^2 * (U.indicator (fun _ => (1:ℝ)) (x i).1 * F (x i).1)) :=
    ENNReal.measurable_ofReal.comp ((pc_measurable_sq φ).mul ((pc_measurable_ind U hU i).mul
      ((measurable_nuclearPoleField _ _ _ _).comp (measurable_fst.comp (measurable_pi_apply i)))))
  rw [step1, lintegral_finsetSum _ (fun i _ => meas i)]
  have X0 (i : Fin w.D.N) : 0 ≤ (1/4) * ∑ j, ∫ x, U.indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖hardySectorGradient w.D.S φ i j x‖^2 ∂μ + C * ∫ x, U.indicator (fun _ => (1:ℝ)) (x i).1 * ‖φ x‖^2 ∂μ :=
    add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
      mul_nonneg (I0 x i) (sq_nonneg _))) (mul_nonneg hC (integral_nonneg fun x => mul_nonneg (I0 x i) (sq_nonneg _)))
  refine (Finset.sum_le_sum fun i _ => hard i).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => X0 i)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hH1 := w.gatedKet_memH1 n
  have grad (i : Fin w.D.N) (j : Fin 3) : sectorGradient w.D.S φ i j = hardySectorGradient w.D.S φ i j :=
    sectorGradient_eq_hardySectorGradient _ _ hH1 i j
  simp_rw [grad]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_assoc C]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC)
  have hφi := pc_integrable_sq φ
  have intI (i : Fin w.D.N) : Integrable (fun x => U.indicator (fun _ => (1:ℝ)) (x i).1 * ‖φ x‖^2) μ := by
    refine hφi.mono' ((pc_measurable_ind U hU i).mul (pc_measurable_sq φ)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (I0 x i) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (I1 x i)
  rw [← integral_finsetSum _ (fun i _ => intI i), ← integral_const_mul]
  have hψg : Integrable (fun x => ‖ψ x‖^2 * g x^2) μ := by
    refine (pc_integrable_sq ψ).mono' ((pc_measurable_sq ψ).mul
      (g.continuous.measurable.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have hg1 : g x^2 ≤ 1 := by
      have := w.D.gate_le x
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg _) hg1
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => intI i) (hψg.const_mul _) ?_
  filter_upwards [hv] with x hx
  rw [← Finset.sum_mul, hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases hg : g x = 0
  · simp [hg]
  · have hlt := w.inside_count_lt x hg
    have h0 : 0 ≤ g x^2 * ‖ψ x‖^2 := by positivity
    calc (∑ i, U.indicator (fun _ => (1:ℝ)) (x i).1) * (g x^2 * ‖ψ x‖^2)
        ≤ 2*(w.D.A*w.D.K) * (g x^2 * ‖ψ x‖^2) := mul_le_mul_of_nonneg_right hlt.le h0
      _ = _ := by ring

theorem poleLoad_eq (x : SectorConfig w.D.N) : w.poleLoad x = (w.D.gate x)^2 *
    ∑ i, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
      nuclearPoleField M w.D.l w.D.hl (W*w.D.r) (x i).1 := by
  rw [CalibratedWindow.poleLoad, inside_sum_eq]

theorem measurable_poleLoad : Measurable w.poleLoad := by
  rw [show w.poleLoad = _ from funext w.poleLoad_eq]
  refine (w.D.gate.continuous.measurable.pow_const 2).mul (Finset.measurable_sum _ fun i _ => ?_)
  exact (pc_measurable_ind _ (measurableSet_radialCoreBall _ _ _) i).mul
    ((measurable_nuclearPoleField _ _ _ _).comp (measurable_fst.comp (measurable_pi_apply i)))

/-- **Summability of the inside kinetic energy.** The gated kets' localized
kinetic energies are summable against the Gibbs weights: by the product
rule they are bounded by the gate's derivative bound plus the level kinetic
energy, which is summable by `physical_mean_kinetic`. -/
theorem insideKinetic_summable :
    Summable fun n => canonicalGibbs w.D.B.levels n * ((1/4) * ∑ i, ∑ j,
      ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        ‖sectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂fermionConfigMeasure w.D.S w.D.N) := by
  set μ := fermionConfigMeasure w.D.S w.D.N
  set U := radialCoreBall w.D.S w.D.z w.D.t
  have hβ : 0 < β := w.D.B.temperature ▸ w.D.B.levels.beta_pos
  obtain ⟨_, hk⟩ := physical_mean_kinetic M hβ newtonEnclosedMassLaw euclidean_newton_poisson
    euclidean_harmonic_weyl (fun _ _ => 0)
  have hs := (hk w.D.l w.D.hl w.D.B).1
  let D := ∑ i, ∑ j, ‖w.J.d i j‖
  have hD (i : Fin w.D.N) (j : Fin 3) (x : SectorConfig w.D.N) : |w.J.d i j x| ≤ D := by
    have h1 : ‖w.J.d i j x‖ ≤ ‖w.J.d i j‖ := (w.J.d i j).norm_coe_le_norm x
    have h2 : ‖w.J.d i j‖ ≤ ∑ j', ‖w.J.d i j'‖ :=
      Finset.single_le_sum (f := fun j' => ‖w.J.d i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j', ‖w.J.d i j'‖ ≤ D :=
      Finset.single_le_sum (f := fun i' => ∑ j', ‖w.J.d i' j'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [← Real.norm_eq_abs]; linarith
  have each (n : ℕ) (i : Fin w.D.N) (j : Fin 3) :
      ∫ x, U.indicator (fun _ => (1:ℝ)) (x i).1 * ‖sectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂μ ≤
        2*D^2 + 2*‖hardySectorGradient w.D.S (w.D.B.ψ n) i j‖^2 := by
    rw [sectorGradient_eq_hardySectorGradient _ _ (w.gatedKet_memH1 n) i j]
    set v := hardySectorGradient w.D.S (w.gatedKet n) i j
    set ψ := w.D.B.ψ n
    set h := hardySectorGradient w.D.S ψ i j
    have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
    have I0 (x : SectorConfig w.D.N) : 0 ≤ U.indicator (fun _ => (1:ℝ)) (x i).1 :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have I1 (x : SectorConfig w.D.N) : U.indicator (fun _ => (1:ℝ)) (x i).1 ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) _
    have step1 : ∫ x, U.indicator (fun _ => (1:ℝ)) (x i).1 * ‖v x‖^2 ∂μ ≤ ∫ x, ‖v x‖^2 ∂μ := by
      refine integral_mono ?_ (pc_integrable_sq v) fun x => mul_le_of_le_one_left (sq_nonneg _) (I1 x)
      refine (pc_integrable_sq v).mono' ((pc_measurable_ind U hU i).mul (pc_measurable_sq v)).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (I0 x) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (I1 x)
    have step2 : ∫ x, ‖v x‖^2 ∂μ ≤ ∫ x, (2*D^2 * ‖ψ x‖^2 + 2 * ‖h x‖^2) ∂μ := by
      refine integral_mono_ae (pc_integrable_sq v)
        (((pc_integrable_sq ψ).const_mul _).add ((pc_integrable_sq h).const_mul _)) ?_
      filter_upwards [w.gatedKet_gradient_ae n i] with x hx
      rw [hx j]
      have e1 : ‖(w.J.d i j x : ℂ) * ψ x‖ ≤ D * ‖ψ x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hD i j x) (norm_nonneg _)
      have e2 : ‖(w.D.gate x : ℂ) * h x‖ ≤ ‖h x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (w.D.gate_le x)
      have e3 := norm_add_le ((w.J.d i j x : ℂ) * ψ x) ((w.D.gate x : ℂ) * h x)
      have hn1 := norm_nonneg ((w.J.d i j x : ℂ) * ψ x + (w.D.gate x : ℂ) * h x)
      have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i j x)
      have : ‖(w.J.d i j x : ℂ) * ψ x + (w.D.gate x : ℂ) * h x‖ ≤ D * ‖ψ x‖ + ‖h x‖ := by linarith
      have hp : 0 ≤ D * ‖ψ x‖ := mul_nonneg hD0 (norm_nonneg _)
      nlinarith [sq_nonneg (D * ‖ψ x‖ - ‖h x‖), norm_nonneg (h x)]
    have step3 : ∫ x, (2*D^2 * ‖ψ x‖^2 + 2 * ‖h x‖^2) ∂μ = 2*D^2 + 2*‖h‖^2 := by
      rw [integral_add ((pc_integrable_sq ψ).const_mul _) ((pc_integrable_sq h).const_mul _),
        integral_const_mul, integral_const_mul, pc_norm_mass, pc_norm_mass, w.D.B.ortho.1 n]
      ring
    linarith
  have tot (n : ℕ) : ∑ i, ∑ j, ‖hardySectorGradient w.D.S (w.D.B.ψ n) i j‖^2 =
      2 * w.D.B.levelKineticEnergy n :=
    hardySectorGradient_total _ _ (w.D.B.graph n).memH1
  have bound (n : ℕ) : canonicalGibbs w.D.B.levels n * ((1/4) * ∑ i, ∑ j,
      ∫ x, U.indicator (fun _ => (1:ℝ)) (x i).1 * ‖sectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂μ) ≤
      canonicalGibbs w.D.B.levels n * ((1/2) * (w.D.N * 3) * D^2) +
        canonicalGibbs w.D.B.levels n * w.D.B.levelKineticEnergy n := by
    have hc := (canonicalGibbs_pos w.D.B.levels n).le
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hc
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      each n i j
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, tot n] at this
    refine (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
    push_cast
    ring
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (canonicalGibbs_pos _ n).le
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      integral_nonneg fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))))
    bound (((canonicalGibbs_summable w.D.B.levels).mul_right _).add hs)

/-- **Assembly at one window.** The per-electron localized Hardy bounds at
every level give the quantum Hardy core with constant `2 A C`. -/
theorem poleLoad_lintegral_le {C : ℝ} (hC : 0 ≤ C)
    (hard : ∀ (n : ℕ) (i : Fin w.D.N), ∫⁻ x, ENNReal.ofReal (‖w.gatedKet n x‖^2 *
        ((radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          nuclearPoleField M w.D.l w.D.hl (W*w.D.r) (x i).1)) ∂fermionConfigMeasure w.D.S w.D.N ≤
      ENNReal.ofReal ((1/4) * ∑ j, ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖hardySectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂fermionConfigMeasure w.D.S w.D.N +
        C * ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 * ‖w.gatedKet n x‖^2
          ∂fermionConfigMeasure w.D.S w.D.N)) :
    (∫⁻ x, ENNReal.ofReal (w.poleLoad x) ∂w.D.ν) ≤
      ENNReal.ofReal (w.D.insideKinetic/2 + (2*w.D.A*C) * w.D.K * w.D.p) := by
  set μ := fermionConfigMeasure w.D.S w.D.N
  set c := canonicalGibbs w.D.B.levels
  set a := fun n => (1/4) * ∑ i, ∑ j, ∫ x, (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
          ‖sectorGradient w.D.S (w.gatedKet n) i j x‖^2 ∂μ
  set P := fun n => ∫ x, ‖w.D.B.ψ n x‖^2 * w.D.gate x^2 ∂μ
  set k := C * (2*(w.D.A*w.D.K))
  have hA := w.D.hA
  have hK : 0 ≤ w.D.K := by linarith [w.D.hK]
  have hk : 0 ≤ k := by positivity
  have c0 (n : ℕ) : 0 ≤ c n := (canonicalGibbs_pos _ n).le
  have a0 (n : ℕ) : 0 ≤ a n := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun j _ => integral_nonneg fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
  have P0 (n : ℕ) : 0 ≤ P n := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨sP, tP⟩ := w.D.B.radialGateSuccess w.D.gate w.D.gate.continuous.measurable w.D.gate_le
  have hsa : Summable fun n => c n * a n := w.insideKinetic_summable
  have hsP : Summable fun n => c n * P n := sP
  have pe : (∑' n, c n * P n) = w.D.p :=
    tP.trans (w.D.B.gateMass_eq _ w.D.gate.continuous.measurable)
  have ke : (∑' n, c n * a n) = w.D.insideKinetic/2 := by
    rw [CountWindow.insideKinetic, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    simp only [a]
    ring
  have dens (n : ℕ) : Measurable fun x : SectorConfig w.D.N => ENNReal.ofReal (‖w.D.B.ψ n x‖^2) :=
    ENNReal.measurable_ofReal.comp (pc_measurable_sq _)
  have hm : Measurable fun x => ENNReal.ofReal (w.poleLoad x) :=
    ENNReal.measurable_ofReal.comp w.measurable_poleLoad
  rw [CountWindow.ν, GibbsCell.configurationLaw, lintegral_sum_measure]
  calc ∑' n, ∫⁻ x, ENNReal.ofReal (w.poleLoad x)
        ∂(ENNReal.ofReal (c n) • μ.withDensity fun x => ENNReal.ofReal (‖w.D.B.ψ n x‖^2))
      = ∑' n, ENNReal.ofReal (c n) *
          ∫⁻ x, ENNReal.ofReal (‖w.D.B.ψ n x‖^2) * ENNReal.ofReal (w.poleLoad x) ∂μ := by
        refine tsum_congr fun n => ?_
        rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (dens n) hm]
        rfl
    _ ≤ ∑' n, ENNReal.ofReal (c n) * ENNReal.ofReal (a n + k * P n) := by
        refine tsum_le_tsum fun n => mul_le_mul_right ?_ _
        exact w.level_bound hC n (hard n)
    _ = ∑' n, ENNReal.ofReal (c n * a n + k * (c n * P n)) := by
        refine tsum_congr fun n => ?_
        rw [← ENNReal.ofReal_mul (c0 n)]
        congr 1
        ring
    _ = ENNReal.ofReal (∑' n, (c n * a n + k * (c n * P n))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => add_nonneg (mul_nonneg (c0 n) (a0 n))
          (mul_nonneg hk (mul_nonneg (c0 n) (P0 n)))) (hsa.add (hsP.mul_left k))).symm
    _ = ENNReal.ofReal (w.D.insideKinetic/2 + (2*w.D.A*C) * w.D.K * w.D.p) := by
        rw [hsa.tsum_add (hsP.mul_left k), tsum_mul_left, pe, ke]
        congr 1
        simp only [k]
        ring

end CalibratedWindow

/-- **H2: the quantum Hardy core of the calibrated trial, proved.** For every
motif and temperature there is a constant `CH(A, r)` with
`∫⁻ gate² Σ_{inside} nuclearPoleField (W r) dν ≤ insideKinetic/2 + CH(A, r) K p`
at every calibrated window. -/
theorem calibrated_pole_hardy {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ) :
    ∃ CH : ℝ → ℝ → ℝ, CalibratedPoleHardy d M β CH := by
  let _ := M.fintypeSite
  obtain ⟨ρ₀, hρ₀, charts⟩ := supercell_chart_radius Λ
  have hZ0 : 0 ≤ ∑ s, M.charge s := Finset.sum_nonneg fun s _ => (M.charge_pos s).le
  have hZ (s : M.Site) : M.charge s ≤ ∑ s, M.charge s :=
    Finset.single_le_sum (fun s _ => (M.charge_pos s).le) (Finset.mem_univ s)
  choose m hm0 hm using fun r : ℝ => nuclearPoleField_cover M ((3*W+3)*r)
  choose C hC0 hC using fun r : ℝ => shell_pole_hardy ρ₀ hρ₀ (m r) (∑ s, M.charge s) (hm0 r) hZ0
  refine ⟨fun A r => 2*A*C r, fun w => ⟨?_, ?_⟩⟩
  · have := w.D.hA; have := hC0 w.D.r; positivity
  · refine w.poleLoad_lintegral_le (hC0 w.D.r) fun n i => ?_
    have ht := w.D.ht
    have hW8 := d.hW
    have hr := w.D.hr
    obtain ⟨J, hJ, hT⟩ := hm w.D.r w.D.l w.D.hl (W*w.D.r) w.D.t (by positivity)
      (by nlinarith [ht.2]) w.D.z
    exact hC w.D.r w.D.S (w.gatedKet n) (w.gatedKet_memH1 n) i w.D.z w.D.t (w.D.ℓ/2)
      (by linarith [w.D.ht2]) (by linarith [w.ell_pos]) (charts w.D.l w.D.hl) (w.gatedKet_shell n i)
      J (crystalNucleus M) (fun k => M.charge k.1) hJ (fun k _ => ⟨(M.charge_pos k.1).le, hZ k.1⟩)
      (nuclearPoleField M w.D.l w.D.hl (W*w.D.r)) hT

/-- **Hardy for the near-nuclear loss of the calibrated trial, from the
classical pole cover.** Given H1 (`HardyPoleCover`, proved as
`calibrated_nuclearShortLoss_le_nuclearTruncField` in
`SharedCountHardyPoleCover`) and the measurability of the gated loss
(`CalibratedWindow.measurable_nuclear` there), `CalibratedHardyLoss` holds
for some constant. -/
theorem calibrated_hardy_loss_of_cover {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (cover : HardyPoleCover d M β) (meas : CalibratedNuclearMeasurable d M β) :
    ∃ CH : ℝ → ℝ → ℝ, CalibratedHardyLoss d M β CH := by
  obtain ⟨CH, core⟩ := calibrated_pole_hardy d M β
  exact ⟨CH, calibrated_hardy_of_pole_cover cover meas core⟩
