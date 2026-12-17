import ThermalCrystals.Ground.TheoremJTestedEquation
import ThermalCrystals.Ground.TwoHoleTheoremMPhysicalReceiverForm
import ThermalCrystals.Ground.TwoHoleTheoremMChartIntegrability
import ThermalCrystals.Ground.TwoHoleTheoremMRawTensor
import ThermalCrystals.Ground.TwoHoleTheoremMCuspJetReadout
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverFubini
import ThermalCrystals.Ground.TwoHoleTheoremMBareTests
import ThermalCrystals.Ground.TwoHoleTheoremMPhysicalGaugeModel
import ThermalCrystals.Ground.TwoHoleTheoremMSourceSupport

/-! # Theorem M: bare physical row to the punctured M3 row -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

universe u v

/-- Instantiating the raw projected law on the test chart now gives the
M3 residual on punctured tests. The assumptions retain only the bare
ground tensor law and its three a.e. base identifications. The first-cusp
rate, the smooth test multiplier, the receiver weights and Fubini, and
the weak differentiation all use the actual fields of that row. -/
theorem twoHoleTheoremM_ground_receiver_adapter (d : ℕ) (Z ζ : ℝ)
    {ψ : PartialWaveSpace d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport ψ)
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
    [IsScalarTower ℝ ℂ K] [CompleteSpace K]
    {Q : Type v} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [InnerProductSpace ℝ Q]
    [IsScalarTower ℝ ℂ Q] [CompleteSpace Q]
    (U G : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → K)
    (V : List (Fin (2 * d + 3)) → List (Fin 3) → PartialWaveSpace d × Phys → Q)
    (hU : IsMixedSobolevJet (d + 4) 2 U) (hG : IsMixedSobolevJet (d + 2) 2 G)
    (hV : IsMixedSobolevJet (d + 3) 2 V)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (Θ : K →L[ℂ] ℂ) (b : Phys → Q →L[ℂ] ℂ)
    (hb : MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume)
    (O : Set (PartialWaveSpace d × Phys)) (inside : tsupport ψ ×ˢ tsupport φ ⊆ O)
    (u g q : PartialWaveSpace d × Phys → ℂ)
    (eq : ∀ χ : PartialWaveSpace d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ tsupport ψ →
      (∫ z in O, twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u g q z) = 0) :
    let κ := Z / ((d : ℝ) + 1)
    let inv := fun z : PartialWaveSpace d × Phys =>
      Real.exp (-κ * ‖z.1‖) * Real.exp (-ζ * ‖z.2‖)
    let F := (twoHoleReceiverScalarTest (twoHoleReceiverSourceTest ζ φ)
      (twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hφc) Θ).restrictScalars ℝ
    let A := (twoHoleReceiverScalarTest (twoHoleReceiverKineticTest ζ φ)
      (twoHoleReceiverKineticTest_memLp ζ φ hφ hφc) Θ).restrictScalars ℝ
    let B := (twoHoleReceiverDualTest (fun y => twoHoleReceiverSourceTest ζ φ y • b y) hb).restrictScalars ℝ
    u =ᵐ[volume.restrict O] (fun z => inv z • Θ (U [] [] z)) →
    g =ᵐ[volume.restrict O] (fun z => inv z • Θ (G [] [] z)) →
    q =ᵐ[volume.restrict O] (fun z => inv z • b z.2 (V [] [] z)) →
    ∫ X, ψ X • twoHoleTheoremM_lifted_test_residual d κ U G V
      (A - (κ ^ 2 / 2 : ℝ) • F) F B X = 0 := by
  intro κ inv F A B hu hg hq
  obtain ⟨M⟩ := twoHoleTheoremM_physical_gauge_model d Z away
  let χ := M.forward * ψ
  have hχ : ContDiff ℝ ∞ χ := M.smooth_forward.mul hψ
  have hcχ : HasCompactSupport χ := hcψ.mul_left
  have hχs : tsupport χ ⊆ tsupport ψ := tsupport_mul_subset_right
  have mU := hU.memLp [] [] (by simp) (by simp)
  have mG := hG.memLp [] [] (by simp) (by simp)
  have mV := hV.memLp [] [] (by simp) (by simp)
  have row := twoHoleTheoremM_raw_tensor_normalize κ Z ζ χ φ hχ hcχ
    (fun h => away (hχs h)) hφ hφc O (fun _ h => inside ⟨hχs h.1, h.2⟩)
    Θ b hb (U [] []) (G [] []) (V [] []) mU mG mV u g q hu hg hq (eq χ hχ hcχ hχs)
  have hr := twoHoleTheoremM_projected_receiver_row ζ φ hφ hφc Θ b hb
    (U [] []) (G [] []) (V [] []) mU mG mV
    (twoHoleTheoremM_bare_mass_test κ χ) (twoHoleTheoremM_bare_kinetic_test κ Z χ)
    (twoHoleTheoremM_bare_mass_test_memLp κ χ hχ.continuous hcχ)
    (twoHoleTheoremM_bare_kinetic_test_memLp κ Z χ hχ hcχ (fun h => away (hχs h))) row
  exact twoHoleTheoremM_punctured_residual_of_projected_receiver hψ hcψ away M U G V
    hU hG hV A F B hr

end ThermalCrystals.Ground
end

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.GroundCell
open AxisBootstrap PhysicalBoundary

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
  {E : GroundCell M l hl} {hN : M.q * l ^ 3 = n + 2}
  {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
  {X Y : Cell} {δ C a D : ℝ} {B : ℕ → ℝ}
  {Q : E.NormingExteriorForm hN g X Y δ C}

local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n

/-- Instantiate all three base identities and the tested integrability
on one chart. The inputs are the physical bare weak equation, the
already paired G2 source law, and the actual M2/G2 bases. Neither a
separate bare jet nor an additional exterior-form carrier is used. -/
theorem m3_same_chart_receiver (F : PhysicalSecondTagFields Q a D B)
    (θ : Q.Carrier) (δmask : ℝ) {d : ℕ} (O : Set (Chart d))
    (hO : MeasurableSet O) (hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) a)
    {ψ : PartialWaveSpace d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport ψ)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (inside : tsupport ψ ×ˢ tsupport φ ⊆ O)
    (bare src : Chart d → H) (rawB : Chart d → ℂ)
    (U G : List (Fin (2 * d + 3)) → List (Fin 3) → Chart d → H)
    (V : List (Fin (2 * d + 3)) → List (Fin 3) → Chart d → Q.Carrier)
    (hU : IsMixedSobolevJet (d + 4) 2 U) (hG : IsMixedSobolevJet (d + 2) 2 G)
    (hV : IsMixedSobolevJet (d + 3) 2 V) :
    let Z := twoHoleSiteCharge M l hl X
    let ζ := twoHoleSiteCharge M l hl Y
    let κ := Z / ((d : ℝ) + 1)
    let J := twoHoleSmoothMask S n X Y δmask
    let Θ := Q.evaluation θ
    let u := fun z => inner ℂ Θ (bare z)
    let b := m3ReceiverForm F θ
    let q := fun z : Chart d =>
      E.twoHoleRegularFormPair hN g X Y Z ζ 0 z.2 Θ (J (bare z))
    let hb := m3ReceiverForm_test_memLp F θ ζ hφ.continuous hcφ
    let P := (twoHoleReceiverScalarTest (twoHoleReceiverSourceTest ζ φ)
      (twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hcφ) (innerSL ℂ Θ)).restrictScalars ℝ
    let A := (twoHoleReceiverScalarTest (twoHoleReceiverKineticTest ζ φ)
      (twoHoleReceiverKineticTest_memLp ζ φ hφ hcφ) (innerSL ℂ Θ)).restrictScalars ℝ
    let T := (twoHoleReceiverDualTest (fun y => twoHoleReceiverSourceTest ζ φ y • b y) hb).restrictScalars ℝ
    J Θ = Θ →
    U [] [] =ᵐ[volume.restrict O] (fun z =>
      J (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) • bare z)) →
    (fun z => Q.evaluation (V [] [] z)) =ᵐ[volume.restrict O] U [] [] →
    G [] [] =ᵐ[volume.restrict O] (fun z => J (src z)) →
    (fun z => inner ℂ Θ (J (src z))) =ᵐ[volume.restrict O]
      (fun z => -(Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) * rawB z) →
    WeakPoissonOn O u (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + (-rawB z) - q z) →
    ∫ r, ψ r • twoHoleTheoremM_lifted_test_residual d κ U G V
      (A - (κ ^ 2 / 2 : ℝ) • P) P T r = 0 := by
  intro Z ζ κ J Θ u b q hb P A T fixed liftedBase compat srcBase paired wp
  have base := twoHoleTheoremM_commute_forward_gauge S X Y δmask κ ζ O bare (U [] []) liftedBase
  have hu := twoHoleTheoremM_kinetic_base_readout S X Y δmask κ ζ Θ fixed O bare (U [] []) base
  have hg := twoHoleTheoremM_source_base_readout S X Y δmask κ ζ Θ O src (G [] []) rawB srcBase paired
  have hq := m3ReceiverForm_ae_of_masked_jet F θ κ ζ δmask O hO hy bare (U [] []) (V [] []) base compat
  have eq (χ : PartialWaveSpace d → ℝ) (hχ : ContDiff ℝ ∞ χ)
      (hcχ : HasCompactSupport χ) (hs : tsupport χ ⊆ tsupport ψ) :
      (∫ z in O, twoHoleTheoremM_raw_tensor_residual Z ζ χ φ u (fun z => -rawB z) q z) = 0 :=
    twoHoleTheoremM_raw_tensor_of_matched_weakPoisson κ Z ζ χ φ hχ hcχ
      (fun h => away (hs h)) hφ hcφ O (fun _ hz => inside ⟨hs hz.1, hz.2⟩)
      (innerSL ℂ Θ) b hb (U [] []) (G [] []) (V [] [])
      (hU.memLp [] [] (by simp) (by simp)) (hG.memLp [] [] (by simp) (by simp))
      (hV.memLp [] [] (by simp) (by simp)) u (fun z => -rawB z) q wp hu hg hq
  exact twoHoleTheoremM_ground_receiver_adapter d Z ζ hψ hcψ away U G V hU hG hV
    φ hφ hcφ (innerSL ℂ Θ) b hb O inside u (fun z => -rawB z) q eq hu hg hq

end ThermalCrystals.Ground.GroundCell
end

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

namespace GroundCell

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
  (E : GroundCell M l hl)

local notation "S" => Λ.supercell l hl
local notation "n" => (M.q * l ^ 3 - 2)
local notation "K" => ColumnSpace' S n

/-- Read a rectangular frozen base on any smaller chart ball. -/
private theorem m3_base_on_common_ball {d : ℕ} {L r s : ℝ} (hr : L ≤ r) (hs : L ≤ s)
    {P : Chart d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Chart d)),
      z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → P z) :
    ∀ᵐ z ∂(volume.restrict (ball (0 : Chart d) L)), P z := by
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [h] with z hz hL
  have hnorm := mem_ball_zero_iff.mp hL
  exact hz (mem_ball_zero_iff.mpr (((norm_fst_le z).trans_lt hnorm).trans_le hr))
    (mem_ball_zero_iff.mpr (((norm_snd_le z).trans_lt hnorm).trans_le hs))

/-- The literal zero cell shift in the bare law leaves the two Coulomb poles and
subtracts the tested first-tag source and regular form. -/
private theorem m3_physical_source_zero_shift {d : ℕ} (Z ζ : ℝ) (u q rawB : Chart d → ℂ) :
    physicalSource Z ζ u (fun p => ((0 : ℝ) : ℂ) * u p - q p - rawB p) 0 =
      (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + (-rawB z) - q z) := by
  funext z
  simp only [physicalSource, pole, Pi.zero_apply, add_zero, Complex.ofReal_zero, zero_mul,
    zero_sub, div_eq_mul_inv]
  abel

/-- On a common physical chart, the exact M2 and G2 bases give the off-axis M3 residual.
The `8δ/l` auxiliary form is only used to invoke the bare equation. The receiver test
and regular form in the residual are both read on the actual M2 carrier at `δ/(2l)`. -/
theorem m3_physical_same_chart_receiver (hN : 2 ≤ M.q * l ^ 3)
    {hN' : M.q * l ^ 3 = n + 2}
    (g g' : GreenLocalRepresentative S E.cell.green) (c R : Phys)
    {δ L a C Caux Bd Bs aF D : ℝ} {B : ℕ → ℝ}
    (hδ : 0 < δ) (hL : 0 < L) (hsep : ChartSeparated M c a) (haF : L ≤ aF)
    (hfit : ‖toCoordCLM S‖ * L < 1 / 2)
    (hgeo : ∀ x y : Phys, x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius S) ∧
      ‖greenProjection S x‖ ≤ δ / 2 / (l : ℝ) ∧
      cellPoint S (R - c + y - x) ≠ 0)
    (hp0 : cellPoint S (R - c) ≠ 0)
    (hpy : ∀ y : Phys, ‖y‖ < L → cellPoint S (R - c + y - 0) ≠ 0)
    (q₀ : SectorConfig n)
    (hq₀ : ∀ i, 2 * (δ / (l : ℝ)) ≤ dist (cellPoint S c) (q₀ i).1)
    (hLinj : L ≤ greenInjectivityRadius S)
    (Qaux : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R)
      (8 * δ / (l : ℝ)) Caux)
    (cut : FieldTagCutoffs S)
    (hχ : EqOn cut.χ 1 (closedBall c L)) (hη : EqOn cut.η 1 (closedBall R L))
    (hcont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R δ z.1 z.2)
      (ball 0 L))
    (hInc : ∀ z ∈ closedBall (0 : Phys × Phys) L,
      ∀ q ∈ twoHoleExteriorSet n (cellPoint S c) (cellPoint S R) (δ / (l : ℝ)),
        |E.twoHolePotentialIncrement hN' g (cellPoint S c) (cellPoint S R) z q| ≤ Bd)
    (hsel : ∀ y ∈ closedBall (0 : Phys) L,
      |twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y| ≤ Bs)
    {Q : E.NormingExteriorForm hN' g (cellPoint S c) (cellPoint S R) (δ / 2 / (l : ℝ)) C}
    (F : PhysicalSecondTagFields Q aF D B) (θ : Q.Carrier)
    (hfix : E.twoHolePhysicalSmoothMask c R (8 * δ) (Q.evaluation θ) = Q.evaluation θ)
    {d : ℕ} (i : Fin (2 * d + 1))
    {ψ : PartialWaveSpace d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (away : (0 : PartialWaveSpace d) ∉ tsupport ψ)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (inside : tsupport ψ ×ˢ tsupport φ ⊆ ball (0 : Chart d) L)
    (U G : List (Fin (2 * d + 3)) → List (Fin 3) → Chart d → K)
    (V : List (Fin (2 * d + 3)) → List (Fin 3) → Chart d → Q.Carrier)
    (hU : IsMixedSobolevJet (d + 4) 2 U) (hG : IsMixedSobolevJet (d + 2) 2 G)
    (hV : IsMixedSobolevJet (d + 3) 2 V)
    {rU sU rG sG : ℝ} (hrU : L ≤ rU) (hsU : L ≤ sU) (hrG : L ≤ rG) (hsG : L ≤ sG) :
    let Z := twoHoleSiteCharge M l hl (cellPoint S c)
    let ζ := twoHoleSiteCharge M l hl (cellPoint S R)
    let κ := twoHoleKappa Z d
    let Θ := Q.evaluation θ
    let J₀ := E.twoHolePhysicalSmoothMask c R (8 * δ)
    let b := m3ReceiverForm F θ
    let hb := m3ReceiverForm_test_memLp F θ ζ hφ.continuous hcφ
    let P := (twoHoleReceiverScalarTest (twoHoleReceiverSourceTest ζ φ)
      (twoHoleReceiverSourceTest_memLp ζ φ hφ.continuous hcφ) (innerSL ℂ Θ)).restrictScalars ℝ
    let A := (twoHoleReceiverScalarTest (twoHoleReceiverKineticTest ζ φ)
      (twoHoleReceiverKineticTest_memLp ζ φ hφ hcφ) (innerSL ℂ Θ)).restrictScalars ℝ
    let T := (twoHoleReceiverDualTest (fun y => twoHoleReceiverSourceTest ζ φ y • b y) hb).restrictScalars ℝ
    (∀ᵐ z ∂(volume : Measure (Chart d)), z.1 ∈ ball 0 rU → z.2 ∈ ball 0 sU →
      U [] [] z = J₀ (E.twoHoleLiftedMode hN c R Z ζ d i z)) →
    (fun z => Q.evaluation (V [] [] z)) =ᵐ[volume] U [] [] →
    (∀ᵐ z ∂(volume : Measure (Chart d)), z.1 ∈ ball 0 rG → z.2 ∈ ball 0 sG →
      G [] [] z = E.twoHoleDepthSmoothMask c R δ 0
        (E.twoHoleLiftedSource hN g' c R Z ζ (δ / 2) d i z)) →
    ∫ r, ψ r • twoHoleTheoremM_lifted_test_residual d κ U G V
      (A - (κ ^ 2 / 2 : ℝ) • P) P T r = 0 := by
  intro Z ζ κ Θ J₀ b hb P A T uBase compat gBase
  let O := ball (0 : Chart d) L
  let J := twoHoleSmoothMask S n (cellPoint S c) (cellPoint S R) (8 * δ / (l : ℝ))
  let bare (z : Chart d) := E.twoHoleHarmonicCoeff hN c R d i ‖z.1‖ z.2
  let u (z : Chart d) := inner ℂ Θ (bare z)
  let src := E.twoHoleLiftedSource hN g' c R Z ζ (δ / 2) d i
  let rawB := E.twoHoleTestedBSource hN g c R δ d i Θ
  let q (z : Chart d) :=
    E.twoHoleRegularFormPair hN' g (cellPoint S c) (cellPoint S R) Z ζ 0 z.2 Θ (J (bare z))
  have eJ : E.twoHoleDepthSmoothMask c R δ 0 = J := by
    simp [twoHoleDepthSmoothMask, twoHolePhysicalSmoothMask, J]
  have hy : ∀ z ∈ O, z.2 ∈ closedBall (0 : Phys) aF := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact (norm_snd_le z).trans ((mem_ball_zero_iff.mp hz).le.trans haF)
  have hdomain : ∃ δ' : ℝ, 0 < δ' ∧ TwoHoleFormDomain (cellPoint S c) (cellPoint S R) δ' Θ :=
    ⟨δ / 2 / (l : ℝ), div_pos (by positivity) (Nat.cast_pos.2 hl),
      (Q.mem_domain_iff Θ).mpr ⟨θ, rfl⟩⟩
  have hcR : cellPoint S R - cellPoint S c ≠ 0 := by
    simpa only [cellPoint_sub_phys] using hp0
  have wp₀ := E.testedEquation_instance hN (hN' := hN') g c R hδ hL
    (Zs := Z) (ζs := ζ) rfl rfl hLinj hcR Qaux cut hχ hη hcont hInc hsel d i hfix hdomain
  have wp : WeakPoissonOn O u (fun z => (Z / ‖z.1‖ + ζ / ‖z.2‖) • u z + (-rawB z) - q z) := by
    change WeakPoissonOn O u (physicalSource Z ζ u
      (fun p => ((0 : ℝ) : ℂ) * u p - q p - rawB p) 0) at wp₀
    rw [m3_physical_source_zero_shift] at wp₀
    exact wp₀
  have uBase' : U [] [] =ᵐ[volume.restrict O] (fun z =>
      J (Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) • bare z)) :=
    m3_base_on_common_ball hrU hsU uBase
  have gBase' : G [] [] =ᵐ[volume.restrict O] (fun z => J (src z)) := by
    rw [← eJ]
    exact m3_base_on_common_ball hrG hsG gBase
  have coupled : (fun z => inner ℂ Θ (J (src z))) =ᵐ[volume.restrict O]
      (fun z => -(Real.exp (κ * ‖z.1‖ + ζ * ‖z.2‖) : ℂ) * rawB z) := by
    rw [← eJ]
    exact E.m3_ae_inner_liftedSource_eq_of_fixed hN g g' c R hsep hδ Z ζ d i Θ hfix
      hfit hgeo hp0 hpy q₀ hq₀
  exact m3_same_chart_receiver F θ (8 * δ / (l : ℝ)) O measurableSet_ball hy
    hψ hcψ away φ hφ hcφ inside bare src rawB U G V hU hG hV hfix uBase'
    (ae_restrict_of_ae compat) gBase' coupled wp

end GroundCell

end ThermalCrystals.Ground
