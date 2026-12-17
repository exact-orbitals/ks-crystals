import ThermalCrystals.Ground.LiftReceiverStep
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepChart
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedFieldIMS
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate

/-! # The matched empty-X graph at receiver order two -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace ENNReal Topology

open ThermalCrystals.Ground.LiftRegularity in
local instance stepPhysicalGraphInner {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (I : F →L[ℝ] E) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

namespace ThermalCrystals.Ground.LiftRegularity
variable {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 1500000 in
/-- No second-order form or third-order kinetic input. The two finite
coefficient bounds are applied on the support of the actual cut rows. -/
theorem m1_seed_at {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (A : Q →L[ℝ] Q) (J : H →L[ℝ] H) (E : H →L[ℝ] Y)
    (cmp : I.comp A = J.comp I) (sym : J.toLinearMap.IsSymmetric)
    (B C : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) {Ω : Set Phys}
    (ξ : Cutoff 3) (inside : tsupport (⇑ξ) ⊆ Ω) (j k : Fin 3)
    {D L M : ℝ} (hD : 1 ≤ D) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (coerc : ∀ᵐ y ∂volume, ∀ v : Q, (1/D) * ‖v‖ ^ 2 ≤ inner ℝ (B y v) v ∧
      inner ℝ (B y v) v ≤ D * ‖v‖ ^ 2)
    (ims : ∀ᵐ y ∂volume, ∀ v : Q,
      inner ℝ (B y (A v)) (A v) ≤ inner ℝ (B y v) (A (A v)) + ‖E (I v)‖ ^ 2)
    (cap : ∀ u : Column 3 (energyGraph m I),
      (∀ᵐ y ∂volume, y ∉ tsupport (⇑ξ) → u y = 0) →
      ∀ᶠ h : ℝ in 𝓝[≠] 0,
        let R := receiverMatrixDifference B (yAxis j) h
        (∀ᵐ y ∂volume, ∀ v θ : Q, inner ℝ (R y v) (A θ) = inner ℝ (R y (A v)) θ) ∧
        (∀ᵐ y ∂volume, (translate (h • yAxis j) u) y ≠ 0 → ‖R y‖ ≤ L))
    (flux : ∀ (u : Column 3 (Column m Q)) (du : Fin 3 → Column 3 (Column m Q)),
      HasHilbertWeakGradientN u (fun i => du i) → (∀ᵐ y ∂volume, y ∉ tsupport (⇑ξ) → u y = 0) →
      ∀ᶠ h : ℝ in 𝓝[≠] 0,
        ‖difference (yAxis j) h (m1StepFlux (energyTransverse (n := m) I) C u)‖ ≤ L * ‖du j‖ + M * ‖u‖) :
    M1SeedAt (m := m) I inj A J cmp B C Ω ξ j k := by
  unfold M1SeedAt
  intro V P T K c val grad w dw read G u law
  let W := cutEnergy V ξ (dw k)
  let R := receiverSeedXField P B
  let f := cutColumn ξ G - K.compLpL 2 volume (chartError V ξ (dw k))
  let S := m1StepFlux P C (cutColumn ξ u)
  let U := T.compLpL 2 volume (energyTransverse (n := 3) V W)
  let Z := E.compLpL 2 (volume : Measure (Space m))
  let du := fun i => cutColumn (cutDeriv i ξ) u +
    cutColumn ξ ((P.comp T).compLpL 2 volume (energyTransverse (n := 3) V (dw i)))
  have pair : P.comp T = (A.compLpL 2 volume).comp P :=
    ContinuousLinearMap.ext fun v => transverseMask_transverse I A J cmp v
  have hP : ‖P‖ ≤ 1 := energyTransverse_norm_le (n := m) I
  have supportU : ∀ᵐ y ∂volume, y ∉ tsupport (⇑ξ) → U y = 0 :=
    receiver_seed_masked_predecessor_support V T ξ (dw k)
  have sourceR := cap U supportU
  have localR : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      let R' := receiverMatrixDifference R (yAxis j) h
      (∀ᵐ y ∂volume, ∀ x z, inner ℝ (R' y x) (T z) = inner ℝ (R' y (T x)) z) ∧
      (∀ᵐ y ∂volume, (translate (h • yAxis j) U) y ≠ 0 → ‖R' y‖ ≤ L) :=
    sourceR.mono fun h ht =>
      receiver_seed_x_field_step P hP T A pair B (yAxis j) h L
        (fun y => (translate (h • yAxis j) U) y ≠ 0) ht.1 ht.2
  have fluxInput := m1_step_flux_input V (energyValue_injective I inj) P T ξ w dw read
  have supp := fluxInput.1
  have weak := fluxInput.2
  have localS : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖difference (yAxis j) h S‖ ≤
      L * ‖du j‖ + M * ‖cutColumn ξ u‖ := flux (cutColumn ξ u) du weak supp
  have symK : K.toLinearMap.IsSymmetric := symmetric_column_pair J sym
  have pos := zero_lt_one.trans_le hD
  have lo := (div_le_one pos).mpr hD
  have price := add_nonneg (mul_nonneg hL (norm_nonneg (du j)))
    (mul_nonneg hM (norm_nonneg (cutColumn ξ u)))
  have lifted := m1_y_step_gain V R T K Z c symK (one_div_pos.mpr pos) lo hD hL price
    (receiver_seed_x_field_comparison P hP B lo hD coerc)
    (receiver_seed_x_field_ims (m := m) I inj A J E cmp sym B ims) W f S
    (m1_step_localize V P T K c symK R C ξ inside (dw k) G u law) j localR localS
  exact ⟨lifted.choose, lifted.choose_spec.1⟩

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal
open private m1_lift_weight from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ}
    {Q : Γ.NormingExteriorForm hn g X Y σ C}
local notation "S" => Λ.supercell l hl

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1300000 in
/-- Use the prescribed lift on any test region inside the coefficient chart.
Only the compactly supported rows at ξ enter the two local difference bounds. -/
theorem PhysicalSecondTagFields.m1_empty_x_graph_on
    (F : PhysicalSecondTagFields Q a D K) (ha : 0 < a) (hD : 1 ≤ D) (hK : ∀ d, 0 ≤ K d)
    {b : Rep n} (G : FirstDerivatives S b) (perm : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q)
    {Ω : Set Phys} (dom : Ω ⊆ ball (0 : Phys) a)
    (m : ℕ) (ξ : Cutoff 3) (inside : tsupport (⇑ξ) ⊆ Ω) (j k : Fin 3) :
    let I := Q.evaluation.restrictScalars ℝ
    let J := (twoHoleColumnMult S b).restrictScalars ℝ
    ∀ (A : Q.Carrier →L[ℝ] Q.Carrier) (cmp : I.comp A = J.comp I),
      M1SeedAt (m := m) I (physicalEvaluation_injective Q) A J cmp (F.lp 0 Fin.elim0)
        (F.lp 1 (Fin.cons (yAxis k) Fin.elim0)) Ω ξ j k := by
  intro I J A cmp
  have sy : J.toLinearMap.IsSymmetric := fun u v =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S b)) u v)
  have act v : Q.evaluation (A v) = twoHoleColumnMult S b (Q.evaluation v) :=
    DFunLike.congr_fun cmp v
  have acts v : ⇑(Q.evaluation (A v)) =ᵐ[columnMeasure' S n]
      fun p => (b p.2.2.2 : ℂ) * Q.evaluation v p := by
    rw [act]
    exact twoHoleColumnMult_ae ..
  refine m1_seed_at I (physicalEvaluation_injective Q) A J (spectatorIMSMap S G)
    cmp sy _ _ ξ inside j k hD (hK 1) (hK 2) (F.lp_comparison ha) ?_ ?_ ?_
  · filter_upwards [F.lp_mask_ims ha G perm A cmp] with y hy
    exact fun v => (hy v).le
  · intro u supp
    have norm : ‖yAxis j‖ = 1 := by simp [yAxis, EuclideanSpace.single, PiLp.norm_single]
    simpa only [norm, mul_one] using F.receiver_seed_local_coefficient_data ha (hK 1) _ A acts
      (yAxis j) u ξ.hasCompactSupport (inside.trans dom) supp
  · intro u du weak supp
    exact F.m1_step_flux_cap hK (energyTransverse (n := m) I) (energyTransverse_norm_le (n := m) I)
      u du weak ξ.hasCompactSupport (inside.trans dom) supp j k

end ThermalCrystals.Ground.GroundCell
