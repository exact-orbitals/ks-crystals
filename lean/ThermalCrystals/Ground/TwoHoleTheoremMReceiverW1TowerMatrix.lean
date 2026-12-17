import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedForm
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1SeedMatrix
import ThermalCrystals.Ground.LiftPhysicalDerivativeRows
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1TowerSeedRead

/-! # The undifferentiated form on the squared field test -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

/-- If two rows agree after one gate, their form pairings on the
twice-gated test agree. Apply the IMS inequality along a line in the
kernel of the gate. The left side is affine in the line parameter
and the right side is constant. -/
theorem m1_tower_ims_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B A : E →L[ℝ] E)
    (ims : ∀ z, inner ℝ (B z) (A (A z)) ≤ inner ℝ (B (A z)) (A z))
    {u v : E} (same : A u = A v) (θ : E) :
    inner ℝ (B u) (A (A θ)) = inner ℝ (B v) (A (A θ)) := by
  let d := u-v
  have zero : A d = 0 := by unfold d; rw [map_sub,same,sub_self]
  let slope := inner ℝ (B d) (A (A θ))
  let bound := inner ℝ (B (A θ)) (A θ) - inner ℝ (B θ) (A (A θ))
  have line (r : ℝ) : r * slope ≤ bound := by
    have h := ims (θ + r • d)
    have val : A (θ + r • d) = A θ := by rw [map_add,map_smul,zero,smul_zero,add_zero]
    rw [val,map_add,map_smul,inner_add_left,real_inner_smul_left] at h
    unfold slope bound
    linarith only [h]
  have eq : slope = 0 := by
    by_contra ne
    have h := line ((bound+1)/slope)
    rw [div_mul_cancel₀ _ ne] at h
    exact (lt_add_one bound).not_ge h
  unfold slope d at eq
  rw [map_sub,inner_sub_left] at eq
  exact sub_eq_zero.mp eq

variable {m p : ℕ} {H F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

open private split_x from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1StepTranspose

open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity GateKinetic PhysicalBoundary
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {B : ℕ → ℝ}
    {Q : E.NormingExteriorForm hn green X Y σ C}
    (F : PhysicalSecondTagFields Q a D B)
local notation "S" => Λ.supercell l hl

set_option maxHeartbeats 900000 in
/-- Compare the fine regular form with the paired seed only behind the
field gate on the support of the original receiver cutoff. B₀ stays on
the squared test. The three positive-order terms retain one gate. -/
theorem PhysicalSecondTagFields.m1_tower_seed_matrix
    (ha : 0 < a) (j k : Fin 3) (η : Cutoff 3)
    (inside : tsupport (⇑η) ⊆ ball (0 : Phys) a)
    {O : Set Phys} (sub : tsupport (⇑η) ⊆ O)
    (u : List (Fin 3) → Column 3 Q.Carrier)
    (g : List (Fin 3) → Fin 3 → Column 3 Q.Carrier)
    (step : ∀ w : List (Fin 3), w = [] ∨ w = [k] →
      HasHilbertWeakGradientN (u w) (fun i => g w i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g w i y = u (i::w) y)
    {b : Rep n} (G : FirstDerivatives S b)
    (perm : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q)
    (A : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (A z) = twoHoleColumnMult S b (Q.evaluation z))
    (fine : Column 3 Q.Carrier)
    (agree : ∀ᵐ y ∂volume, y ∈ tsupport (⇑η) →
      twoHoleColumnMult S b (Q.evaluation (fine y)) =
        twoHoleColumnMult S b (Q.evaluation (u [] y)))
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q.Carrier) :
    let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    let W := A.compLpL 2 (volume : Measure Phys)
    let q := jetColumn (fun y => ψ y • A θ)
    (∫ y, τ y * inner ℝ (F.op 0 Fin.elim0 y (fine y)) (A (A θ))) =
      inner ℝ (secondTagFormAction B₂ (W (cutColumn η (u [])))) q +
      inner ℝ (secondTagFormAction (B₁ k) (W (cutColumn η (u [j])))) q +
      inner ℝ (secondTagFormAction (B₁ j) (W (cutColumn η (u [k])))) q +
      inner ℝ (secondTagFormAction (F.lp 0 Fin.elim0) (cutColumn η (u [j,k]))) (W q) := by
  intro τ B₁ B₂ W q
  have compat : (Q.evaluation.restrictScalars ℝ).comp A =
      ((twoHoleColumnMult S b).restrictScalars ℝ).comp (Q.evaluation.restrictScalars ℝ) :=
    ContinuousLinearMap.ext fun z => act z
  have ims (y : Phys) (z : Q.Carrier) :
      inner ℝ (F.op 0 Fin.elim0 y z) (A (A z)) ≤
        inner ℝ (F.op 0 Fin.elim0 y (A z)) (A z) := by
    rw [F.mask_ims ha G perm A compat y z]
    exact le_add_of_nonneg_right (by positivity)
  have sj : tsupport (yTestDerivative j (⇑η * ψ)) ⊆ tsupport (⇑η) :=
    (tsupport_fderiv_apply_subset ℝ (yAxis j)).trans tsupport_mul_subset_left
  have st : tsupport τ ⊆ tsupport (⇑η) := (tsupport_fderiv_apply_subset ℝ (yAxis k)).trans sj
  refine Eq.trans ?_ (F.m1_seed_form_pair ha j k η inside sub u g step A act hs hc θ)
  apply integral_congr_ae
  filter_upwards [agree] with y e
  change τ y * inner ℝ (F.op 0 Fin.elim0 y (fine y)) (A (A θ)) =
    τ y * inner ℝ (F.op 0 Fin.elim0 y (u [] y)) (A (A θ))
  by_cases hy : y ∈ tsupport τ
  · have eq : A (fine y) = A (u [] y) := by
      apply physicalEvaluation_injective Q
      exact (act _).trans ((e (st hy)).trans (act _).symm)
    exact congrArg (fun r : ℝ => τ y * r)
      (m1_tower_ims_pair (F.op 0 Fin.elim0 y) A (ims y) eq θ)
  · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul,zero_mul]

end ThermalCrystals.Ground.GroundCell
