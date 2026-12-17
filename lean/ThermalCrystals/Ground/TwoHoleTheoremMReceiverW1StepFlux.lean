import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Step
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField
import ThermalCrystals.Ground.LiftStepFluxPair
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedPhysicalCap
import ThermalCrystals.Ground.LiftSecondTagFormFlux
import ThermalCrystals.Ground.PhysicalSecondTagFlux

/-! # Actual B₁(k) flux on the compactly supported previous form column -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity
open private translated_cost from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Step
open private receiverSeedColumnField receiverSeedColumnField_ae receiverSeedColumnField_difference_ae from
  ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedField

variable {m : ℕ} {X Q : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

set_option maxHeartbeats 750000 in
/-- Discrete product rule for the signed source. The price of the
new derivative falls on the first coefficient and the old form only. -/
theorem m1_step_flux_difference (P : X →L[ℝ] Column m Q) (hP : ‖P‖ ≤ 1)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) {c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l)
    (bound : ∀ᵐ y ∂volume, ‖B y‖ ≤ c) (u : Column 3 (Column m Q))
    (du : Fin 3 → Column 3 (Column m Q)) (weak : HasHilbertWeakGradientN u (fun i => du i))
    (j : Fin 3) (h : ℝ) :
    let e := EuclideanSpace.single j (1 : ℝ)
    (∀ᵐ y ∂volume, (translate (h • e) u) y ≠ 0 → ‖receiverMatrixDifference B e h y‖ ≤ l) →
    ‖difference e h (m1StepFlux P B u)‖ ≤ c * ‖du j‖ + l * ‖u‖ := by
  intro e cap
  let V := receiverSeedColumnField (m := m) B
  have bv : ∀ᵐ y ∂volume, ‖V y‖ ≤ c := by
    filter_upwards [bound, receiverSeedColumnField_ae (m := m) B] with y hy hb
    change V y = (B y).compLpL 2 (volume : Measure (Space m)) at hb
    rw [hb]
    exact ((B y).norm_compLpL_le (p := 2) (μ := (volume : Measure (Space m)))).trans hy
  have cv : ∀ᵐ y ∂volume, (translate (h • e) u) y ≠ 0 →
      ‖receiverMatrixDifference V e h y‖ ≤ l := by
    filter_upwards [cap, receiverSeedColumnField_difference_ae (m := m) B e h] with y hy he
    intro nz
    change receiverMatrixDifference V e h y =
      (receiverMatrixDifference B e h y).compLpL 2 (volume : Measure (Space m)) at he
    rw [he]
    exact ((receiverMatrixDifference B e h y).norm_compLpL_le
      (p := 2) (μ := (volume : Measure (Space m)))).trans (hy nz)
  have q : ‖P.adjoint‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).le.trans hP
  change ‖difference e h (P.adjoint.compLpL 2 volume (secondTagFormAction V u))‖ ≤ _
  rw [← difference_fiber, receiver_formAction_difference]
  refine (P.adjoint.norm_compLp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) q).trans
    ((norm_add_le _ _).trans (add_le_add ?_ (translated_cost _ _ u hl cv))))
  exact ((secondTagFormAction V).le_opNorm _).trans
    (mul_le_mul (secondTagFormAction_norm V hc bv) (difference_norm_le _ _ weak j h)
      (norm_nonneg _) hc)

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l m n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ}
    {Q : Γ.NormingExteriorForm hn g X Y σ C}

private abbrev stepAxis (j : Fin 3) : Phys := EuclideanSpace.single j (1 : ℝ)

set_option maxHeartbeats 900000 in
/-- Use the original field only on the segment where the translated
previous row is active. No derivative across the clipping sphere. -/
theorem PhysicalSecondTagFields.m1_step_flux_cap
    (F : PhysicalSecondTagFields Q a D K) (hK : ∀ d, 0 ≤ K d)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (P : W →L[ℝ] Column m Q.Carrier) (hP : ‖P‖ ≤ 1)
    (u : Column 3 (Column m Q.Carrier)) (du : Fin 3 → Column 3 (Column m Q.Carrier))
    (weak : HasHilbertWeakGradientN u (fun i => du i))
    {U : Set Phys} (cU : IsCompact U) (inside : U ⊆ ball (0 : Phys) a)
    (supp : ∀ᵐ y ∂volume, y ∉ U → u y = 0) (j k : Fin 3) :
    let B := F.lp 1 (Fin.cons (stepAxis k) Fin.elim0)
    ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖difference (stepAxis j) h (m1StepFlux P B u)‖ ≤
      K 1 * ‖du j‖ + K 2 * ‖u‖ := by
  intro B
  let e := stepAxis j
  let v : Fin 1 → Phys := Fin.cons (stepAxis k) Fin.elim0
  have norm (i : Fin 3) : ‖stepAxis i‖ = 1 := by simp [stepAxis, EuclideanSpace.single, PiLp.norm_single]
  have b : ∀ᵐ y ∂volume, ‖B y‖ ≤ K 1 := by
    simpa [B, norm] using F.lp_bound 1 (Fin.cons (stepAxis k) Fin.elim0)
  filter_upwards [eventually_receiver_segment_in_chart u e isOpen_ball cU inside supp] with h hh
  refine m1_step_flux_difference P hP B (hK 1) (hK 2) b u du weak j h ?_
  have eq : ⇑B =ᵐ[volume] F.op 1 v := F.lp_ae 1 v
  have moved := (measurePreserving_add_right (volume : Measure Phys) (h • e)).quasiMeasurePreserving.ae_eq_comp eq
  filter_upwards [receiverMatrixDifference_ae B e h, eq, moved, hh] with y hy he ht seg
  intro nz
  change B (y + h • e) = F.op 1 v (y + h • e) at ht
  change ‖receiverMatrixDifference B e h y‖ ≤ _
  rw [hy, he, ht]
  refine receiver_line_difference_norm (F.op 1 v) (F.op 2 (Fin.cons e v)) e y h (K 2) (hK 2)
    (F.continuous 2 _) (fun t h => F.operator_line 1 v e (seg nz t h)) ?_
  intro t _
  simpa [e, v, Fin.prod_univ_two, norm] using F.bound 2 (Fin.cons e v) (y + t • e)

end ThermalCrystals.Ground.GroundCell
