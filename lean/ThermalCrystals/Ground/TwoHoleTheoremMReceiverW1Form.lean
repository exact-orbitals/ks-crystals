import ThermalCrystals.Ground.LiftFormTerms
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gate
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Flux

/-! # Physical coefficients of the three signed form terms -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

local instance w1FormGraphInner {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (n : ℕ) (I : A →L[ℝ] B) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)


private def receiverFormProjection {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (I : A →L[ℝ] B) {C : Lp (A →L[ℝ] A) ∞ (volume : Measure Phys)} (T : SecondTagDomainAt I C) :
    T.Carrier →L[ℝ] Column 3 A :=
  (energyTransverse (n := 3) I).comp T.toGraph.toContinuousLinearMap

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n m p : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hn : M.q*l^3 = n+2} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {σ C a D : ℝ} {K : ℕ → ℝ}
    {Q : Γ.NormingExteriorForm hn g X Y σ C}

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 950000 in
/-- Transfer the actual weight inside a positive derivative of the
physical form. No unit bound on the spectator weight is required. -/
theorem PhysicalSecondTagFields.m1_form_move (F : PhysicalSecondTagFields Q a D K)
    (ha : 0 < a) (hD : 1 ≤ D) {b : Rep n} (A : Q.Carrier →L[ℝ] Q.Carrier)
    (act : ∀ z, Q.evaluation (A z) = twoHoleColumnMult (Λ.supercell l hl) b (Q.evaluation z))
    {d : ℕ} (hd : 0 < d) (dir : Fin d → Phys) :
    let I := Q.evaluation.restrictScalars ℝ
    letI : NormedSpace ℝ (energyGraph 3 I) :=
      (w1FormGraphInner (n := 3) I).toNormedSpace
    let T : SecondTagDomainAt I (F.lp 0 Fin.elim0) := F.varyingDomain ha hD
    let V := receiverFormProjection I T
    ∀ (u : Column 3 Q.Carrier) (v : T.Carrier),
      inner ℝ (secondTagFormAction (F.lp d dir) u) (A.compLpL 2 volume (V v)) =
        inner ℝ (m1FormFlux V (F.lp d dir) (A.compLpL 2 volume u)) v := by
  intro I T V u v
  have acts z : ⇑(Q.evaluation (A z)) =ᵐ[columnMeasure' (Λ.supercell l hl) n]
      fun x => (b x.2.2.2 : ℂ) * Q.evaluation z x := by
    rw [act]
    exact twoHoleColumnMult_ae ..
  exact m1_form_move_core V (F.lp d dir) A (F.lp_mask ha d hd dir _ A acts) u v

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1200000 in
/-- At [j,k] the only inputs from the form are the once-weighted,
localized [], [j], [k] columns through the same X order. -/
theorem PhysicalSecondTagFields.m1_form_rows (F : PhysicalSecondTagFields Q a D K)
    (ha : 0 < a) (hD : 1 ≤ D) (hK : ∀ d, 0 ≤ K d) (j k : Fin 3)
    {u uj uk : Column m (Column 3 Q.Carrier)} {f g₁ g₂ : List (Fin m) → ℝ}
    (hu : TopZeroHasRows p u f) (hj : TopZeroHasRows p uj g₁) (hk : TopZeroHasRows p uk g₂) :
    let I := Q.evaluation.restrictScalars ℝ
    letI : NormedSpace ℝ (energyGraph 3 I) :=
      (w1FormGraphInner (n := 3) I).toNormedSpace
    let T : SecondTagDomainAt I (F.lp 0 Fin.elim0) := F.varyingDomain ha hD
    let V := receiverFormProjection I T
    let B₁ := fun i => F.lp 1 (Fin.cons (yAxis i) Fin.elim0)
    let B₂ := F.lp 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
    TopZeroHasRows p (m1FormTerms V B₂ (B₁ k) (B₁ j) u uj uk)
      (fun b => Real.sqrt D * K 2 * f b + Real.sqrt D * K 1 * g₁ b + Real.sqrt D * K 1 * g₂ b) := by
  intro I T V B₁ B₂
  have dp := zero_lt_one.trans_le hD
  have norm : ‖V‖ ≤ Real.sqrt D := by
    simpa only [V, receiverFormProjection, one_div, inv_inv] using varying_transverse_norm I (F.lp 0 Fin.elim0) T
      (one_div_pos.mpr dp) ((div_le_one dp).mpr hD) hD (F.lp_comparison ha)
  have ba (i : Fin 3) : ∀ᵐ y ∂volume, ‖B₁ i y‖ ≤ K 1 := by
    simpa [B₁, yAxis, EuclideanSpace.single, PiLp.norm_single] using
      F.lp_bound 1 (Fin.cons (yAxis i) Fin.elim0)
  have bb : ∀ᵐ y ∂volume, ‖B₂ y‖ ≤ K 2 := by
    simpa [B₂, Fin.prod_univ_two, yAxis, EuclideanSpace.single, PiLp.norm_single] using
      F.lp_bound 2 (Fin.cons (yAxis j) (Fin.cons (yAxis k) Fin.elim0))
  exact m1_form_three V norm B₂ (B₁ k) (B₁ j) (hK 1) (hK 2) bb (ba k) (ba j) hu hj hk

end ThermalCrystals.Ground.GroundCell
