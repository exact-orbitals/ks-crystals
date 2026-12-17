import ThermalCrystals.Ground.LiftSecondTagFormFlux
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine

/-! # The three signed form terms at receiver order two -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity

variable {m p : ℕ} {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Only the lower form column, without any receiver gradient of it. -/
def m1FormFlux (V : E →L[ℝ] Column 3 F) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)) :
    Column 3 F →L[ℝ] E := V.adjoint.comp (secondTagFormAction B)

theorem m1_form_move_core (V : E →L[ℝ] Column 3 F)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)) (A : F →L[ℝ] F)
    (comm : ∀ᵐ y ∂volume, ∀ z θ : F, inner ℝ (B y z) (A θ) = inner ℝ (B y (A z)) θ)
    (u : Column 3 F) (v : E) :
    inner ℝ (secondTagFormAction B u) (A.compLpL 2 volume (V v)) =
      inner ℝ (m1FormFlux V B (A.compLpL 2 volume u)) v := by
  exact (secondTagFormAction_mask_pair B A comm u (V v)).trans
    ((adjoint_inner_left V v (secondTagFormAction B (A.compLpL 2 volume u))).symm)

theorem m1_form_one (V : E →L[ℝ] Column 3 F)
    {D : ℝ} (hV : ‖V‖ ≤ Real.sqrt D)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    {K : ℝ} (hK : 0 ≤ K) (bound : ∀ᵐ y ∂volume, ‖B y‖ ≤ K)
    {u : Column m (Column 3 F)} {f : List (Fin m) → ℝ} (hu : TopZeroHasRows p u f) :
    TopZeroHasRows p ((m1FormFlux V B).compLpL 2 volume u)
      (fun b => (Real.sqrt D * K) * f b) := by
  refine topZero_rows_fiber (m1FormFlux V B) (D := Real.sqrt D * K) ?_ hu
  have h : ‖V.adjoint‖ ≤ Real.sqrt D := (LinearIsometryEquiv.norm_map _ _).le.trans hV
  exact (V.adjoint.opNorm_comp_le _).trans
    (mul_le_mul h (secondTagFormAction_norm B hK bound) (norm_nonneg _) (Real.sqrt_nonneg _))

/-- Keep the two first derivatives ordered even for j = k. -/
def m1FormTerms (V : E →L[ℝ] Column 3 F)
    (B₂ Bk Bj : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (u uj uk : Column m (Column 3 F)) : Column m E :=
  -((m1FormFlux V B₂).compLpL 2 volume u) -
    (m1FormFlux V Bk).compLpL 2 volume uj - (m1FormFlux V Bj).compLpL 2 volume uk

theorem m1_form_three (V : E →L[ℝ] Column 3 F)
    {D : ℝ} (hV : ‖V‖ ≤ Real.sqrt D)
    (B₂ Bk Bj : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (h₂ : ∀ᵐ y ∂volume, ‖B₂ y‖ ≤ e)
    (hk : ∀ᵐ y ∂volume, ‖Bk y‖ ≤ c) (hj : ∀ᵐ y ∂volume, ‖Bj y‖ ≤ c)
    {u uj uk : Column m (Column 3 F)} {f g h : List (Fin m) → ℝ}
    (hu : TopZeroHasRows p u f) (hj' : TopZeroHasRows p uj g) (hk' : TopZeroHasRows p uk h) :
    TopZeroHasRows p (m1FormTerms V B₂ Bk Bj u uj uk)
      (fun b => Real.sqrt D * e * f b + Real.sqrt D * c * g b + Real.sqrt D * c * h b) := by
  simpa only [m1FormTerms, neg_one_smul, abs_neg, abs_one, one_mul] using
    topZero_rows_sub (topZero_rows_sub
      (topZero_rows_smul (-1) (m1_form_one V hV B₂ he h₂ hu))
      (m1_form_one V hV Bk hc hk hj')) (m1_form_one V hV Bj hc hj hk')

end ThermalCrystals.Ground.LiftRegularity
