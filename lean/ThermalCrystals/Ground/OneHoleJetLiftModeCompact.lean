import ThermalCrystals.Ground.LiftChartCutoff
import ThermalCrystals.Ground.OneHoleJetLiftWeakColumns

/-! # Lower orders from the fourth derivative of a compact source

Only the undifferentiated column needs a support condition. Translating
by the diameter separates the two open balls. The weak Green identity
then supplies all the lower norms used in the two resolvent equations.
-/

noncomputable section
open MeasureTheory Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem mode_diameter (f : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) {R : ℝ} (hR : 0 < R)
    (supp : ∀ᵐ x ∂volume, x ∉ ball (0:Space 3) R → f x = 0) (i : Fin 3) :
    ‖f‖ ≤ (2*R)*‖g i‖ := by
  let e := EuclideanSpace.single i (1:ℝ)
  let a := (2*R) • e
  have len : ‖a‖ = 2*R := by
    simp only [a,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*R)]
    simp [e,EuclideanSpace.single,PiLp.norm_single]
  have shift : ∀ᵐ x ∂volume, x+a ∉ ball (0:Space 3) R → f (x+a) = 0 :=
    (measurePreserving_add_right (volume : Measure (Space 3)) a).quasiMeasurePreserving.ae supp
  have disjoint : ‖f‖ ≤ ‖translate a f - f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [translate_ae a f,Lp.coeFn_sub (translate a f) f,supp,shift] with x hx sub s t
    rw [sub,Pi.sub_apply,hx]
    by_cases h : x ∈ ball (0:Space 3) R
    · have out : x+a ∉ ball (0:Space 3) R := by
        intro hh
        rw [mem_ball,dist_zero_right] at h hh
        have tr := norm_sub_le (x+a) x
        rw [add_sub_cancel_left,len] at tr
        linarith
      rw [t out,zero_sub,norm_neg]
    · rw [s h,norm_zero]; exact norm_nonneg _
  have eq : (2*R) • difference e (2*R) f = translate a f - f := by
    rw [difference,smul_smul,mul_inv_cancel₀ (by positivity : 2*R ≠ 0),one_smul]
  rw [← eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*R)] at disjoint
  exact disjoint.trans (mul_le_mul_of_nonneg_left (difference_norm_le f g weak i (2*R))
    (by positivity))

private theorem diameter_second (f : Column 3 H) (g : Fin 3 → Column 3 H)
    (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN f (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {R : ℝ} (hR : 0 < R) (supp : ∀ᵐ x ∂volume, x ∉ ball (0:Space 3) R → f x = 0) :
    ‖f‖ ≤ (2*R)^2 * ‖p 0 0‖ := by
  have hh : ‖g 0‖^2 ≤ ‖f‖ * ‖p 0 0‖ := by
    rw [← real_inner_self_eq_norm_sq,weakColumn_green f (g 0) g (p 0) weak (grad 0) 0]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  by_cases z : ‖f‖ = 0
  · rw [z]; positivity
  apply le_of_mul_le_mul_right (a := ‖f‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  calc
    ‖f‖ * ‖f‖ = ‖f‖^2 := (sq _).symm
    _ ≤ ((2*R)*‖g 0‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (mode_diameter f g weak hR supp 0) 2
    _ = (2*R)^2 * ‖g 0‖^2 := mul_pow _ _ _
    _ ≤ (2*R)^2 * (‖f‖ * ‖p 0 0‖) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

/-- Every order-two entry costs diameter squared times the fourth-order
bound. In particular, bounding the shifted trace needs no lower budget. -/
theorem oneHole_compact_four (f : Column 3 H) (g : Fin 3 → Column 3 H)
    (p : Fin 3 → Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN f (fun i => g i))
    (grad : ∀ i, HasHilbertWeakGradientN (g i) (fun j => p i j))
    {R T : ℝ} (hR : 0 < R) (supp : ∀ᵐ x ∂volume, x ∉ ball (0:Space 3) R → f x = 0)
    (cap : ∀ i j, OneHoleHessian (p i j) T) :
    ‖f‖ ≤ (2*R)^4 * T ∧ ∀ i j, ‖p i j‖ ≤ (2*R)^2 * T := by
  have sqCap (i j : Fin 3) : ‖p i j‖^2 ≤ ‖f‖*T := by
    obtain ⟨q,r,dq,dr,c⟩ := cap i j
    rw [← real_inner_self_eq_norm_sq,weakColumn_green (g i) (p i j) (p i) q (grad i) dq j,
      weakColumn_green f (q j) g (r j) weak (dr j) i,neg_neg]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (c j i) (norm_nonneg _))
  have pos : 0 ≤ T := by
    obtain ⟨_,r,_,_,c⟩ := cap 0 0
    exact (norm_nonneg _).trans (c 0 0)
  have db := diameter_second f g p weak grad hR supp
  have pp : ‖p 0 0‖ ≤ (2*R)^2*T := by
    by_cases z : ‖p 0 0‖ = 0
    · rw [z]; positivity
    apply le_of_mul_le_mul_right (a := ‖p 0 0‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
    rw [← sq]
    exact (sqCap 0 0).trans ((mul_le_mul_of_nonneg_right db pos).trans_eq (by ring))
  have fb : ‖f‖ ≤ (2*R)^4*T :=
    db.trans ((mul_le_mul_of_nonneg_left pp (sq_nonneg _)).trans_eq (by ring))
  refine ⟨fb,?_⟩
  intro i j
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (2*R)^2*T)).mp
  exact (sqCap i j).trans ((mul_le_mul_of_nonneg_right fb pos).trans_eq (by ring))

end ThermalCrystals.Ground.LiftRegularity
