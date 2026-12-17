import ThermalCrystals.Ground.OneHoleJetLiftProjectedRecovery
import ThermalCrystals.Ground.PhysicalParentPoleTensor

/-! # A physical pole on a column with a linear zero

Difference the quotient before estimating the two summands. Hardy
acts at the original origin on a difference of the numerator and
on a translate of the controlling column. Neither use requires a
derivative of the quotient.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

def oneHoleHardyCost (Z B : ℝ) : ℝ := Real.sqrt (Z^2 * (4*(3*B^2)))

theorem oneHole_primary_hardy (Z : ℝ) (q : Column 3 H) {B : ℝ} (h : OneHoleGradient q B) :
    ‖parentPrimaryPole Z q‖ ≤ oneHoleHardyCost Z B := by
  obtain ⟨g,weak,grad⟩ := h
  have column_sq (p : Column 3 H) : (∫ x, ‖p x‖^2) = ‖p‖^2 := by
    calc
      _ = ∫ x, (inner ℂ (p x) (p x)).re :=
        integral_congr_ae (.of_forall fun x => (inner_self_eq_norm_sq (𝕜 := ℂ) (p x)).symm)
      _ = (inner ℂ p p).re := by
        rw [L2.inner_def]
        exact integral_re (L2.integrable_inner (𝕜 := ℂ) p p)
      _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) p
  have intg (i : Fin 3) : Integrable (fun x => ‖g i x‖^2) volume :=
    (Lp.memLp (g i)).integrable_norm_pow (by norm_num)
  have sq : (∫ x, ∑ i, ‖g i x‖^2) ≤ 3*B^2 := by
    rw [integral_finsetSum _ (fun i _ => intg i)]
    simp only [column_sq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (grad i) 2)
  unfold oneHoleHardyCost
  have hard := hardy_hilbert_integral (0:Phys) (Lp.memLp q) (fun i => Lp.memLp (g i))
    (hasHilbertWeakGradientN_three_iff.mp weak)
  simp only [sub_zero] at hard
  apply Real.le_sqrt_of_sq_le
  rw [← column_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hard.trans (mul_le_mul_of_nonneg_left sq (by norm_num))) (sq_nonneg Z))
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [parentPrimaryPole_ae Z q g weak] with x e
  rw [e,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,sq_abs,norm_inv,
    Real.norm_eq_abs,abs_norm,inv_pow]
  ring

private theorem radial_step (Z h : ℝ) (x y : Phys) (u v w : H) {A : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (dist : ‖y-x‖ = |h|) (zero : ‖v‖ ≤ A*‖y‖*‖w‖) :
    ‖h⁻¹ • (Z • (‖y‖⁻¹ • v) - Z • (‖x‖⁻¹ • u)) -
      Z • (‖x‖⁻¹ • (h⁻¹ • (v-u)))‖ ≤ A * ‖Z • (‖x‖⁻¹ • w)‖ := by
  have px := norm_pos_iff.mpr hx
  have py := norm_pos_iff.mpr hy
  have inv : ‖y‖⁻¹ - ‖x‖⁻¹ = ‖x‖⁻¹ * ((‖x‖-‖y‖) * ‖y‖⁻¹) := by
    field_simp
    <;> ring
  have eq : h⁻¹ • (Z • (‖y‖⁻¹ • v) - Z • (‖x‖⁻¹ • u)) -
      Z • (‖x‖⁻¹ • (h⁻¹ • (v-u))) =
      Z • (‖x‖⁻¹ • ((h⁻¹ * (‖x‖-‖y‖)) • (‖y‖⁻¹ • v))) := by
    calc
      _ = Z • (h⁻¹ • ((‖y‖⁻¹ - ‖x‖⁻¹) • v)) := by module
      _ = _ := by rw [inv]; module
  have lip : ‖h⁻¹ * (‖x‖-‖y‖)‖ ≤ 1 := by
    by_cases hh : h = 0
    · simp [hh]
    rw [Real.norm_eq_abs,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hh),mul_one,
      abs_sub_comm,← dist]
    exact abs_norm_sub_norm_le y x
  have val : ‖‖y‖⁻¹ • v‖ ≤ A*‖w‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr py.le),inv_mul_le_iff₀ py]
    exact zero.trans_eq (by ring)
  have bound : ‖(h⁻¹ * (‖x‖-‖y‖)) • (‖y‖⁻¹ • v)‖ ≤ A*‖w‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) lip).trans val
  rw [eq,norm_smul,norm_smul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
  rw [norm_smul,norm_smul]
  ring

/-- The first derivative of the singular term costs one physical
Hessian and one physical gradient. The estimate is uniform in the
translation step, even for a step crossing the edge of the cutoff. -/
theorem oneHole_primary_pole_gradient (Z : ℝ) (u V : Column 3 H) {A B T : ℝ}
    (hA : 0 ≤ A) (zero : ∀ᵐ x ∂volume, ‖u x‖ ≤ A*‖x‖*‖V x‖)
    (hu : OneHoleHessian u B) (hv : OneHoleGradient V T) :
    OneHoleGradient (parentPrimaryPole Z u) (A*oneHoleHardyCost Z T + oneHoleHardyCost Z B) := by
  obtain ⟨g,p,weak,second,cap⟩ := hu
  obtain ⟨dV,first,bd⟩ := hv
  apply oneHole_gradient_of_steps
  intro i h
  let e := EuclideanSpace.single i (1:ℝ)
  let a := h • e
  let w := difference e h u
  have dw := oneHole_difference_weak u g weak e h
  have tv := weakGradient_translate V dV first a
  have main : ‖parentPrimaryPole Z w‖ ≤ oneHoleHardyCost Z B :=
    oneHole_primary_hardy Z w ⟨fun j => difference e h (g j),dw,
      fun j => (difference_norm_le (g j) (p j) (second j) i h).trans (cap j i)⟩
  have rest : ‖parentPrimaryPole Z (translate a V)‖ ≤ oneHoleHardyCost Z T :=
    oneHole_primary_hardy Z _ ⟨fun j => translate a (dV j),tv,
      fun j => ((translate a).norm_map (dV j)).le.trans (bd j)⟩
  have step (f : Column 3 H) :
      ⇑(difference e h f) =ᵐ[volume] fun x => h⁻¹ • (f (x+a) - f x) := by
    filter_upwards [Lp.coeFn_smul h⁻¹ (translate a f - f),Lp.coeFn_sub (translate a f) f,
      translate_ae a f] with x b c d
    change (difference e h f) x = _ at b
    rw [b,Pi.smul_apply,c,Pi.sub_apply,d]
  have shift := (measurePreserving_add_right (volume : Measure Phys) a).quasiMeasurePreserving
  have read := parentPrimaryPole_ae Z u g weak
  let D := difference e h (parentPrimaryPole Z u)
  have err : ‖D - parentPrimaryPole Z w‖ ≤ A*oneHoleHardyCost Z T := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left rest hA)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub D (parentPrimaryPole Z w),step (parentPrimaryPole Z u),
      step u,read,shift.ae_eq read,parentPrimaryPole_ae Z w (fun j => difference e h (g j)) dw,
      parentPrimaryPole_ae Z (translate a V) (fun j => translate a (dV j)) tv,translate_ae a V,shift.ae zero,
      volume.ae_ne (0:Phys),shift.ae (volume.ae_ne (0:Phys))] with x s t b r m j k l z hx hy
    change D x = _ at t
    change w x = h⁻¹ • (u (x+a) - u x) at b
    change parentPrimaryPole Z u (x+a) = Z • (‖x+a‖⁻¹ • u (x+a)) at m
    change ‖u (x+a)‖ ≤ A*‖x+a‖*‖V (x+a)‖ at z
    change x+a ≠ 0 at hy
    have dist : ‖(x+a)-x‖ = |h| := by simp [a,e,norm_smul,PiLp.norm_single]
    rw [s,Pi.sub_apply,t,j,b,r,m,k,l]
    exact radial_step Z h x (x+a) _ _ _ hx hy dist z
  have sum := (norm_add_le (D - parentPrimaryPole Z w) (parentPrimaryPole Z w)).trans
    (add_le_add err main)
  rwa [sub_add_cancel] at sum

end ThermalCrystals.Ground.LiftRegularity
