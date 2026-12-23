module

public import ThermalCrystals.Ground.TwoHoleMask

/-!
# A smooth periodic count for the two-hole chart

Each coordinate uses the squared sine of the physical position in reduced
supercell coordinates. The logarithmic derivative of its inverse-quadratic
weight is bounded independently of the supercell period.
-/

@[expose] public noncomputable section

open MeasureTheory Set Real
open scoped BigOperators ContDiff

namespace ThermalCrystals.Ground

/-- A positive periodic weight about a fixed point of the supercell. -/
def twoHoleCountKernel (l : ℕ) (c q : Cell) : ℝ :=
  ∏ i : Fin 3, (1 + (l : ℝ)^2 * circleSinSq (q i - c i))⁻¹

theorem twoHoleCountKernel_pos (l : ℕ) (c q : Cell) : 0 < twoHoleCountKernel l c q := by
  apply Finset.prod_pos
  intro i _
  unfold circleSinSq
  positivity

theorem twoHoleCountKernel_le_one (l : ℕ) (c q : Cell) : twoHoleCountKernel l c q ≤ 1 := by
  apply Finset.prod_le_one₀
  · intro i _
    unfold circleSinSq
    positivity
  · intro i _
    apply inv_le_one_of_one_le₀
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem continuous_twoHoleCountKernel (l : ℕ) (c : Cell) : Continuous (twoHoleCountKernel l c) := by
  apply continuous_finsetProd
  intro i _
  apply Continuous.inv₀
  · exact continuous_const.add (continuous_const.mul
      (continuous_circleSinSq.comp ((continuous_apply i).sub continuous_const)))
  · intro x
    change 1 + (l:ℝ)^2 * sin (π * ‖x _ - c _‖)^2 ≠ 0
    positivity

/-- One spectator contributes one weight at each hole. -/
def twoHoleCountMajorant (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell) : ℝ :=
  1 + ∑ i, (twoHoleCountKernel l c (q i) + twoHoleCountKernel l R (q i))

theorem one_le_twoHoleCountMajorant (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell) :
    1 ≤ twoHoleCountMajorant l c R q := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    (add_pos (twoHoleCountKernel_pos l c (q i)) (twoHoleCountKernel_pos l R (q i))).le)
  exact le_add_of_nonneg_right hs

theorem twoHoleCountMajorant_perm (l : ℕ) (c R : Cell) {n : ℕ} (q : Fin n → Cell)
    (σ : Equiv.Perm (Fin n)) : twoHoleCountMajorant l c R (q ∘ σ) = twoHoleCountMajorant l c R q := by
  exact congrArg (1 + ·) (Equiv.sum_comp σ (fun i => twoHoleCountKernel l c (q i) + twoHoleCountKernel l R (q i)))

/-- A periodic inverse-quadratic coordinate weight. -/
private def coordWeight (l : ℕ) (s : ℝ) : ℝ := (1 + ((l:ℝ) * sin (π*s))^2)⁻¹

private theorem coordWeight_smooth (l : ℕ) : ContDiff ℝ ∞ (coordWeight l) := by
  apply ContDiff.inv
  · exact contDiff_const.add ((contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).pow 2)
  · intro s
    change 1 + ((l:ℝ)*sin (π*s))^2 ≠ 0
    positivity

private theorem coordWeight_hasDerivAt (l : ℕ) (s : ℝ) :
    HasDerivAt (coordWeight l)
      (-(2 * ((l:ℝ) * sin (π*s)) * ((l:ℝ) * cos (π*s) * π)) /
        (1 + ((l:ℝ) * sin (π*s))^2)^2) s := by
  have h₁ : HasDerivAt (fun t : ℝ => (l:ℝ) * sin (π*t)) ((l:ℝ) * cos (π*s) * π) s := by
    convert! ((((hasDerivAt_id s).const_mul π).sin).const_mul (l:ℝ)) using 1; simp; ring
  have hn : 1 + ((l:ℝ)*sin (π*s))^2 ≠ 0 := by positivity
  convert! (((h₁.pow 2).const_add 1).inv hn) using 1; simp

private theorem coordWeight_deriv_bound (l : ℕ) (s : ℝ) :
    |deriv (coordWeight l) s| ≤ ((l:ℝ)*π) * coordWeight l s := by
  let u := (l:ℝ) * sin (π*s)
  have hU : 0 < 1+u^2 := by positivity
  have ht : 2*|u| ≤ 1+u^2 := by nlinarith [sq_nonneg (|u|-1), sq_abs u]
  rw [(coordWeight_hasDerivAt l s).deriv]
  change |-(2 * u * ((l:ℝ) * cos (π*s) * π)) / (1+u^2)^2| ≤ _ * (1+u^2)⁻¹
  rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hU), div_le_iff₀ (sq_pos_of_pos hU)]
  simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg (Nat.cast_nonneg l : 0 ≤ (l:ℝ)), abs_of_pos pi_pos]
  calc
    _ ≤ 2 * |u| * ((l:ℝ) * 1 * π) := by gcongr; exact abs_cos_le_one _
    _ ≤ (1+u^2) * ((l:ℝ)*π) := by simpa only [mul_one] using mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (l:ℝ)*π)
    _ = _ := by field_simp

/-- A reduced representative of the center. -/
private def centerRep (c : Cell) (i : Fin 3) : ℝ := AddCircle.equivIoc 1 (-(1/2:ℝ)) (c i)

/-- The periodic weight for a lifted spectator coordinate. -/
private def weightCoord (S : Lattice) (i : Fin 3) : Phys →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (toCoordCLM S)

private theorem norm_weightCoord (S : Lattice) (i : Fin 3) : ‖weightCoord S i‖ ≤ ‖toCoordCLM S‖ := by
  have h : ‖(ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_le_pi_norm x i
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by simpa using mul_le_mul_of_nonneg_right h (norm_nonneg (toCoordCLM S)))

private theorem kernel_lift (S : Lattice) (l : ℕ) (c : Cell) (x : Phys) :
    S.lift (twoHoleCountKernel l c) x =
      ∏ i : Fin 3, coordWeight l (weightCoord S i x - centerRep c i) := by
  unfold Lattice.lift twoHoleCountKernel
  apply Finset.prod_congr rfl
  intro i _
  have hc : ((centerRep c i : ℝ) : UnitAddCircle) = c i := AddCircle.coe_equivIoc
  change (1+(l:ℝ)^2 * circleSinSq (((toCoordCLM S x i : ℝ) : UnitAddCircle) - c i))⁻¹ = _
  rw [← hc, ← AddCircle.coe_sub, circleSinSq_coe]
  change _ = (1+((l:ℝ)*sin (π*(toCoordCLM S x i-centerRep c i)))^2)⁻¹
  ring

theorem twoHoleCountKernel_smooth (S : Lattice) (l : ℕ) (c : Cell) :
    ContDiff ℝ ∞ (S.lift (twoHoleCountKernel l c)) := by
  simp_rw [funext (kernel_lift S l c)]
  apply contDiff_prod
  intro i _
  exact (coordWeight_smooth l).comp ((weightCoord S i).contDiff.sub contDiff_const)

/-- The physical logarithmic derivative is uniform in the supercell size. -/
theorem twoHoleCountKernel_gradient (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c : Cell) (x : Phys) :
    ‖fderiv ℝ ((Λ.supercell l hl).lift (twoHoleCountKernel l c)) x‖ ≤
      (3*π*‖toCoordCLM Λ‖) * (Λ.supercell l hl).lift (twoHoleCountKernel l c) x := by
  classical
  let S := Λ.supercell l hl
  let L := weightCoord S
  let v (i : Fin 3) (x : Phys) := L i x - centerRep c i
  let w (i : Fin 3) (x : Phys) := coordWeight l (v i x)
  let D (i : Fin 3) := deriv (coordWeight l) (v i x) • L i
  have hW (i : Fin 3) : HasFDerivAt (w i) (D i) x := by
    have ht : HasFDerivAt (v i) (L i) x := (L i).hasFDerivAt.sub_const _
    exact (((coordWeight_smooth l).differentiable (by simp) (v i x)).hasDerivAt).comp_hasFDerivAt x ht
  have hwpos (i : Fin 3) : 0 < w i x := by dsimp [w, coordWeight]; positivity
  have hsize (i : Fin 3) : ‖D i‖ ≤ (π*‖toCoordCLM Λ‖) * w i x := by
    rw [show ‖D i‖ = |deriv (coordWeight l) (v i x)| * ‖L i‖ by simp [D, norm_smul, Real.norm_eq_abs]]
    have hbound := mul_le_mul (coordWeight_deriv_bound l (v i x)) (norm_weightCoord S i)
      (norm_nonneg _) (by exact mul_nonneg (by positivity) (hwpos i).le)
    refine hbound.trans (le_of_eq ?_)
    rw [show ‖toCoordCLM S‖ = ‖toCoordCLM Λ‖ / l from toCoordCLM_supercell_norm _ _ _]
    change ((l:ℝ)*π * w i x) * (‖toCoordCLM Λ‖ / (l:ℝ)) = _
    have hlr : (l:ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    field_simp
  have hsum := HasFDerivAt.finsetProd (u := Finset.univ) (x := x) fun i _ => hW i
  have heq : S.lift (twoHoleCountKernel l c) = (fun y => ∏ j, w j y) := funext (kernel_lift S l c)
  change ‖fderiv ℝ (S.lift (twoHoleCountKernel l c)) x‖ ≤ _ * S.lift (twoHoleCountKernel l c) x
  rw [heq, hsum.fderiv]
  calc
    _ ≤ ∑ i : Fin 3, ‖(∏ j ∈ Finset.univ.erase i, w j x) • D i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (π*‖toCoordCLM Λ‖) * ∏ j, w j x := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => (hwpos j).le)]
      calc
        _ ≤ (∏ j ∈ Finset.univ.erase i, w j x) * ((π*‖toCoordCLM Λ‖) * w i x) :=
          mul_le_mul_of_nonneg_left (hsize i) (Finset.prod_nonneg fun j _ => (hwpos j).le)
        _ = _ := by rw [← Finset.mul_prod_erase Finset.univ (fun j => w j x) (Finset.mem_univ i)]; ring
    _ = _ := by simp; ring

/-- Smoothness as a single function of the spectator configuration. -/
theorem twoHoleCountMajorant_smooth (S : Lattice) (l : ℕ) (c R : Cell) (n : ℕ) :
    ContDiff ℝ ∞ (fun q : Fin n → Phys => twoHoleCountMajorant l c R (fun i => S.lift id (q i))) := by
  apply ContDiff.add contDiff_const
  apply ContDiff.sum
  intro i _
  exact ((twoHoleCountKernel_smooth S l c).comp (contDiff_apply ℝ _ i)).add
    ((twoHoleCountKernel_smooth S l R).comp (contDiff_apply ℝ _ i))

/-- The sum of the squared spectator derivatives is bounded by the majorant
itself with a constant depending only on the primitive lattice. -/
theorem twoHoleCountMajorant_gradient (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c R : Cell)
    {n : ℕ} (q : Fin n → Phys) :
    (∑ i, ‖fderiv ℝ (fun y => twoHoleCountMajorant l c R
      (fun j => (Λ.supercell l hl).lift id (Function.update q i y j))) (q i)‖^2) ≤
      (2*(3*π*‖toCoordCLM Λ‖)^2) *
        twoHoleCountMajorant l c R (fun j => (Λ.supercell l hl).lift id (q j)) := by
  classical
  let S := Λ.supercell l hl
  let F := S.lift (twoHoleCountKernel l c)
  let G := S.lift (twoHoleCountKernel l R)
  let K := 3*π*‖toCoordCLM Λ‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf : Differentiable ℝ F := (twoHoleCountKernel_smooth S l c).differentiable (by simp)
  have hg : Differentiable ℝ G := (twoHoleCountKernel_smooth S l R).differentiable (by simp)
  have hsplit (i : Fin n) : (fun y => twoHoleCountMajorant l c R (fun j => S.lift id (Function.update q i y j))) =
      fun y => (1 + ∑ j ∈ Finset.univ.erase i, (F (q j)+G (q j))) + (F y+G y) := by
    funext y
    unfold twoHoleCountMajorant
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    have hr : (∑ j ∈ Finset.univ.erase i,
      (twoHoleCountKernel l c (S.lift id (Function.update q i y j)) +
        twoHoleCountKernel l R (S.lift id (Function.update q i y j)))) =
        ∑ j ∈ Finset.univ.erase i, (F (q j)+G (q j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rfl
    rw [hr]
    change 1 + ((F y+G y)+_) = _
    ring
  have hi (i : Fin n) :
      ‖fderiv ℝ (fun y => twoHoleCountMajorant l c R (fun j => S.lift id (Function.update q i y j))) (q i)‖^2 ≤
        2*K^2 * (F (q i)+G (q i)) := by
    rw [hsplit]
    have hd : HasFDerivAt (fun y => (1 + ∑ j ∈ Finset.univ.erase i, (F (q j)+G (q j))) + (F y+G y))
        (fderiv ℝ F (q i) + fderiv ℝ G (q i)) (q i) :=
      ((hf _).hasFDerivAt.add (hg _).hasFDerivAt).const_add _
    rw [hd.fderiv]
    have hraw := (norm_add_le _ _).trans (add_le_add (twoHoleCountKernel_gradient Λ l hl c (q i))
      (twoHoleCountKernel_gradient Λ l hl R (q i)))
    have hpos : 0 ≤ F (q i) + G (q i) :=
      (add_pos (twoHoleCountKernel_pos _ _ _) (twoHoleCountKernel_pos _ _ _)).le
    have hmax : F (q i)+G (q i) ≤ 2 := by
      exact (add_le_add (twoHoleCountKernel_le_one _ _ _) (twoHoleCountKernel_le_one _ _ _)).trans_eq (by norm_num)
    have hb : ‖fderiv ℝ F (q i) + fderiv ℝ G (q i)‖ ≤ K * (F (q i)+G (q i)) := by
      simpa only [mul_add] using hraw
    calc
      _ ≤ (K*(F (q i)+G (q i)))^2 := pow_le_pow_left₀ (norm_nonneg _) hb _
      _ ≤ 2*K^2*(F (q i)+G (q i)) := by
        nlinarith [mul_nonneg (sq_nonneg K) (mul_nonneg hpos (sub_nonneg.2 hmax))]
  calc
    _ ≤ ∑ i, 2*K^2*(F (q i)+G (q i)) := Finset.sum_le_sum fun i _ => hi i
    _ = 2*K^2 * ∑ i, (F (q i)+G (q i)) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end ThermalCrystals.Ground
