import Mathlib

/-! # Diagonal operators in a Hilbert basis

A bounded complex multiplier on the coordinates of a Hilbert basis defines a
bounded operator. A real multiplier gives a symmetric operator, and a multiplier
tending to zero along the cofinite filter gives a compact operator. These are the
only spectral facts used for the free shifted resolvent of the torus Laplacian.
-/

noncomputable section

open Filter Topology
open scoped ComplexConjugate

namespace ThermalCrystals.GibbsNonvacuity

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coordinatewise multiplication of an `ℓ²` sequence by a bounded multiplier. -/
private theorem memℓp_mul (m : ι → ℂ) {C : ℝ} (hm : ∀ i, ‖m i‖ ≤ C) (x : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun i => m i * x i) 2 := by
  refine Memℓp.mono ((lp.memℓp x).norm.const_mul C) fun i => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)

private theorem l2_norm_sq (x : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- The bounded diagonal operator on `ℓ²`. -/
def l2Mul (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => m i * x i, memℓp_mul m hm x⟩
      map_add' := fun x y => by
        ext i
        change m i * (x + y) i = m i * x i + m i * y i
        simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }
    C (fun x => by
      change ‖(⟨fun i => m i * x i, memℓp_mul m hm x⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤ C * ‖x‖
      set y : lp (fun _ : ι => ℂ) 2 := ⟨fun i => m i * x i, memℓp_mul m hm x⟩
      have hy := l2_norm_sq y
      have hx := l2_norm_sq x
      have hle : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq, ← tsum_mul_left]
        refine hy.summable.tsum_le_tsum (fun i => ?_) (hx.summable.mul_left _)
        change ‖m i * x i‖ ^ 2 ≤ C ^ 2 * ‖x i‖ ^ 2
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
          (sq_nonneg _)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
        (by norm_num)).mp hle)

@[simp] theorem l2Mul_apply (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C)
    (x : lp (fun _ : ι => ℂ) 2) (i : ι) : l2Mul m C hC hm x i = m i * x i := rfl

variable [CompleteSpace E] (b : HilbertBasis ι ℂ E)

/-- The operator acting by `m i` on the `i`-th coordinate of the Hilbert basis `b`. -/
def diagOp (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) : E →L[ℂ] E :=
  (b.repr.symm.toContinuousLinearEquiv : lp (fun _ : ι => ℂ) 2 →L[ℂ] E) ∘L
    l2Mul m C hC hm ∘L (b.repr.toContinuousLinearEquiv : E →L[ℂ] lp (fun _ : ι => ℂ) 2)

theorem diagOp_repr (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f : E) (i : ι) :
    b.repr (diagOp b m C hC hm f) i = m i * b.repr f i := by
  simp [diagOp]

theorem inner_diagOp (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f : E) (i : ι) :
    inner ℂ (b i) (diagOp b m C hC hm f) = m i * inner ℂ (b i) f := by
  rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply, diagOp_repr]

theorem norm_diagOp_le (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f : E) :
    ‖diagOp b m C hC hm f‖ ≤ C * ‖f‖ := by
  have h := (l2Mul m C hC hm).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ hC _) (b.repr f)
  simpa [diagOp, LinearIsometryEquiv.norm_map] using h

/-- Equality of operators is checked on the coordinates of the basis. -/
theorem diagOp_eq_iff (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C) (f g : E) :
    diagOp b m C hC hm f = g ↔ ∀ i, m i * b.repr f i = b.repr g i := by
  constructor
  · rintro rfl i; rw [diagOp_repr]
  · intro h
    apply b.repr.injective
    ext i
    rw [diagOp_repr, h]

theorem diagOp_sub (m m' : ι → ℂ) (C C' D : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C)
    (hC' : 0 ≤ C') (hm' : ∀ i, ‖m' i‖ ≤ C') (hD : 0 ≤ D) (hd : ∀ i, ‖m i - m' i‖ ≤ D) :
    diagOp b m C hC hm - diagOp b m' C' hC' hm' = diagOp b (fun i => m i - m' i) D hD hd := by
  ext f
  symm
  apply (diagOp_eq_iff b _ _ _ _ f _).mpr
  intro i
  simp only [ContinuousLinearMap.sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, diagOp_repr]
  ring

/-- A rank-one operator `f ↦ ⟪v, f⟫ w` is compact. -/
private theorem rankOne_compact (v w : E) :
    IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ w) ∘L (innerSL ℂ v)) := by
  have hid : IsCompactOperator (_root_.id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := ℂ)).mpr inferInstance
  exact (hid.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ w)).comp_clm (innerSL ℂ v)

/-- A multiplier tending to zero along the cofinite filter gives a compact operator. -/
theorem diagOp_compact (m : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hm : ∀ i, ‖m i‖ ≤ C)
    (hzero : Tendsto m cofinite (𝓝 0)) : IsCompactOperator (diagOp b m C hC hm) := by
  classical
  -- finite truncations
  let mF (F : Finset ι) (i : ι) : ℂ := if i ∈ F then m i else 0
  have hmF (F : Finset ι) (i : ι) : ‖mF F i‖ ≤ C := by
    by_cases h : i ∈ F <;> simp [mF, h, hm i, hC]
  let T (F : Finset ι) := diagOp b (mF F) C hC (hmF F)
  have hTc (F : Finset ι) : IsCompactOperator (T F) := by
    have heq : T F = ∑ i ∈ F, m i • ((ContinuousLinearMap.toSpanSingleton ℂ (b i)) ∘L
        (innerSL ℂ (b i))) := by
      ext f
      apply (diagOp_eq_iff b _ _ _ _ f _).mpr
      intro j
      simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_smul',
        Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply, innerSL_apply_apply,
        ContinuousLinearMap.toSpanSingleton_apply, map_sum, map_smul, b.repr_self,
        lp.coeFn_sum, Finset.sum_apply, mF]
      by_cases hj : j ∈ F
      · rw [Finset.sum_eq_single j]
        · simp [hj, mF, HilbertBasis.repr_apply_apply, lp.single_apply]
        · intro i _ hij
          simp [lp.single_apply, Pi.single_apply, Ne.symm hij]
        · intro h; exact absurd hj h
      · rw [Finset.sum_eq_zero]
        · simp [mF, hj]
        · intro i hi
          have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp [lp.single_apply, Pi.single_apply, Ne.symm hij]
    change T F ∈ compactOperator (RingHom.id ℂ) E E
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (rankOne_compact (b i) (b i))
  apply isCompactOperator_of_tendsto (l := (atTop : Filter (Finset ι))) (F := T) _
    (Eventually.of_forall hTc)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfin : Set.Finite {i | ε / 2 ≤ ‖m i‖} := by
    have h := (hzero.norm).eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε))
    simpa [Filter.eventually_cofinite, not_lt] using h
  filter_upwards [Filter.eventually_ge_atTop hfin.toFinset] with F hF
  rw [dist_eq_norm]
  have hd (i : ι) : ‖mF F i - m i‖ ≤ ε / 2 := by
    by_cases hi : i ∈ F
    · simpa [mF, hi] using (half_pos hε).le
    · have hnot : i ∉ {i | ε / 2 ≤ ‖m i‖} := fun h => hi (hF (hfin.mem_toFinset.mpr h))
      simp only [Set.mem_setOf_eq, not_le] at hnot
      simp [mF, hi, hnot.le]
  rw [diagOp_sub b _ _ C C (ε / 2) hC (hmF F) hC hm (half_pos hε).le hd]
  calc ‖diagOp b (fun i => mF F i - m i) (ε / 2) (half_pos hε).le hd‖ ≤ ε / 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le (norm_diagOp_le b _ _ _ hd)
    _ < ε := half_lt_self hε

end ThermalCrystals.GibbsNonvacuity
