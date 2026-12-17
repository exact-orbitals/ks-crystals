import ThermalCrystals.Ground.OccupationLimit

/-!
# The operator of a cap-two Fourier matrix with finite trace

The weak limit of the occupation
fields is, on almost every fibre, a Fourier matrix `M a b` that is Hermitian positive
semidefinite with cap two on every finite compression and has summable diagonal. Such a
matrix is the matrix of one bounded operator on the cell `L²`:

* `fourierField_entry_sq_le`: `‖M a b‖² ≤ M a a · M b b` (two-mode compressions).
* `fourierFieldOperator M`: the bounded operator with `⟨e_a, Γ x⟩ = Σ_b M a b ⟨e_b, x⟩`.
* `fourierFieldOperator_entry`: its Fourier matrix is `M`.
* `fourierFieldOperator_quadratic`: `⟨x, Γ x⟩` is real, nonnegative and at most `2 ‖x‖²`.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground

local notation "H" => Lp ℂ 2 μcell
local notation "Z" => Fin 3 → ℤ

section Entries

variable {M : Z → Z → ℂ}

private theorem quad_single (a : Z) (c : Z → ℂ) :
    fourierQuadratic M {a} c = conj (c a) * c a * M a a := by
  simp [fourierQuadratic]

private theorem quad_pair {a b : Z} (hab : a ≠ b) (c : Z → ℂ) :
    fourierQuadratic M {a, b} c = conj (c a) * c a * M a a + conj (c a) * c b * M a b +
      (conj (c b) * c a * M b a + conj (c b) * c b * M b b) := by
  classical
  simp only [fourierQuadratic, Finset.sum_pair hab]

variable (hC : ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn M S c)
include hC

theorem fourierField_diag_im (a : Z) : (M a a).im = 0 := by
  have h := (hC {a} fun _ => 1).1
  rw [quad_single] at h
  simpa using h

theorem fourierField_diag_nonneg (a : Z) : 0 ≤ (M a a).re := by
  have h := (hC {a} fun _ => 1).2.1
  rw [quad_single] at h
  simpa using h

/-- Hermitian symmetry of the Fourier matrix. -/
theorem fourierField_hermitian (a b : Z) : M b a = conj (M a b) := by
  by_cases hab : a = b
  · subst b
    apply Complex.ext <;> simp [fourierField_diag_im hC a]
  have h1 := (hC {a, b} fun x => if x = a then 1 else 1).1
  have h2 := (hC {a, b} fun x => if x = a then 1 else Complex.I).1
  rw [quad_pair hab] at h1 h2
  simp only [if_true, if_neg (Ne.symm hab)] at h1 h2
  have da := fourierField_diag_im hC a
  have db := fourierField_diag_im hC b
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re, da, db] at h1 h2
  apply Complex.ext <;> simp <;> linarith

/-- Two-mode compressions: `‖M a b‖² ≤ M a a · M b b`. -/
theorem fourierField_entry_sq_le (a b : Z) :
    ‖M a b‖ ^ 2 ≤ (M a a).re * (M b b).re := by
  have ma := fourierField_diag_nonneg hC a
  have mb := fourierField_diag_nonneg hC b
  by_cases hab : a = b
  · subst b
    have : ‖M a a‖ = (M a a).re := by
      rw [← Complex.re_add_im (M a a), fourierField_diag_im hC a]
      simp [abs_of_nonneg ma]
    rw [this, sq]
  set N := ‖M a b‖ ^ 2 with hN
  have hN0 : 0 ≤ N := sq_nonneg _
  have hq (t : ℝ) : 0 ≤ N * (M a a).re + t ^ 2 * (M b b).re - 2 * t * N := by
    have h := (hC {a, b} fun x => if x = a then -M a b else (t : ℂ)).2.1
    rw [quad_pair hab] at h
    simp only [ite_true, if_neg (Ne.symm hab)] at h
    rw [fourierField_hermitian hC a b] at h
    have hre : (conj (-M a b) * -M a b * M a a + conj (-M a b) * (t : ℂ) * M a b +
        (conj (t : ℂ) * -M a b * conj (M a b) + conj (t : ℂ) * (t : ℂ) * M b b)).re =
        N * (M a a).re + t ^ 2 * (M b b).re - 2 * t * N := by
      have e1 : conj (-M a b) * -M a b = ((‖M a b‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_neg, neg_mul_neg, mul_comm, Complex.mul_conj']
        norm_cast
      have e2 : conj (-M a b) * (t : ℂ) * M a b = -((t * ‖M a b‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_neg, neg_mul, neg_mul, mul_comm (conj (M a b)), mul_assoc, mul_comm (conj _),
          Complex.mul_conj']
        push_cast; ring
      have e3 : conj (t : ℂ) * -M a b * conj (M a b) = -((t * ‖M a b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_ofReal, mul_neg, neg_mul, mul_assoc, Complex.mul_conj']
        push_cast; ring
      have e4 : conj (t : ℂ) * (t : ℂ) * M b b = ((t ^ 2 : ℝ) : ℂ) * M b b := by
        rw [Complex.conj_ofReal]; push_cast; ring
      rw [e1, e2, e3, e4]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofReal_mul]
      rw [hN]; ring
    linarith [hre ▸ h]
  rcases eq_or_lt_of_le mb with hb | hb
  · -- `M b b = 0`: the entry vanishes
    have h := hq ((N * (M a a).re + 1) / (2 * N))
    rcases eq_or_lt_of_le hN0 with h0 | h0
    · rw [← h0]; positivity
    rw [← hb] at h
    field_simp at h
    nlinarith
  · have h := hq (N / (M b b).re)
    have : N * (N - (M a a).re * (M b b).re) ≤ 0 := by
      field_simp at h
      nlinarith
    rcases eq_or_lt_of_le hN0 with h0 | h0
    · rw [← h0]; positivity
    nlinarith

theorem fourierField_entry_le (a b : Z) :
    ‖M a b‖ ≤ Real.sqrt (M a a).re * Real.sqrt (M b b).re := by
  rw [← Real.sqrt_mul (fourierField_diag_nonneg hC a)]
  exact Real.le_sqrt_of_sq_le (fourierField_entry_sq_le hC a b)

end Entries

/-- Squares of finite sets of modes exhaust the finite sets of mode pairs. -/
theorem tendsto_finset_square {α : Type*} [DecidableEq α] :
    Tendsto (fun S : Finset α => S ×ˢ S) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun S T h => Finset.product_subset_product h h)
    fun T => ⟨T.image Prod.fst ∪ T.image Prod.snd, fun p hp => ?_⟩
  rw [Finset.mem_product]
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩

/-- A bounded operator with real, nonnegative quadratic form capped by `2 ‖x‖²` is symmetric. -/
theorem isSymmetric_of_capTwo (A : H →L[ℂ] H)
    (h : ∀ x, (inner ℂ x (A x)).im = 0 ∧ 0 ≤ (inner ℂ x (A x)).re ∧
      (inner ℂ x (A x)).re ≤ 2 * ‖x‖ ^ 2) :
    (A : H →ₗ[ℂ] H).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_inner_map_self_real]
  intro x
  have him : (inner ℂ (A x) x).im = 0 := by
    rw [← inner_conj_symm, Complex.conj_im, (h x).1, neg_zero]
  apply Complex.ext
  · exact Complex.conj_re _
  · rw [Complex.conj_im]
    change -(inner ℂ (A x) x).im = (inner ℂ (A x) x).im
    rw [him, neg_zero]

/-- A bounded operator with real, nonnegative quadratic form capped by `2 ‖x‖²` has norm at
most two. -/
theorem norm_le_two_of_capTwo (A : H →L[ℂ] H)
    (h : ∀ x, (inner ℂ x (A x)).im = 0 ∧ 0 ≤ (inner ℂ x (A x)).re ∧
      (inner ℂ x (A x)).re ≤ 2 * ‖x‖ ^ 2) : ‖A‖ ≤ 2 := by
  rw [A.norm_eq_iSup_rayleighQuotient (isSymmetric_of_capTwo A h)]
  refine ciSup_le fun x => ?_
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  have hre : RCLike.re (inner ℂ (A x) x) = (inner ℂ x (A x)).re := by
    rw [← inner_conj_symm x (A x), Complex.conj_re]; rfl
  rw [hre, abs_div, abs_of_nonneg (h x).2.1, abs_of_nonneg (sq_nonneg _)]
  rcases eq_or_lt_of_le (sq_nonneg ‖x‖) with h0 | h0
  · rw [← h0, div_zero]; norm_num
  · exact (div_le_iff₀ h0).mpr (h x).2.2

section Operator

variable {M : Z → Z → ℂ} (hC : ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn M S c)
  (hm : Summable fun a => (M a a).re)

/-- The trace `Σ_a M a a` of a Fourier matrix (real part of the diagonal). -/
def fourierFieldTrace (M : Z → Z → ℂ) : ℝ := ∑' a, (M a a).re

/-- Row `a` of the Fourier matrix applied to the Fourier coefficients of `x`. -/
def fourierFieldRow (M : Z → Z → ℂ) (a : Z) (x : H) : ℂ :=
  ∑' b, M a b * inner ℂ (fourierVector b) x

include hC

private theorem sqrt_diag_sq (a : Z) : Real.sqrt (M a a).re ^ 2 = (M a a).re :=
  Real.sq_sqrt (fourierField_diag_nonneg hC a)

include hm

omit hm in
theorem fourierFieldTrace_nonneg : 0 ≤ fourierFieldTrace M :=
  tsum_nonneg fun a => fourierField_diag_nonneg hC a

private theorem weight_summable (x : H) :
    Summable fun b => Real.sqrt (M b b).re * ‖inner ℂ (fourierVector b) x‖ := by
  apply Real.summable_mul_of_Lp_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
  · simpa only [Real.rpow_two, sqrt_diag_sq hC] using hm
  · simpa only [Real.rpow_two] using (hasSum_fourier_norm_sq x).summable

private theorem weight_le (x : H) :
    ∑' b, Real.sqrt (M b b).re * ‖inner ℂ (fourierVector b) x‖ ≤
      Real.sqrt (fourierFieldTrace M) * ‖x‖ := by
  have h := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun b => Real.sqrt (M b b).re)
    (g := fun b => ‖inner ℂ (fourierVector b) x‖)
    (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
    (by simpa only [Real.rpow_two, sqrt_diag_sq hC] using hm)
    (by simpa only [Real.rpow_two] using (hasSum_fourier_norm_sq x).summable)
  simp only [Real.rpow_two, sqrt_diag_sq hC, (hasSum_fourier_norm_sq x).tsum_eq] at h
  rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)] at *
  simpa [fourierFieldTrace] using h

omit hm in
private theorem row_term_le (a b : Z) (x : H) :
    ‖M a b * inner ℂ (fourierVector b) x‖ ≤
      Real.sqrt (M a a).re * (Real.sqrt (M b b).re * ‖inner ℂ (fourierVector b) x‖) := by
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (fourierField_entry_le hC a b) (norm_nonneg _)

private theorem row_summable (a : Z) (x : H) :
    Summable fun b => M a b * inner ℂ (fourierVector b) x :=
  Summable.of_norm_bounded ((weight_summable hC hm x).mul_left _) (row_term_le hC a · x)

theorem norm_fourierFieldRow_le (a : Z) (x : H) :
    ‖fourierFieldRow M a x‖ ≤ Real.sqrt (M a a).re * (Real.sqrt (fourierFieldTrace M) * ‖x‖) := by
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (row_term_le hC a · x) ((weight_summable hC hm x).mul_left _))).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (row_term_le hC a · x) ((weight_summable hC hm x).mul_left _)).tsum_le_tsum
    (row_term_le hC a · x) ((weight_summable hC hm x).mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (weight_le hC hm x) (Real.sqrt_nonneg _)

private theorem row_sq_le (a : Z) (x : H) :
    ‖fourierFieldRow M a x‖ ^ (2 : ℝ) ≤ (M a a).re * (fourierFieldTrace M * ‖x‖ ^ 2) := by
  rw [Real.rpow_two]
  have h := norm_fourierFieldRow_le hC hm a x
  have h0 := norm_nonneg (fourierFieldRow M a x)
  calc ‖fourierFieldRow M a x‖ ^ 2 ≤
        (Real.sqrt (M a a).re * (Real.sqrt (fourierFieldTrace M) * ‖x‖)) ^ 2 := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, sqrt_diag_sq hC, Real.sq_sqrt (fourierFieldTrace_nonneg hC)]

private theorem row_add (a : Z) (x y : H) :
    fourierFieldRow M a (x + y) = fourierFieldRow M a x + fourierFieldRow M a y := by
  simp only [fourierFieldRow, inner_add_right, mul_add]
  exact (row_summable hC hm a x).tsum_add (row_summable hC hm a y)

omit hC hm in
private theorem row_smul (a : Z) (c : ℂ) (x : H) :
    fourierFieldRow M a (c • x) = c * fourierFieldRow M a x := by
  simp only [fourierFieldRow, inner_smul_right, ← tsum_mul_left]
  exact tsum_congr fun b => by ring

private theorem row_memℓp (x : H) : Memℓp (fun a => fourierFieldRow M a x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (row_sq_le hC hm · x)
    (hm.mul_right _)

/-- The rows of the Fourier matrix applied to `x`, as an `ℓ²` sequence of modes. -/
def fourierFieldRows (x : H) : lp (fun _ : Z => ℂ) 2 := ⟨_, row_memℓp hC hm x⟩

private theorem rows_norm_le (x : H) :
    ‖fourierFieldRows hC hm x‖ ≤ fourierFieldTrace M * ‖x‖ := by
  apply lp.norm_le_of_tsum_le (by norm_num)
    (mul_nonneg (fourierFieldTrace_nonneg hC) (norm_nonneg _))
  simp only [ENNReal.toReal_ofNat]
  change ∑' a, ‖fourierFieldRow M a x‖ ^ (2 : ℝ) ≤ _
  refine ((Summable.of_nonneg_of_le (fun _ => by positivity) (row_sq_le hC hm · x)
    (hm.mul_right _)).tsum_le_tsum (row_sq_le hC hm · x) (hm.mul_right _)).trans_eq ?_
  rw [tsum_mul_right, Real.rpow_two, mul_pow, ← fourierFieldTrace, sq]
  ring

/-- The bounded operator of a cap-two Fourier matrix with summable diagonal. -/
def fourierFieldOperator : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => fourierBasis.repr.symm (fourierFieldRows hC hm x)
      map_add' := fun x y => by
        rw [← map_add]
        congr 1
        exact Subtype.ext (funext fun a => row_add hC hm a x y)
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        exact Subtype.ext (funext fun a => row_smul a c x) }
    (fourierFieldTrace M) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
      exact rows_norm_le hC hm x

theorem inner_fourierFieldOperator (a : Z) (x : H) :
    inner ℂ (fourierVector a) (fourierFieldOperator hC hm x) = fourierFieldRow M a x := by
  change inner ℂ (fourierBasis a) (fourierBasis.repr.symm (fourierFieldRows hC hm x)) = _
  rw [← fourierBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The Fourier matrix of the operator is `M`. -/
theorem fourierFieldOperator_entry (a b : Z) :
    inner ℂ (fourierVector a) (fourierFieldOperator hC hm (fourierVector b)) = M a b := by
  classical
  rw [inner_fourierFieldOperator, fourierFieldRow]
  simp only [fourierVector_inner, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq b _

/-- The quadratic form of the operator is the limit of the finite compressions. -/
theorem fourierFieldOperator_quadratic_tendsto (x : H) :
    Tendsto (fun S => fourierQuadratic M S fun a => inner ℂ (fourierVector a) x) atTop
      (𝓝 (inner ℂ x (fourierFieldOperator hC hm x))) := by
  classical
  let c : Z → ℂ := fun a => inner ℂ (fourierVector a) x
  let F : Z × Z → ℂ := fun p => conj (c p.1) * (M p.1 p.2 * c p.2)
  have hF : Summable F := by
    refine Summable.of_norm_bounded ((weight_summable hC hm x).mul_of_nonneg
      (weight_summable hC hm x) (fun _ => by positivity) (fun _ => by positivity)) fun p => ?_
    simp only [F, norm_mul, Complex.norm_conj]
    have := fourierField_entry_le hC p.1 p.2
    calc ‖c p.1‖ * (‖M p.1 p.2‖ * ‖c p.2‖) ≤
        ‖c p.1‖ * ((Real.sqrt (M p.1 p.1).re * Real.sqrt (M p.2 p.2).re) * ‖c p.2‖) := by
          gcongr
      _ = _ := by ring
  have hval : ∑' p, F p = inner ℂ x (fourierFieldOperator hC hm x) := by
    rw [hF.tsum_prod, ← fourierBasis.tsum_inner_mul_inner x (fourierFieldOperator hC hm x)]
    refine tsum_congr fun a => ?_
    change ∑' b, conj (c a) * (M a b * c b) = inner ℂ x (fourierVector a) *
      inner ℂ (fourierVector a) (fourierFieldOperator hC hm x)
    rw [tsum_mul_left, inner_fourierFieldOperator, fourierFieldRow, ← inner_conj_symm]
  rw [← hval]
  refine (hF.hasSum.comp tendsto_finset_square).congr' (.of_forall fun S => ?_)
  simp only [Function.comp_apply, Finset.sum_product, fourierQuadratic, F]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The operator is Hermitian positive semidefinite with cap two. -/
theorem fourierFieldOperator_quadratic (x : H) :
    (inner ℂ x (fourierFieldOperator hC hm x)).im = 0 ∧
      0 ≤ (inner ℂ x (fourierFieldOperator hC hm x)).re ∧
      (inner ℂ x (fourierFieldOperator hC hm x)).re ≤ 2 * ‖x‖ ^ 2 := by
  have hT := fourierFieldOperator_quadratic_tendsto hC hm x
  have hS (S : Finset Z) : ∑ a ∈ S, ‖inner ℂ (fourierVector a) x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    sum_le_hasSum S (fun _ _ => sq_nonneg _) (hasSum_fourier_norm_sq x)
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hT)
      (tendsto_const_nhds.congr' (.of_forall fun S => (hC S _).1.symm))
  · exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hT)
      (.of_forall fun S => (hC S _).2.1)
  · exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp hT)
      (.of_forall fun S => (hC S _).2.2.trans (by linarith [hS S]))

theorem fourierFieldOperator_norm_le_two : ‖fourierFieldOperator hC hm‖ ≤ 2 :=
  norm_le_two_of_capTwo _ (fourierFieldOperator_quadratic hC hm)

end Operator

end ThermalCrystals.Ground
