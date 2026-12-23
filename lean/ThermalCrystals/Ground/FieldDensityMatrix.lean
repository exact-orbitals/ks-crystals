module

public import ThermalCrystals.Ground.FibreGroundMatrix
public import ThermalCrystals.MeasurableEigen

/-!
# Density matrices from Fourier matrices

A Fourier matrix that is between zero and two on every finite set of modes and has a summable
diagonal is the Fourier matrix of a density matrix. Its operator is a norm limit of operators of
finite rank, hence compact, and its eigenvectors and eigenvalues give the orbitals and the
occupations.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local notation "H" => Lp ℂ 2 μcell
local notation "Z" => Fin 3 → ℤ

variable {M : Z → Z → ℂ} (hC : ∀ (S : Finset Z) (c : Z → ℂ), OccupationBoundOn M S c)
  (hm : Summable fun a => (M a a).re)

private theorem isCompact_finite (S : Finset Z) (G : H →L[ℂ] H) :
    IsCompactOperator (∑ a ∈ S, rankOne ℂ (fourierVector a) (G (fourierVector a)) : H →L[ℂ] H) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : H → H))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine IsCompactOperator.add ?_ ih
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (fourierVector i))).comp_clm (innerSL ℂ _)

theorem fourierFieldOperator_isCompact : IsCompactOperator (fourierFieldOperator hC hm) := by
  classical
  set G := fourierFieldOperator hC hm
  have hsym := isSymmetric_of_occupation_bound G (fourierFieldOperator_quadratic hC hm)
  set t := fourierFieldTrace M
  have ht : 0 ≤ t := fourierFieldTrace_nonneg hC
  let τ (S : Finset Z) : ℝ := ∑' a : {a // a ∉ S}, (M a a).re
  have hτ : Tendsto (fun S => Real.sqrt (τ S * t)) atTop (𝓝 0) := by
    have h := ((tendsto_tsum_compl_atTop_zero fun a => (M a a).re).mul_const t).sqrt
    simpa only [zero_mul, Real.sqrt_zero] using h
  have hb (S : Finset Z) :
      ‖(∑ a ∈ S, rankOne ℂ (fourierVector a) (G (fourierVector a)) : H →L[ℂ] H) - G‖ ≤
        Real.sqrt (τ S * t) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have h0 (a : Z) : 0 ≤ (M a a).re := fourierField_diag_nonneg hC a
    have hτ0 : 0 ≤ τ S := tsum_nonneg fun a => h0 a
    have hin (a : Z) : ‖inner ℂ (fourierVector a) ((∑ b ∈ S,
        rankOne ℂ (fourierVector b) (G (fourierVector b)) - G : H →L[ℂ] H) x)‖ ^ 2 ≤
        {a | a ∉ S}.indicator (fun a => (M a a).re) a * (t * ‖x‖ ^ 2) := by
      have h1 : inner ℂ (fourierVector a) ((∑ b ∈ S,
          rankOne ℂ (fourierVector b) (G (fourierVector b)) : H →L[ℂ] H) x) =
          if a ∈ S then inner ℂ (fourierVector a) (G x) else 0 := by
        have h2 (b : Z) : inner ℂ (G (fourierVector b)) x = inner ℂ (fourierVector b) (G x) :=
          hsym (fourierVector b) x
        simp [inner_sum, inner_smul_right, fourierVector_inner, h2]
      rw [sub_apply, inner_sub_right, h1]
      by_cases ha : a ∈ S
      · simp [ha]
      · rw [ite_eq_right ha, zero_sub, norm_neg, inner_fourierFieldOperator,
          indicator_of_mem (show a ∈ {a | a ∉ S} from ha)]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_fourierFieldRow_le hC hm a x) 2).trans_eq ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (h0 a), Real.sq_sqrt ht]
    have hs : HasSum ({a | a ∉ S}.indicator fun a => (M a a).re) (τ S) :=
      (hasSum_subtype_iff_indicator (s := {a | a ∉ S})).mp (hm.subtype _).hasSum
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hτ0 ht), mul_assoc]
    exact hasSum_le hin (hasSum_fourier_norm_sq _) (hs.mul_right _)
  refine isCompactOperator_of_tendsto (l := atTop)
    (F := fun S : Finset Z => ∑ a ∈ S, rankOne ℂ (fourierVector a) (G (fourierVector a)))
    (tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hb hτ)) (.of_forall fun S => isCompact_finite S G)

/-- A Fourier matrix between zero and two with a summable diagonal is the matrix of a density
matrix. -/
theorem exists_densityMatrix : ∃ D : DensityMatrix, D.operator = fourierFieldOperator hC hm := by
  set G := fourierFieldOperator hC hm
  have hq := fourierFieldOperator_quadratic hC hm
  have hsym := isSymmetric_of_occupation_bound G hq
  obtain ⟨b, ev, he⟩ := GridMinimizer.cell_eigen_hilbertBasis G (fourierFieldOperator_isCompact hC hm) hsym
  let n (i : ℕ) : ℝ := (ev i).re
  have hin (i : ℕ) : inner ℂ (b i) (G (b i)) = ev i := by
    rw [he, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl, mul_one]
  have hev (i : ℕ) : ev i = n i := Complex.ext rfl (by rw [← hin]; exact (hq (b i)).1)
  have hn (i : ℕ) : 0 ≤ n i ∧ n i ≤ 2 := by
    have h := (hq (b i)).2
    rw [hin, b.orthonormal.norm_eq_one i] at h
    simpa using h
  have hdiag (x : H) : HasSum (fun i => n i * ‖inner ℂ (b i) x‖ ^ 2) (inner ℂ x (G x)).re := by
    have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x (G x))
    refine h.congr_fun fun i => ?_
    have h1 : inner ℂ (b i) (G x) = (n i : ℂ) * inner ℂ (b i) x := by
      rw [← show inner ℂ (G (b i)) x = inner ℂ (b i) (G x) from hsym (b i) x, he, inner_smul_left,
        hev, Complex.conj_ofReal]
    rw [h1, ← inner_conj_symm x (b i), mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum : Summable n := by
    refine summable_of_sum_le (c := ∑' a, (M a a).re) (fun i => (hn i).1) fun I => ?_
    have h : HasSum (fun a => ∑ i ∈ I, n i * ‖inner ℂ (b i) (fourierVector a)‖ ^ 2)
        (∑ i ∈ I, n i) := by
      refine hasSum_sum fun i _ => ?_
      have h := (hasSum_fourier_norm_sq (b i)).mul_left (n i)
      simpa only [b.orthonormal.norm_eq_one, one_pow, mul_one, norm_inner_symm] using h
    refine hasSum_le (fun a => ?_) h hm.hasSum
    have h1 := hdiag (fourierVector a)
    rw [fourierFieldOperator_entry] at h1
    exact sum_le_hasSum I (fun i _ => mul_nonneg (hn i).1 (sq_nonneg _)) h1
  let D : DensityMatrix :=
    { φ := fun i => b i
      n := n
      memL2 := fun i => Lp.memLp _
      orthonormal := fun i j => by
        rw [← orthonormal_iff_ite.mp b.orthonormal i j, ← MeasurableEigen.inner_toLp_eq_inner2 (Lp.memLp _)
          (Lp.memLp _), Lp.toLp_coeFn, Lp.toLp_coeFn]
      occ_nonneg := fun i => (hn i).1
      occ_le_two := fun i => (hn i).2
      trace_summable := hsum }
  refine ⟨D, ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span) ?_⟩
  rintro _ ⟨i, rfl⟩
  have hv : D.vector i = b i := Lp.toLp_coeFn _ _
  rw [← hv, D.operator_vector, hv, he, hev]

end ThermalCrystals.Ground
