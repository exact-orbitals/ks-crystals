import ThermalCrystals.OperatorLayerKinetic

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.DensityMatrix
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance normalityOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance normalityOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

lemma continuous_vectorFunctional : Continuous vectorFunctional := by
  exact (innerSL ℂ).continuous.clm_comp (ContinuousLinearMap.apply ℂ H).continuous

/-- Finite orthogonal projection onto the first N recorded orbitals. No completeness is
assumed. -/
def spectralProjection (γ : DensityMatrix) (N : ℕ) : BOp :=
  ∑ i ∈ Finset.range N, rankOne ℂ (γ.vector i) (γ.vector i)

lemma spectralProjection_apply (γ : DensityMatrix) (N : ℕ) (f : H) :
    γ.spectralProjection N f = ∑ i ∈ Finset.range N, inner ℂ (γ.vector i) f • γ.vector i := by
  simp only [spectralProjection, sum_apply, rankOne_apply]

lemma spectralProjection_vector (γ : DensityMatrix) (N i : ℕ) :
    γ.spectralProjection N (γ.vector i) = if i < N then γ.vector i else 0 := by
  simp only [γ.spectralProjection_apply, orthonormal_iff_ite.mp γ.orthonormal_vector]
  simp [Finset.sum_ite_eq', Finset.mem_range]

lemma spectralProjection_norm_le (γ : DensityMatrix) (N : ℕ) : ‖γ.spectralProjection N‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [one_mul]
  have hs : ‖γ.spectralProjection N f‖ ^ 2 =
      ∑ i ∈ Finset.range N, ‖inner ℂ (γ.vector i) f‖ ^ 2 := by
    have hi := γ.orthonormal_vector.inner_sum (fun i => inner ℂ (γ.vector i) f)
      (fun i => inner ℂ (γ.vector i) f) (Finset.range N)
    rw [γ.spectralProjection_apply, norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.conj_mul']
    norm_cast
  have hb := γ.orthonormal_vector.sum_inner_products_le (s := Finset.range N) f
  nlinarith [norm_nonneg (γ.spectralProjection N f), norm_nonneg f]

lemma spectralProjection_symmetric (γ : DensityMatrix) (N : ℕ) (u v : H) :
    inner ℂ (γ.spectralProjection N u) v = inner ℂ u (γ.spectralProjection N v) := by
  simp only [γ.spectralProjection_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_conj_symm u (γ.vector i)]
  ring

lemma spectralProjection_operator (γ : DensityMatrix) (N : ℕ) (f : H) :
    γ.spectralProjection N (γ.operator f) =
      (∑ i ∈ Finset.range N, (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f := by
  have hs : Summable (fun i => (γ.n i : ℂ) • (inner ℂ (γ.vector i) f • γ.vector i)) :=
    γ.operator_summable.map (ContinuousLinearMap.apply ℂ H f) (ContinuousLinearMap.apply ℂ H f).continuous
  rw [γ.operator_apply, (γ.spectralProjection N).map_tsum hs]
  simp only [map_smul, γ.spectralProjection_vector]
  have he : (fun i => (γ.n i : ℂ) • (inner ℂ (γ.vector i) f •
      (if i < N then γ.vector i else 0))) =
      fun i => if i < N then (γ.n i : ℂ) • (inner ℂ (γ.vector i) f • γ.vector i) else 0 := by
    funext i
    split_ifs <;> simp
  rw [he, tsum_eq_sum (s := Finset.range N) (fun i hi => by simp [Finset.mem_range] at hi; simp [hi])]
  rw [sum_apply]
  change (∑ i ∈ Finset.range N, if i < N then (γ.n i : ℂ) •
    (inner ℂ (γ.vector i) f • γ.vector i) else 0) =
    ∑ i ∈ Finset.range N, ((γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f
  apply Finset.sum_congr rfl
  intro i hi
  rw [ite_eq_left (Finset.mem_range.mp hi)]
  rfl

lemma spectralProjection_operator_tendsto (γ : DensityMatrix) (f : H) :
    Tendsto (fun N => γ.spectralProjection N (γ.operator f)) atTop (𝓝 (γ.operator f)) := by
  have hc := ((ContinuousLinearMap.apply ℂ H f).continuous.tendsto _).comp
    γ.operator_summable.hasSum.tendsto_sum_nat
  change Tendsto (fun N => (∑ i ∈ Finset.range N,
    (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)) f) atTop (𝓝 (γ.operator f)) at hc
  exact hc.congr (fun N => (γ.spectralProjection_operator N f).symm)

/-- Equality of operators gives projection convergence on every occupied orbital of the
other record, even when the recorded families have different kernels or zero slots. -/
lemma spectralProjection_tendsto_of_operator_eq {γ η : DensityMatrix}
    (he : γ.operator = η.operator) (i : ℕ) (hi : η.n i ≠ 0) :
    Tendsto (fun N => γ.spectralProjection N (η.vector i)) atTop (𝓝 (η.vector i)) := by
  have hc := γ.spectralProjection_operator_tendsto (η.vector i)
  rw [he, η.operator_vector] at hc
  have hn : (η.n i : ℂ) ≠ 0 := by exact_mod_cast hi
  have ht := (continuous_const_smul (η.n i : ℂ)⁻¹).tendsto _ |>.comp hc
  simpa only [Function.comp_def, map_smul, smul_smul, inv_mul_cancel₀ hn, one_smul] using ht

lemma compressed_summable (η : DensityMatrix) (P : BOp) :
    Summable (fun i => (η.n i : ℂ) • vectorFunctional (P (η.vector i))) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (η.trace_summable.mul_left (‖P‖ ^ 2))
  intro i
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (η.occ_nonneg i)]
  have hP : ‖P (η.vector i)‖ ≤ ‖P‖ := by simpa only [η.vector_norm, mul_one] using P.le_opNorm (η.vector i)
  calc
    η.n i * ‖vectorFunctional (P (η.vector i))‖ ≤ η.n i * ‖P (η.vector i)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (norm_vectorFunctional_le _) (η.occ_nonneg i)
    _ ≤ η.n i * ‖P‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hP 2) (η.occ_nonneg i)
    _ = _ := by ring

/-- The normal trace pairing of PηP*; no spectral diagonalization of the compression is
assumed. The nuclear series converges for every bounded P. -/
def compressedFunctional (η : DensityMatrix) (P : BOp) : StrongDual ℂ BOp :=
  ∑' i, (η.n i : ℂ) • vectorFunctional (P (η.vector i))

lemma compressedFunctional_apply (η : DensityMatrix) (P B : BOp) :
    η.compressedFunctional P B = ∑' i, (η.n i : ℂ) *
      inner ℂ (P (η.vector i)) (B (P (η.vector i))) :=
  (ContinuousLinearMap.apply ℂ ℂ B).map_tsum (η.compressed_summable P)

lemma compressedFunctional_projection (η γ : DensityMatrix) (N : ℕ) (B : BOp) :
    η.compressedFunctional (γ.spectralProjection N) B =
      η.traceFunctional (γ.spectralProjection N ∘L B ∘L γ.spectralProjection N) := by
  rw [η.compressedFunctional_apply, η.traceFunctional_apply]
  apply tsum_congr
  intro i
  exact congrArg (fun z : ℂ => (η.n i : ℂ) * z)
    (γ.spectralProjection_symmetric N (η.vector i) (B (γ.spectralProjection N (η.vector i))))

/-- Nuclear normality: these finite-rank compressions converge in the norm of the full
dual, not merely on individual bounded tests. -/
theorem compressedFunctional_tendsto_of_operator_eq {γ η : DensityMatrix}
    (he : γ.operator = η.operator) :
    Tendsto (fun N => η.compressedFunctional (γ.spectralProjection N)) atTop (𝓝 η.traceFunctional) := by
  apply tendsto_tsum_of_dominated_convergence η.trace_summable
  · intro i
    by_cases hi : η.n i = 0
    · have hz (u : H) : (η.n i : ℂ) • vectorFunctional u = 0 := by
        apply ContinuousLinearMap.ext
        intro B
        change (η.n i : ℂ) * inner ℂ u (B u) = 0
        simp only [hi, Complex.ofReal_zero, zero_mul]
      simp only [hz]
      exact tendsto_const_nhds
    · have hc := continuous_vectorFunctional.continuousAt.tendsto.comp
        (spectralProjection_tendsto_of_operator_eq he i hi)
      exact (continuous_const_smul (η.n i : ℂ)).continuousAt.tendsto.comp hc
  · apply Eventually.of_forall
    intro N i
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (η.occ_nonneg i)]
    have hp : ‖γ.spectralProjection N (η.vector i)‖ ≤ 1 := by
      have h := (γ.spectralProjection N).le_opNorm (η.vector i)
      rw [η.vector_norm, mul_one] at h
      exact h.trans (γ.spectralProjection_norm_le N)
    have hv := norm_vectorFunctional_le (γ.spectralProjection N (η.vector i))
    have hs : ‖vectorFunctional (γ.spectralProjection N (η.vector i))‖ ≤ 1 :=
      hv.trans (pow_le_one₀ (norm_nonneg _) hp)
    nlinarith [η.occ_nonneg i]

lemma spectralProjection_test_expansion (γ : DensityMatrix) (N : ℕ) (B : BOp) :
    γ.spectralProjection N ∘L B ∘L γ.spectralProjection N =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        inner ℂ (γ.vector i) (B (γ.vector j)) • rankOne ℂ (γ.vector i) (γ.vector j) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply, γ.spectralProjection_apply,
    map_sum, map_smul, inner_sum, inner_smul_right, Finset.sum_smul, sum_apply,
    smul_apply, rankOne_apply, smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

lemma compressedFunctional_eq_of_operator_eq {γ η : DensityMatrix}
    (he : γ.operator = η.operator) (N : ℕ) :
    γ.compressedFunctional (γ.spectralProjection N) = η.compressedFunctional (γ.spectralProjection N) := by
  apply ContinuousLinearMap.ext
  intro B
  rw [γ.compressedFunctional_projection, η.compressedFunctional_projection, γ.spectralProjection_test_expansion]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [γ.traceFunctional_rankOne, η.traceFunctional_rankOne, he]

/-- The trace pairing is determined by the actual operator. The proof uses nuclear
normality; rank-one agreement alone would be insufficient in the full dual. -/
theorem traceFunctional_eq_of_operator_eq {γ η : DensityMatrix} (he : γ.operator = η.operator) :
    γ.traceFunctional = η.traceFunctional := by
  have hγ := compressedFunctional_tendsto_of_operator_eq (γ := γ) (η := γ) rfl
  have hη := compressedFunctional_tendsto_of_operator_eq he
  have hη' : Tendsto (fun N => γ.compressedFunctional (γ.spectralProjection N)) atTop
      (𝓝 η.traceFunctional) := by
    simpa only [compressedFunctional_eq_of_operator_eq he] using hη
  exact tendsto_nhds_unique hγ hη'

/-- The variational trace pseudodistance identifies exactly the represented operators. -/
theorem traceDistance_zero_iff_operator_eq (γ η : DensityMatrix) :
    γ.traceDistance η = 0 ↔ γ.operator = η.operator := by
  constructor
  · exact operator_eq_of_traceDistance_zero
  · intro he
    change ‖γ.traceFunctional - η.traceFunctional‖ = 0
    rw [traceFunctional_eq_of_operator_eq he, sub_self, norm_zero]

theorem trace_eq_of_operator_eq {γ η : DensityMatrix} (he : γ.operator = η.operator) : γ.trace = η.trace := by
  have hf := congrArg (fun F : StrongDual ℂ BOp => (F (ContinuousLinearMap.id ℂ H)).re)
    (traceFunctional_eq_of_operator_eq he)
  simpa only [traceFunctional_id, Complex.ofReal_re] using hf

theorem kineticENN_eq_of_operator_eq {γ η : DensityMatrix} (he : γ.operator = η.operator)
    (L : Lattice) (κ : Fin 3 → ℝ) : γ.kineticENN L κ = η.kineticENN L κ := by
  have hf := traceFunctional_eq_of_operator_eq he
  rw [γ.kineticENN_eq_modes, η.kineticENN_eq_modes]
  apply tsum_congr
  intro m
  exact congrArg (fun F : StrongDual ℂ BOp => ENNReal.ofReal (L.kin κ m *
    (F (rankOne ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)) m)
      ((UnitAddTorus.mFourierBasis (d := Fin 3)) m))).re)) hf

/-- Permuting spectral records changes neither the represented operator nor its trace.
This is not a claim that all zero slots can be included in a decreasing permutation. -/
def reindex (γ : DensityMatrix) (e : ℕ ≃ ℕ) : DensityMatrix where
  φ i := γ.φ (e i)
  n i := γ.n (e i)
  memL2 i := γ.memL2 (e i)
  orthonormal i j := by simpa only [e.apply_eq_iff_eq] using γ.orthonormal (e i) (e j)
  occ_nonneg i := γ.occ_nonneg (e i)
  occ_le_two i := γ.occ_le_two (e i)
  trace_summable := e.summable_iff.mpr γ.trace_summable

theorem reindex_operator (γ : DensityMatrix) (e : ℕ ≃ ℕ) : (γ.reindex e).operator = γ.operator := by
  change (∑' i, (γ.n (e i) : ℂ) • rankOne ℂ (γ.vector (e i)) (γ.vector (e i))) =
    ∑' i, (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i)
  exact e.tsum_eq (fun i => (γ.n i : ℂ) • rankOne ℂ (γ.vector i) (γ.vector i))

end ThermalCrystals.DensityMatrix
