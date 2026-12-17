import ThermalCrystals.OperatorLayerNormality

open MeasureTheory Filter Set Topology Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.OperatorLayerCompression
open DensityMatrix
local notation "H" => Lp ℂ 2 μcell
local notation "BOp" => H →L[ℂ] H
local instance compressionOperatorNormedGroup : NormedAddCommGroup BOp := ContinuousLinearMap.toNormedAddCommGroup
local instance compressionOperatorNormedSpace : NormedSpace ℂ BOp := ContinuousLinearMap.toNormedSpace

lemma vectorFunctional_difference_le (u v : H) :
    ‖vectorFunctional u - vectorFunctional v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  change ‖inner ℂ u (B u) - inner ℂ v (B v)‖ ≤ _
  have he : inner ℂ u (B u) - inner ℂ v (B v) =
      inner ℂ (u - v) (B u) + inner ℂ v (B (u - v)) := by
    simp only [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ ‖inner ℂ (u - v) (B u)‖ + ‖inner ℂ v (B (u - v))‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖B u‖ + ‖v‖ * ‖B (u - v)‖ :=
      add_le_add (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
    _ ≤ ‖u - v‖ * (‖B‖ * ‖u‖) + ‖v‖ * (‖B‖ * ‖u - v‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (B.le_opNorm u) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

lemma projection_norm_sq (δ : DensityMatrix) (N : ℕ) (u : H) :
    ‖δ.spectralProjection N u‖ ^ 2 = ∑ i ∈ Finset.range N, ‖inner ℂ (δ.vector i) u‖ ^ 2 := by
  have hi := δ.orthonormal_vector.inner_sum (fun i => inner ℂ (δ.vector i) u)
    (fun i => inner ℂ (δ.vector i) u) (Finset.range N)
  rw [δ.spectralProjection_apply, norm_sq_eq_re_inner (𝕜 := ℂ), hi, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

lemma projection_defect_sq (δ : DensityMatrix) (N : ℕ) (u : H) :
    ‖u - δ.spectralProjection N u‖ ^ 2 = ‖u‖ ^ 2 -
      ∑ i ∈ Finset.range N, ‖inner ℂ (δ.vector i) u‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), projection_norm_sq]
  have hi : RCLike.re (inner ℂ u (δ.spectralProjection N u)) =
      ∑ i ∈ Finset.range N, ‖inner ℂ (δ.vector i) u‖ ^ 2 := by
    rw [δ.spectralProjection_apply, inner_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_right, ← inner_conj_symm (δ.vector i) u, Complex.conj_mul', norm_conj]
    norm_cast
  rw [hi]
  ring

lemma projection_defect_norm_le (δ : DensityMatrix) (N : ℕ) (u : H) :
    ‖u - δ.spectralProjection N u‖ ≤ ‖u‖ := by
  have h := projection_defect_sq δ N u
  have hp : 0 ≤ ∑ i ∈ Finset.range N, ‖inner ℂ (δ.vector i) u‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (u - δ.spectralProjection N u), norm_nonneg u]

/-- Weighted squared mass omitted by a finite orthogonal projection. -/
def defectMass (γ δ : DensityMatrix) (N : ℕ) : ℝ :=
  ∑' i, γ.n i * ‖γ.vector i - δ.spectralProjection N (γ.vector i)‖ ^ 2

lemma defectMass_summable (γ δ : DensityMatrix) (N : ℕ) :
    Summable (fun i => γ.n i * ‖γ.vector i - δ.spectralProjection N (γ.vector i)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)) _ γ.trace_summable
  intro i
  have hi : ‖γ.vector i - δ.spectralProjection N (γ.vector i)‖ ≤ 1 := by
    simpa only [γ.vector_norm] using projection_defect_norm_le δ N (γ.vector i)
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hi) (γ.occ_nonneg i)).trans_eq (mul_one _)

lemma compression_norm_le (γ δ : DensityMatrix) (N : ℕ) :
    ‖γ.compressedFunctional (δ.spectralProjection N)‖ ≤ γ.trace := by
  have hterm (i : ℕ) : ‖(γ.n i : ℂ) • vectorFunctional (δ.spectralProjection N (γ.vector i))‖ ≤ γ.n i := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg i)]
    have hp : ‖δ.spectralProjection N (γ.vector i)‖ ≤ 1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by rw [γ.vector_norm, mul_one]; exact δ.spectralProjection_norm_le N)
    exact (mul_le_mul_of_nonneg_left (norm_vectorFunctional_le _) (γ.occ_nonneg i)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hp) (γ.occ_nonneg i)).trans_eq (mul_one _))
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm γ.trace_summable
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm γ.trace_summable)

/-- Uniform trace-norm compression estimate, with a tunable Young parameter r>0. -/
theorem compression_difference_le (γ δ : DensityMatrix) (N : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖γ.traceFunctional - γ.compressedFunctional (δ.spectralProjection N)‖ ≤
      r * γ.trace + r⁻¹ * defectMass γ δ N := by
  let P := δ.spectralProjection N
  have hs := γ.functional_summable.sub (γ.compressed_summable P)
  have hmaj : Summable (fun i => r * γ.n i + r⁻¹ *
      (γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2)) :=
    (γ.trace_summable.mul_left r).add ((defectMass_summable γ δ N).mul_left r⁻¹)
  have hb (i : ℕ) : ‖(γ.n i : ℂ) • vectorFunctional (γ.vector i) -
      (γ.n i : ℂ) • vectorFunctional (P (γ.vector i))‖ ≤
      r * γ.n i + r⁻¹ * (γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2) := by
    have he : (γ.n i : ℂ) • vectorFunctional (γ.vector i) -
        (γ.n i : ℂ) • vectorFunctional (P (γ.vector i)) =
        (γ.n i : ℂ) • (vectorFunctional (γ.vector i) - vectorFunctional (P (γ.vector i))) := by
      apply ContinuousLinearMap.ext
      intro B
      change (γ.n i : ℂ) * _ - (γ.n i : ℂ) * _ = (γ.n i : ℂ) * (_ - _)
      ring
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (γ.occ_nonneg i)]
    have hp : ‖P (γ.vector i)‖ ≤ 1 :=
      (P.le_opNorm _).trans (by rw [γ.vector_norm, mul_one]; exact δ.spectralProjection_norm_le N)
    have hv := vectorFunctional_difference_le (γ.vector i) (P (γ.vector i))
    rw [γ.vector_norm] at hv
    have hy : 2 * ‖γ.vector i - P (γ.vector i)‖ ≤
        r + r⁻¹ * ‖γ.vector i - P (γ.vector i)‖ ^ 2 := by
      apply (mul_le_mul_iff_left₀ hr).mp
      have he : (r + r⁻¹ * ‖γ.vector i - P (γ.vector i)‖ ^ 2) * r =
          r ^ 2 + ‖γ.vector i - P (γ.vector i)‖ ^ 2 := by
        field_simp
      rw [he]
      nlinarith [sq_nonneg (‖γ.vector i - P (γ.vector i)‖ - r)]
    have hv' : ‖vectorFunctional (γ.vector i) - vectorFunctional (P (γ.vector i))‖ ≤
        r + r⁻¹ * ‖γ.vector i - P (γ.vector i)‖ ^ 2 :=
      hv.trans ((mul_le_mul_of_nonneg_right (show 1 + ‖P (γ.vector i)‖ ≤ 2 by linarith)
        (norm_nonneg _)).trans hy)
    exact (mul_le_mul_of_nonneg_left hv' (γ.occ_nonneg i)).trans_eq (by ring)
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hmaj
  calc
    _ = ‖∑' i, ((γ.n i : ℂ) • vectorFunctional (γ.vector i) -
        (γ.n i : ℂ) • vectorFunctional (P (γ.vector i)))‖ := by
      rw [γ.functional_summable.tsum_sub (γ.compressed_summable P)]
      rfl
    _ ≤ ∑' i, ‖(γ.n i : ℂ) • vectorFunctional (γ.vector i) -
        (γ.n i : ℂ) • vectorFunctional (P (γ.vector i))‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i, (r * γ.n i + r⁻¹ * (γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2)) :=
      hnorm.tsum_le_tsum hb hmaj
    _ = _ := by
      rw [(γ.trace_summable.mul_left r).tsum_add ((defectMass_summable γ δ N).mul_left r⁻¹),
        tsum_mul_left, tsum_mul_left]
      rfl

/-- Mixed vector functionals span every finite compression. -/
def mixedFunctional (u v : H) : StrongDual ℂ BOp :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)

lemma compressedFunctional_expansion (γ δ : DensityMatrix) (N : ℕ) :
    γ.compressedFunctional (δ.spectralProjection N) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        γ.traceFunctional (rankOne ℂ (δ.vector i) (δ.vector j)) •
          mixedFunctional (δ.vector i) (δ.vector j) := by
  apply ContinuousLinearMap.ext
  intro B
  rw [γ.compressedFunctional_projection, δ.spectralProjection_test_expansion]
  simp only [map_sum, map_smul, sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (δ.vector i) (B (δ.vector j)) * _ =
    _ * inner ℂ (δ.vector i) (B (δ.vector j))
  ring

end ThermalCrystals.OperatorLayerCompression
