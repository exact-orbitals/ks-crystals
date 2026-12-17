import ThermalCrystals.Ground.Occupation
import ThermalCrystals.OperatorLayerMass

/-!
# Fourier compressions of one-fibre occupations

Finite Fourier compressions of a
cap-two occupation, and the omitted mass controlled by the kinetic energy.

* `fourierCompress S`: the orthogonal projection onto the Fourier modes in a finite set `S`.
* `fourierEntry γ a b = ⟨e_a, γ e_b⟩`: the Fourier matrix of the spin-summed occupation.
* `traceFunctional_compress`: the trace pairing of a compressed bounded test is the finite
  Fourier matrix sum.
* `traceFunctional_compress_error`: the compression error of any bounded test is at most
  `‖B‖ (t·Tr γ + (omitted mass)/t)` for every `t > 0`.
* `omitted_mass_le_kinetic`: the omitted mass is at most the kinetic energy over the least
  kinetic symbol outside `S`.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground
open OperatorLayerMajorization OperatorLayerMass

local instance compressOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance compressOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "H" => Lp ℂ 2 μcell

/-- The Fourier Hilbert basis of the cell. -/
def fourierBasis : HilbertBasis (Fin 3 → ℤ) ℂ H := UnitAddTorus.mFourierBasis (d := Fin 3)

/-- The Fourier Hilbert basis of the cell. -/
def fourierVector (a : Fin 3 → ℤ) : H := fourierBasis a

theorem fourierVector_inner (a b : Fin 3 → ℤ) :
    inner ℂ (fourierVector a) (fourierVector b) = if a = b then 1 else 0 := by
  have h := fourierBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  exact h a b

theorem fourierVector_norm (a : Fin 3 → ℤ) : ‖fourierVector a‖ = 1 :=
  fourierBasis.orthonormal.norm_eq_one a

/-- Parseval in the Fourier basis of the cell. -/
theorem hasSum_fourier_norm_sq (z : H) :
    HasSum (fun a => ‖inner ℂ (fourierVector a) z‖ ^ 2) (‖z‖ ^ 2) := by
  have h := fourierBasis.hasSum_inner_mul_inner z z
  have h' := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply] at h'
  convert h' using 1
  · funext a
    change ‖inner ℂ (fourierVector a) z‖ ^ 2 =
      (inner ℂ z (fourierVector a) * inner ℂ (fourierVector a) z).re
    rw [← inner_conj_symm z (fourierVector a), Complex.conj_mul']
    norm_cast
  · rw [inner_self_eq_norm_sq_to_K]
    norm_cast

/-- The orthogonal projection onto the Fourier modes in `S`. -/
def fourierCompress (S : Finset (Fin 3 → ℤ)) : H →L[ℂ] H :=
  ∑ a ∈ S, rankOne ℂ (fourierVector a) (fourierVector a)

theorem fourierCompress_apply (S : Finset (Fin 3 → ℤ)) (z : H) :
    fourierCompress S z = ∑ a ∈ S, inner ℂ (fourierVector a) z • fourierVector a := by
  simp [fourierCompress]

theorem inner_fourierCompress (S : Finset (Fin 3 → ℤ)) (c : Fin 3 → ℤ) (z : H) :
    inner ℂ (fourierVector c) (fourierCompress S z) =
      if c ∈ S then inner ℂ (fourierVector c) z else 0 := by
  classical
  rw [fourierCompress_apply, inner_sum]
  simp only [inner_smul_right, fourierVector_inner, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem fourierCompress_symm (S : Finset (Fin 3 → ℤ)) (x y : H) :
    inner ℂ x (fourierCompress S y) = inner ℂ (fourierCompress S x) y := by
  rw [fourierCompress_apply, fourierCompress_apply, inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_right, inner_smul_left, ← inner_conj_symm x (fourierVector a)]
  ring

/-- Squared norm of the part of `z` outside the retained modes. -/
theorem norm_sub_fourierCompress_sq (S : Finset (Fin 3 → ℤ)) (z : H) :
    ‖z - fourierCompress S z‖ ^ 2 =
      ‖z‖ ^ 2 - ∑ a ∈ S, ‖inner ℂ (fourierVector a) z‖ ^ 2 := by
  classical
  have h1 := hasSum_fourier_norm_sq (z - fourierCompress S z)
  have hc (c : Fin 3 → ℤ) : inner ℂ (fourierVector c) (z - fourierCompress S z) =
      if c ∈ S then 0 else inner ℂ (fourierVector c) z := by
    rw [inner_sub_right, inner_fourierCompress]
    split_ifs <;> simp
  simp only [hc] at h1
  have h2 : HasSum (fun c => if c ∈ S then ‖inner ℂ (fourierVector c) z‖ ^ 2 else 0)
      (∑ a ∈ S, ‖inner ℂ (fourierVector a) z‖ ^ 2) := by
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := S)
      (f := fun c => if c ∈ S then ‖inner ℂ (fourierVector c) z‖ ^ 2 else 0)
      (fun c hc => if_neg hc)
    convert this using 1
    exact Finset.sum_congr rfl fun a ha => (if_pos ha).symm
  have h3 := h1.add h2
  have h4 : (fun c => ‖(if c ∈ S then (0 : ℂ) else inner ℂ (fourierVector c) z)‖ ^ 2 +
      (if c ∈ S then ‖inner ℂ (fourierVector c) z‖ ^ 2 else 0)) =
      fun c => ‖inner ℂ (fourierVector c) z‖ ^ 2 := by
    funext c
    split_ifs <;> simp
  rw [h4] at h3
  have := h3.unique (hasSum_fourier_norm_sq z)
  linarith

theorem norm_fourierCompress_le (S : Finset (Fin 3 → ℤ)) (z : H) :
    ‖fourierCompress S z‖ ≤ ‖z‖ := by
  classical
  have h1 := hasSum_fourier_norm_sq (fourierCompress S z)
  simp only [inner_fourierCompress] at h1
  have h2 := hasSum_fourier_norm_sq z
  have hle : ‖fourierCompress S z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    refine hasSum_le (fun c => ?_) h1 h2
    split_ifs <;> simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hle

/-- The Fourier matrix `⟨e_a, γ e_b⟩` of the spin-summed occupation. -/
def fourierEntry (γ : DensityMatrix) (a b : Fin 3 → ℤ) : ℂ :=
  inner ℂ (fourierVector a) (γ.operator (fourierVector b))

/-- Trace pairing with a compressed bounded test: a finite Fourier matrix sum. -/
theorem traceFunctional_compress (γ : DensityMatrix) (S : Finset (Fin 3 → ℤ)) (B : H →L[ℂ] H) :
    γ.traceFunctional (fourierCompress S ∘L B ∘L fourierCompress S) =
      ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a) (B (fourierVector b)) * fourierEntry γ b a := by
  have hop : fourierCompress S ∘L B ∘L fourierCompress S =
      ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a) (B (fourierVector b)) •
        rankOne ℂ (fourierVector a) (fourierVector b) := by
    ext1 z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, rankOne_apply, fourierCompress_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  rw [hop, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, DensityMatrix.traceFunctional_rankOne, smul_eq_mul]
  rfl

/-- Fourier mass of an occupation outside the retained modes. -/
def omittedMass (γ : DensityMatrix) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  γ.trace - ∑ a ∈ S, γ.modeOccupation a

theorem modeOccupation_eq_inner (γ : DensityMatrix) (a : Fin 3 → ℤ) :
    γ.modeOccupation a = ∑' i, γ.n i * ‖inner ℂ (fourierVector a) (γ.vector i)‖ ^ 2 := by
  rw [γ.modeOccupation_eq]
  exact tsum_congr fun i => by rw [γ.coeff_eq_inner_vector]; rfl

/-- The occupation-weighted squared norms of the omitted parts of the orbitals. -/
theorem hasSum_omitted (γ : DensityMatrix) (S : Finset (Fin 3 → ℤ)) :
    HasSum (fun i => γ.n i * ‖γ.vector i - fourierCompress S (γ.vector i)‖ ^ 2)
      (omittedMass γ S) := by
  simp only [norm_sub_fourierCompress_sq, γ.vector_norm, one_pow, mul_sub, mul_one,
    Finset.mul_sum]
  have hm (a : Fin 3 → ℤ) : HasSum
      (fun i => γ.n i * ‖inner ℂ (fourierVector a) (γ.vector i)‖ ^ 2) (γ.modeOccupation a) := by
    rw [modeOccupation_eq_inner]
    refine (Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))
      (fun i => ?_) γ.trace_summable).hasSum
    have h1 : ‖inner ℂ (fourierVector a) (γ.vector i)‖ ≤ 1 := by
      simpa [fourierVector_norm, γ.vector_norm] using
        norm_inner_le_norm (𝕜 := ℂ) (fourierVector a) (γ.vector i)
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) h1) (γ.occ_nonneg i)).trans_eq
      (mul_one _)
  exact γ.trace_summable.hasSum.sub (hasSum_sum fun a _ => hm a)

/-- The compression error of a bounded test, for every splitting parameter `t > 0`. -/
theorem traceFunctional_compress_error (γ : DensityMatrix) (S : Finset (Fin 3 → ℤ))
    (B : H →L[ℂ] H) {t : ℝ} (ht : 0 < t) :
    ‖γ.traceFunctional B - γ.traceFunctional (fourierCompress S ∘L B ∘L fourierCompress S)‖ ≤
      ‖B‖ * (t * γ.trace + omittedMass γ S / t) := by
  set P := fourierCompress S
  rw [← map_sub, DensityMatrix.traceFunctional_apply]
  have hterm (i : ℕ) : ‖(γ.n i : ℂ) * inner ℂ (γ.vector i) ((B - P ∘L B ∘L P) (γ.vector i))‖ ≤
      ‖B‖ * (t * γ.n i + γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2 / t) := by
    set φ := γ.vector i
    set r := φ - P φ
    have hφ : ‖φ‖ = 1 := γ.vector_norm i
    have hPφ : ‖P φ‖ ≤ 1 := (norm_fourierCompress_le S φ).trans hφ.le
    have hsplit : inner ℂ φ ((B - P ∘L B ∘L P) φ) =
        inner ℂ r (B φ) + inner ℂ (P φ) (B r) := by
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right,
        r, map_sub, inner_sub_left]
      rw [fourierCompress_symm S φ (B (P φ))]
      ring
    have hb : ‖inner ℂ φ ((B - P ∘L B ∘L P) φ)‖ ≤ 2 * ‖B‖ * ‖r‖ := by
      rw [hsplit]
      calc _ ≤ ‖inner ℂ r (B φ)‖ + ‖inner ℂ (P φ) (B r)‖ := norm_add_le _ _
        _ ≤ ‖r‖ * (‖B‖ * ‖φ‖) + ‖P φ‖ * (‖B‖ * ‖r‖) := by
          gcongr
          · exact (norm_inner_le_norm _ _).trans (by gcongr; exact B.le_opNorm φ)
          · exact (norm_inner_le_norm _ _).trans (by gcongr; exact B.le_opNorm r)
        _ ≤ ‖r‖ * (‖B‖ * 1) + 1 * (‖B‖ * ‖r‖) := by
          rw [hφ]; gcongr
        _ = 2 * ‖B‖ * ‖r‖ := by ring
    have hamgm : 2 * ‖r‖ ≤ t + ‖r‖ ^ 2 / t := by
      rw [← sub_nonneg]
      have : t + ‖r‖ ^ 2 / t - 2 * ‖r‖ = (t - ‖r‖) ^ 2 / t := by field_simp; ring
      rw [this]; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (γ.occ_nonneg i)]
    calc γ.n i * ‖inner ℂ φ ((B - P ∘L B ∘L P) φ)‖ ≤ γ.n i * (‖B‖ * (2 * ‖r‖)) := by
          gcongr; · exact γ.occ_nonneg i
          linarith
      _ ≤ γ.n i * (‖B‖ * (t + ‖r‖ ^ 2 / t)) := by
          gcongr; · exact γ.occ_nonneg i
      _ = _ := by ring
  have hsum : Summable fun i => ‖B‖ * (t * γ.n i + γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2 / t) :=
    ((γ.trace_summable.mul_left t).add ((hasSum_omitted γ S).summable.div_const t)).mul_left _
  calc _ ≤ ∑' i, ‖(γ.n i : ℂ) * inner ℂ (γ.vector i) ((B - P ∘L B ∘L P) (γ.vector i))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum)
    _ ≤ ∑' i, ‖B‖ * (t * γ.n i + γ.n i * ‖γ.vector i - P (γ.vector i)‖ ^ 2 / t) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum).tsum_le_tsum hterm hsum
    _ = _ := by
      rw [tsum_mul_left, (γ.trace_summable.hasSum.mul_left t |>.add
        ((hasSum_omitted γ S).div_const t)).tsum_eq]
      rfl

/-- The omitted Fourier mass is controlled by the kinetic energy and the least kinetic
symbol outside the retained modes. -/
theorem omitted_mass_le_kinetic (γ : DensityMatrix) (L : Lattice) (κ : Fin 3 → ℝ)
    (hT : γ.FiniteKinetic L κ) (S : Finset (Fin 3 → ℤ)) {k₀ : ℝ} (hk₀ : 0 < k₀)
    (hS : ∀ a ∉ S, k₀ ≤ L.kin κ a) :
    omittedMass γ S ≤ γ.kineticEnergy L κ hT / k₀ := by
  classical
  have hsum := mode_trace_summable γ
  have hkin := kinetic_modes_summable γ L κ hT
  have hsplit : omittedMass γ S = ∑' a, if a ∈ S then 0 else γ.modeOccupation a := by
    have h1 := hsum.hasSum
    have h2 : HasSum (fun a => if a ∈ S then γ.modeOccupation a else 0)
        (∑ a ∈ S, γ.modeOccupation a) := by
      have := hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := S)
        (f := fun a => if a ∈ S then γ.modeOccupation a else 0) (fun a ha => if_neg ha)
      convert this using 1
      exact Finset.sum_congr rfl fun a ha => (if_pos ha).symm
    have h3 := h1.sub h2
    rw [mode_trace] at h3
    unfold omittedMass
    rw [h3.tsum_eq.symm]
    exact tsum_congr fun a => by split_ifs <;> ring
  rw [hsplit, kineticEnergy_eq_modes γ L κ hT, ← tsum_div_const]
  refine Summable.tsum_le_tsum (fun a => ?_) ?_ (hkin.div_const k₀)
  · split_ifs with ha
    · exact div_nonneg (mul_nonneg (kin_nonneg L κ a) (γ.modeOccupation_nonneg a)) hk₀.le
    · rw [le_div_iff₀ hk₀, mul_comm]
      exact mul_le_mul_of_nonneg_right (hS a ha) (γ.modeOccupation_nonneg a)
  · refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hsum
    · split_ifs
      · exact le_rfl
      · exact γ.modeOccupation_nonneg a
    · split_ifs
      · exact γ.modeOccupation_nonneg a
      · exact le_rfl

theorem omittedMass_nonneg (γ : DensityMatrix) (S : Finset (Fin 3 → ℤ)) :
    0 ≤ omittedMass γ S :=
  (hasSum_omitted γ S).nonneg fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _)

/-- Positive semidefinite and capped Fourier compressions: the Fourier matrix quadratic form. -/
theorem fourierEntry_quadratic (γ : DensityMatrix) (S : Finset (Fin 3 → ℤ))
    (c : (Fin 3 → ℤ) → ℂ) :
    ∑ a ∈ S, ∑ b ∈ S, conj (c a) * c b * fourierEntry γ a b =
      inner ℂ (∑ a ∈ S, c a • fourierVector a) (γ.operator (∑ b ∈ S, c b • fourierVector b)) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, inner_smul_right, fourierEntry]
  ring

theorem norm_sq_fourier_combination (S : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ‖∑ a ∈ S, c a • fourierVector a‖ ^ 2 = ∑ a ∈ S, ‖c a‖ ^ 2 := by
  have hi := fourierBasis.orthonormal.inner_sum c c S
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), show ∑ a ∈ S, c a • fourierVector a =
    ∑ a ∈ S, c a • fourierBasis a from rfl, hi]
  rw [RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.conj_mul']
  norm_cast

theorem fourierEntry_diag (γ : DensityMatrix) (a : Fin 3 → ℤ) :
    (fourierEntry γ a a).re = γ.modeOccupation a := by
  unfold DensityMatrix.modeOccupation
  exact congrArg Complex.re (γ.traceFunctional_rankOne (fourierVector a) (fourierVector a)).symm

/-- Fourier matrix entries of a cap-two occupation are bounded by two. -/
theorem norm_fourierEntry_le (γ : DensityMatrix) (a b : Fin 3 → ℤ) :
    ‖fourierEntry γ a b‖ ≤ 2 := by
  have hx (c : Fin 3 → ℤ) := (modeOccupation_eq_inner γ c).symm ▸
    (Summable.of_nonneg_of_le (fun i => mul_nonneg (γ.occ_nonneg i) (sq_nonneg _))
      (fun i => (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _)
        ((norm_inner_le_norm (𝕜 := ℂ) (fourierVector c) (γ.vector i)).trans_eq
          (by rw [fourierVector_norm, γ.vector_norm, one_mul]))) (γ.occ_nonneg i)).trans_eq
        (mul_one _)) γ.trace_summable).hasSum
  have he : fourierEntry γ a b = ∑' i, (γ.n i : ℂ) *
      (inner ℂ (fourierVector a) (γ.vector i) * inner ℂ (γ.vector i) (fourierVector b)) := by
    have hsum := γ.operator_summable.map (ContinuousLinearMap.apply ℂ H (fourierVector b))
        (ContinuousLinearMap.apply ℂ H (fourierVector b)).continuous
    rw [fourierEntry, DensityMatrix.operator_apply]
    have := (innerSL ℂ (fourierVector a)).map_tsum hsum
    simp only [innerSL_apply_apply, Function.comp_def, ContinuousLinearMap.apply_apply] at this
    erw [this]
    refine tsum_congr fun i => ?_
    simp only [ContinuousLinearMap.smul_apply, rankOne_apply, inner_smul_right]
    ring
  have hb (i : ℕ) : ‖(γ.n i : ℂ) *
      (inner ℂ (fourierVector a) (γ.vector i) * inner ℂ (γ.vector i) (fourierVector b))‖ ≤
      (γ.n i * ‖inner ℂ (fourierVector a) (γ.vector i)‖ ^ 2 +
        γ.n i * ‖inner ℂ (fourierVector b) (γ.vector i)‖ ^ 2) / 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (γ.occ_nonneg i),
      norm_inner_symm (γ.vector i)]
    have := γ.occ_nonneg i
    nlinarith [sq_nonneg (‖inner ℂ (fourierVector a) (γ.vector i)‖ -
      ‖inner ℂ (fourierVector b) (γ.vector i)‖)]
  have hs := ((hx a).add (hx b)).div_const 2
  rw [he]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    hs.summable)).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hs.summable).tsum_le_tsum hb
    hs.summable).trans ?_
  rw [hs.tsum_eq]
  linarith [modeOccupation_le_two γ a, modeOccupation_le_two γ b]

end ThermalCrystals.Ground
