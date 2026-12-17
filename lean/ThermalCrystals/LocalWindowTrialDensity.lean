import ThermalCrystals.LocalGatedWindowBank

/-! # Pointwise density of the occupied physical supercell windows -/
noncomputable section
open MeasureTheory Matrix Finset
namespace ThermalCrystals.BlobBudget

theorem window_rotation_squares {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q*Qᵀ=1)
    (v : Fin n → ℝ) : (∑ j, (∑ i, Q i j * v i)^2) = ∑ i, (v i)^2 := by
  have eqn : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,hQ,one_mulVec]
  simpa only [Matrix.mulVec,Matrix.transpose_apply,dotProduct,← sq] using eqn

/-- Every zero-occupation rotated column vanishes everywhere in physical
volume. This pointwise identity also identifies its physical derivatives. -/
theorem zero_window_column {X : Type} [MeasurableSpace X] {n : ℕ} (S : Lattice)
    (w : Fin n → X → Cell → ℝ) (t : X) (cont : ∀ i, Continuous (w i t))
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (diag : Qᵀ*windowGram S w t*Q=diagonal s) (j : Fin n) (zero : s j=0) :
    (fun θ => ∑ i, Q i j*w i t θ) = 0 := by
  let z := fun θ => ∑ i, Q i j*w i t θ
  have cz : Continuous z := continuous_finsetSum univ fun i _ => (cont i).const_mul _
  have c2 : Continuous (fun θ => (z θ)^2) := cz.pow 2
  have eqn := rotated_window_inner S w t (fun i => (cont i).memLp_of_hasCompactSupport (.of_compactSpace _)) Q j j
  rw [diag,diagonal_apply_eq,zero] at eqn
  have az := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun θ => sq_nonneg (z θ))
    (c2.integrable_of_hasCompactSupport (.of_compactSpace _))).mp (by simpa [z,sq] using eqn)
  have hz : z =ᵐ[cellMeasure S] 0 := az.mono fun θ he => by simpa using he
  have hz₁ : z =ᵐ[μcell] 0 := (ae_cellMeasure_iff S).mp hz
  letI : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  exact Measure.eq_of_ae_eq hz₁ cz continuous_const

/-- The spectral occupations and normalized orbitals reproduce the original
pointwise sum of squares, including rank-deficient configurations. -/
theorem normalized_window_density {X : Type} [MeasurableSpace X] {n : ℕ} (S : Lattice)
    (w : Fin n → X → Cell → ℝ) (t : X) (cont : ∀ i, Continuous (w i t))
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (hQ : Q*Qᵀ=1)
    (diag : Qᵀ*windowGram S w t*Q=diagonal s) (nonneg : ∀ j, 0 ≤ s j) (θ : Cell) :
    (∑ j, s j * (normalizedWindowRow w (fun _ => Q) (fun _ => s) j t θ)^2) =
      ∑ j, (w j t θ)^2 := by
  rw [← window_rotation_squares Q hQ (fun i => w i t θ)]
  apply sum_congr rfl
  intro j _
  by_cases zero : s j=0
  · have vanish := congrFun (zero_window_column S w t cont Q s diag j zero) θ
    simp [zero,vanish]
  · unfold normalizedWindowRow
    rw [mul_pow,inv_pow,Real.sq_sqrt (nonneg j),← mul_assoc,mul_inv_cancel₀ zero,one_mul]

end ThermalCrystals.BlobBudget
