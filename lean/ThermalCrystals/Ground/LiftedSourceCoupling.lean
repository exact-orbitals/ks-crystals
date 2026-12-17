import ThermalCrystals.Ground.LiftedSourceCouplingStatements

/-! # Normalized spherical coupling for one homogeneous multiplier -/

noncomputable section

open MeasureTheory Metric MvPolynomial

universe u v

namespace ThermalCrystals.Ground

/-- Retain all harmonic indices in the critical Taylor coefficient. -/
theorem liftedSource_polynomial_coupling_holds : liftedSource_polynomial_coupling_statement.{u,v} := by
  intro H _ _ K _ _ _ p d P hP A u e he r hr
  let a (i : Fin (2 * d + 1)) := A (angCoeff ⟨d, i⟩ u r)
  let c (i : Fin (2 * d + 1)) (ω : sphere (0 : Phys) 1) :=
    Yk e ω * peval P ω * Yk ⟨d, i⟩ ω
  have hm (i : Fin (2 * d + 1)) : Integrable (fun ω => c i ω • a i) sphMeasure := by
    have hc : Continuous (c i) := (((continuous_Yk e).comp continuous_subtype_val).mul
      ((continuous_peval P).comp continuous_subtype_val)).mul
        ((continuous_Yk ⟨d, i⟩).comp continuous_subtype_val)
    exact (hc.smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA (s : ℝ) (x : H) : A (s • x) = s • A x := (A.restrictScalars ℝ).map_smul s x
  have hrad : r⁻¹ ^ e.1 * r ^ p = r ^ (p + d - e.1) * r⁻¹ ^ d := by
    have hpow : r ^ (p + d) = r ^ e.1 * r ^ (p + d - e.1) := by
      rw [← pow_add, Nat.add_sub_of_le he]
    have hcancel (q : ℕ) : r ^ q * r⁻¹ ^ q = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
    apply (mul_right_inj' (pow_ne_zero (p + d) hr.ne')).mp
    calc
      r ^ (p + d) * (r⁻¹ ^ e.1 * r ^ p) = (r ^ e.1 * r⁻¹ ^ e.1) *
          (r ^ (p + d - e.1) * r ^ p) := by
        rw [hpow]
        ring
      _ = r ^ (p + d - e.1) * r ^ p := by rw [hcancel, one_mul]
      _ = (r ^ d * r⁻¹ ^ d) * (r ^ (p + d - e.1) * r ^ p) := by rw [hcancel, one_mul]
      _ = r ^ (p + d) * (r ^ (p + d - e.1) * r⁻¹ ^ d) := by rw [pow_add]; ring
  have hint : angCoeff e (fun x => peval P x • A (partialWave d u x)) r =
      r ^ p • ∑ i, (∫ ω, c i ω ∂sphMeasure) • a i := by
    calc
      _ = ∫ ω : sphere (0 : Phys) 1, r ^ p • ∑ i, c i ω • a i ∂sphMeasure := by
        unfold angCoeff
        apply integral_congr_ae
        filter_upwards with ω
        rw [partialWave_smul_sphere d u hr ω, map_sum, peval_smul hP]
        simp only [Finset.smul_sum, hA, smul_smul]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [a, c]
        congr 1
        ring
      _ = _ := by rw [integral_smul, integral_finsetSum _ (fun i _ => hm i)]; simp [integral_smul_const]
  rw [hint, smul_smul, hrad, ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hA, smul_comm]

end ThermalCrystals.Ground
