import ThermalCrystals.Residual

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace ThermalCrystals

/-- The precise loss of exponent for the square of a Sobolev gradient. -/
theorem memLp_norm_squared {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {G : Cell → V} (hG : MemLp G (2 * p) μcell) :
    MemLp (fun θ => ‖G θ‖ ^ 2) p μcell := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have hn : MemLp (fun θ => ‖G θ‖) (2 * p) μcell := hG.norm
  have hh : MemLp (fun θ => ‖G θ‖ * ‖G θ‖) p μcell := hn.mul hn
  simpa only [pow_two] using hh

/-- The exact extended-norm identity for squaring a gradient. -/
theorem eLpNorm_norm_squared {V : Type*} [NormedAddCommGroup V] {p : ℝ≥0∞}
    {G : Cell → V} (hG : AEStronglyMeasurable G μcell) :
    eLpNorm (fun θ => ‖G θ‖ ^ 2) p μcell = (eLpNorm G (2 * p) μcell) ^ 2 := by
  have h := eLpNorm_norm_rpow G hG (p := p) (q := 2) (by norm_num)
  simpa only [Real.rpow_two, ENNReal.ofReal_ofNat, ENNReal.rpow_two, mul_comm] using h

/-- Absolute thermal moments and uniform quotient bounds give a bounded energy
density, with negative as well as positive orbital energies controlled. -/
theorem energy_density_memLp_top_of_moment (w ε b : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (g : Cell → ℂ) (χ : ℕ → Cell → ℂ)
    (hg : AEStronglyMeasurable g μcell) (hχ : ∀ i, AEStronglyMeasurable (χ i) μcell)
    (B : ℝ) (hgb : ∀ᵐ θ ∂μcell, ‖g θ‖ ≤ B)
    (hχb : ∀ i, ∀ᵐ θ ∂μcell, ‖χ i θ‖ ≤ b i)
    (hmoment : Summable fun i => w i * |ε i| * b i ^ 2) :
    (∀ᵐ θ ∂μcell, Summable fun i => w i * ε i * ‖g θ * χ i θ‖ ^ 2) ∧
    MemLp (fun θ => ∑' i, w i * ε i * ‖g θ * χ i θ‖ ^ 2) ∞ μcell ∧
    (∀ᵐ θ ∂μcell, |∑' i, w i * ε i * ‖g θ * χ i θ‖ ^ 2| ≤
      B ^ 2 * (∑' i, w i * |ε i| * b i ^ 2)) := by
  have hmajor : Summable fun i => B ^ 2 * (w i * |ε i| * b i ^ 2) := hmoment.mul_left _
  have hbound : ∀ᵐ θ ∂μcell, ∀ i, ‖w i * ε i * ‖g θ * χ i θ‖ ^ 2‖ ≤
      B ^ 2 * (w i * |ε i| * b i ^ 2) := by
    filter_upwards [hgb, ae_all_iff.mpr hχb] with θ hgθ hχθ i
    have hg2 := pow_le_pow_left₀ (norm_nonneg (g θ)) hgθ 2
    have hχ2 := pow_le_pow_left₀ (norm_nonneg (χ i θ)) (hχθ i) 2
    have hh := mul_le_mul hg2 hχ2 (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hw i),
      abs_of_nonneg (sq_nonneg ‖g θ * χ i θ‖), norm_mul, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg (hw i) (abs_nonneg (ε i)))]
  have hall : ∀ᵐ θ ∂μcell,
      Summable (fun i => w i * ε i * ‖g θ * χ i θ‖ ^ 2) ∧
      |∑' i, w i * ε i * ‖g θ * χ i θ‖ ^ 2| ≤ B ^ 2 * (∑' i, w i * |ε i| * b i ^ 2) := by
    filter_upwards [hbound] with θ hθ
    have hn : Summable fun i => ‖w i * ε i * ‖g θ * χ i θ‖ ^ 2‖ :=
      Summable.of_nonneg_of_le (fun i => norm_nonneg _) hθ hmajor
    refine ⟨Summable.of_norm hn, ?_⟩
    calc
      _ ≤ ∑' i, ‖w i * ε i * ‖g θ * χ i θ‖ ^ 2‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
      _ ≤ ∑' i, B ^ 2 * (w i * |ε i| * b i ^ 2) := hn.tsum_le_tsum hθ hmajor
      _ = _ := tsum_mul_left
  have hmeas : AEStronglyMeasurable (fun θ =>
      ∑' i, w i * ε i * ‖g θ * χ i θ‖ ^ 2) μcell := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (f := fun N θ =>
      ∑ i ∈ Finset.range N, w i * ε i * ‖g θ * χ i θ‖ ^ 2)
    · intro N
      have hm := Finset.aestronglyMeasurable_sum (Finset.range N) (fun i hi =>
        ((hg.mul (hχ i)).norm.pow 2).const_mul (w i * ε i))
      convert! hm using 1
      funext θ
      simp only [Finset.sum_apply, Pi.pow_apply, Pi.mul_apply]
    · filter_upwards [hall] with θ hθ
      exact hθ.1.hasSum.tendsto_sum_nat
  refine ⟨hall.mono (fun θ hθ => hθ.1), MemLp.of_bound hmeas (B ^ 2 * (∑' i, w i * |ε i| * b i ^ 2)) ?_, hall.mono (fun θ hθ => hθ.2)⟩
  exact hall.mono fun θ hθ => by simpa only [Real.norm_eq_abs] using hθ.2

end ThermalCrystals
