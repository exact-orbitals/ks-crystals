import ThermalCrystals.Ground.TaggedColumn

/-!
# Gaussian mass and frequency of the tagged column density

A putative zero at a centre `c` is controlled through the Gaussian density mass `M(r) = ∫ k_r(x) n(c + x) dx`,
`k_r(x) = exp(-|x|²/(2r²))`, and the frequency `N(r) = (r/2) ∂_r log(M(r)/r³)`. Here `n` is the
supercell density `‖F‖²` of the actual tagged column (`GroundCell.column`), lifted
periodically to physical space.

Proved here: positivity, boundedness and monotonicity of the kernel in `r`, monotonicity of
`M` (`GroundCell.gaussMass_mono`), and the frequency floor `N(r) ≥ -3/2` for any positive
differentiable nondecreasing mass function (`frequency_ge_neg_three_halves`), the first
inequality of the argument. The Rellich identity and the Hardy step are the next steps
(`ColumnGaussRellich.lean`, `ColumnHardy.lean`).
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- The Gaussian weight `k_r(x) = exp(-|x|²/(2r²))`. -/
def gaussKernel (r : ℝ) (x : Phys) : ℝ := Real.exp (-(‖x‖ ^ 2) / (2 * r ^ 2))

theorem gaussKernel_pos (r : ℝ) (x : Phys) : 0 < gaussKernel r x := Real.exp_pos _

theorem gaussKernel_le_one (r : ℝ) (x : Phys) : gaussKernel r x ≤ 1 := by
  apply Real.exp_le_one_iff.2
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)

/-- The Gaussian weight increases with the radius. -/
theorem gaussKernel_mono {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (x : Phys) :
    gaussKernel r x ≤ gaussKernel s x := by
  apply Real.exp_le_exp.2
  rw [neg_div, neg_div, neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have : r ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hr.le hrs 2
  linarith

/-- The frequency `N(r) = (r/2) ∂_r log(M(r)/r³)` of a mass function. -/
def frequency (m : ℝ → ℝ) (r : ℝ) : ℝ := (r / 2) * deriv (fun s => Real.log (m s / s ^ 3)) r

/-- Explicit frequency of a differentiable positive mass: `N = r M'/(2M) - 3/2`. -/
theorem frequency_eq {m : ℝ → ℝ} {m' r : ℝ} (hm : HasDerivAt m m' r) (hpos : 0 < m r)
    (hr : 0 < r) : frequency m r = r * m' / (2 * m r) - 3 / 2 := by
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  have hg : HasDerivAt (fun s => m s / s ^ 3)
      ((m' * r ^ 3 - m r * ((3 : ℕ) * r ^ (3 - 1))) / (r ^ 3) ^ 2) r :=
    hm.div (hasDerivAt_pow 3 r) hr3
  have hgpos : m r / r ^ 3 ≠ 0 := (div_pos hpos (pow_pos hr 3)).ne'
  have hl : HasDerivAt (fun s => Real.log (m s / s ^ 3))
      ((m' * r ^ 3 - m r * ((3 : ℕ) * r ^ (3 - 1))) / (r ^ 3) ^ 2 / (m r / r ^ 3)) r :=
    hg.log hgpos
  rw [frequency, hl.deriv]
  have hm0 : m r ≠ 0 := hpos.ne'
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- **Frequency floor.** A positive nondecreasing differentiable Gaussian mass has
`N(r) ≥ -3/2` (`N ≥ -3/2` because `M` is increasing). -/
theorem frequency_ge_neg_three_halves {m : ℝ → ℝ} {m' r : ℝ} (hm : HasDerivAt m m' r)
    (hm' : 0 ≤ m') (hpos : 0 < m r) (hr : 0 < r) : -(3 / 2) ≤ frequency m r := by
  rw [frequency_eq hm hpos hr]
  have : 0 ≤ r * m' / (2 * m r) := div_nonneg (mul_nonneg hr.le hm') (by positivity)
  linarith

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The Gaussian mass `M(r)` of the tagged column density about the physical centre `c`,
on the periodic lift of the supercell. -/
def gaussMass (E : GroundCell M l hl) (c : Phys) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Phys, ENNReal.ofReal (gaussKernel r x) *
    (Λ.supercell l hl).lift (fun y => ‖E.column y‖ₑ ^ 2) (c + x)

/-- The Gaussian mass is nondecreasing in the radius. -/
theorem gaussMass_mono (E : GroundCell M l hl) (c : Phys) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) : E.gaussMass c r ≤ E.gaussMass c s :=
  lintegral_mono fun x => mul_le_mul_left (ENNReal.ofReal_le_ofReal (gaussKernel_mono hr hrs x)) _

end GroundCell

end ThermalCrystals.Ground
