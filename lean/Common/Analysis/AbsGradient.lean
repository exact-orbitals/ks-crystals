import Common.Analysis.Defs

/-! # Shared analysis lemmas: AbsGradient

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

noncomputable section

namespace CoulombSystems.AbsGradient

open RealAnalysis.C2WeakGradient RealAnalysis.H1

/-- Chain rule for the gradient of `H ∘ ζ`. -/
theorem gradient_comp_of_hasDerivAt {H : ℝ → ℝ} {H' : ℝ} {ζ : R3 → ℝ} {x : R3}
    (hH : HasDerivAt H H' (ζ x)) (hζ : DifferentiableAt ℝ ζ x) :
    gradient (fun y => H (ζ y)) x = H' • gradient ζ x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt ζ (fderiv ℝ ζ x) x := hζ.hasFDerivAt
  have h2 := hH.comp_hasFDerivAt x h1
  have h3 : (toDual ℝ R3) (H' • gradient ζ x) = H' • fderiv ℝ ζ x := by
    rw [map_smul]
    simp [gradient]
  rw [h3]
  exact h2


/-- Weak gradient of `H ∘ ζ` for smooth `H` and smooth `ζ` (classical chain rule). -/
theorem hasWeakGradient_comp {H H' : ℝ → ℝ} {ζ : R3 → ℝ} (hH : ContDiff ℝ ∞ H)
    (hH' : ∀ t, HasDerivAt H (H' t) t) (hζ : ContDiff ℝ ∞ ζ) :
    HasWeakGradient (fun x => H (ζ x)) (fun x => H' (ζ x) • gradient ζ x) := by
  have h := classical_hasWeakGradient (hH.comp hζ)
  have he : gradient (H ∘ ζ) = fun x => H' (ζ x) • gradient ζ x := funext fun x =>
    gradient_comp_of_hasDerivAt (hH' (ζ x)) ((hζ.differentiable (by simp)) x)
  rw [he] at h
  exact h

/-- `ε n = 1/(n+1)`. -/
def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem tendsto_eps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat


/-- `ε · arctan(t/ε)`. -/
def flatApprox (n : ℕ) (t : ℝ) : ℝ := eps n * Real.arctan (t / eps n)

/-- `1 / (1 + (t/ε)²)`. -/
def flatApprox' (n : ℕ) (t : ℝ) : ℝ := 1 / (1 + (t / eps n) ^ 2)

theorem flatApprox_contDiff (n : ℕ) : ContDiff ℝ ∞ (flatApprox n) := by
  unfold flatApprox
  exact contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_id.div_const _))

theorem flatApprox_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (flatApprox n) (flatApprox' n t) t := by
  have h := ((Real.hasDerivAt_arctan (t / eps n)).comp t
    ((hasDerivAt_id t).div_const (eps n))).const_mul (eps n)
  have h2 : HasDerivAt (flatApprox n) (eps n * (1 / (1 + (t / eps n) ^ 2) * (1 / eps n))) t := h
  unfold flatApprox'
  convert h2 using 1
  have := (eps_pos n).ne'
  field_simp

theorem flatApprox'_continuous (n : ℕ) : Continuous (flatApprox' n) := by
  unfold flatApprox'
  exact continuous_const.div (continuous_const.add ((continuous_id.div_const _).pow 2))
    fun t => (by positivity : (0 : ℝ) < 1 + (t / eps n) ^ 2).ne'

theorem abs_flatApprox_le (n : ℕ) (t : ℝ) : |flatApprox n t| ≤ 2 * eps n := by
  unfold flatApprox
  rw [abs_mul, abs_of_pos (eps_pos n), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (eps_pos n).le
  rw [abs_le]
  constructor <;> linarith [Real.arctan_lt_pi_div_two (t / eps n),
    Real.neg_pi_div_two_lt_arctan (t / eps n), Real.pi_lt_four]

theorem abs_flatApprox'_le (n : ℕ) (t : ℝ) : |flatApprox' n t| ≤ 1 := by
  unfold flatApprox'
  rw [abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (t / eps n)]) (by positivity)

theorem tendsto_flatApprox (t : ℝ) : Tendsto (fun n => flatApprox n t) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => abs_flatApprox_le n t) ?_
  simpa using tendsto_eps.const_mul 2

theorem tendsto_flatApprox' (t : ℝ) :
    Tendsto (fun n => flatApprox' n t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [flatApprox']
  · rw [ite_eq_right_iff.2 (fun h => absurd h ht)]
    refine squeeze_zero (fun n => by unfold flatApprox'; positivity) (fun n => ?_)
      (g := fun n => eps n ^ 2 / t ^ 2) ?_
    · unfold flatApprox'
      have he := eps_pos n
      have ht2 : 0 < t ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) ht2, div_pow]
      field_simp
      nlinarith [sq_nonneg (eps n)]
    · simpa using (tendsto_eps.pow 2).div_const (t ^ 2)

end CoulombSystems.AbsGradient
