import Common.Analysis.ProbeHydrogen

/-! # Shared analysis lemmas: MulticentreHardy

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace CoulombSystems.MulticentreHardy

open RealAnalysis.C2WeakGradient CoulombSystems

lemma contDiff_translate {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (R : R3) :
    ContDiff ℝ ∞ (fun x => ζ (x + R)) :=
  hζ.comp (contDiff_id.add contDiff_const)

lemma hasCompactSupport_translate {ζ : R3 → ℝ} (hcs : HasCompactSupport ζ) (R : R3) :
    HasCompactSupport (fun x => ζ (x + R)) :=
  hcs.comp_homeomorph (Homeomorph.addRight R)

lemma gradient_translate {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (R : R3) (x : R3) :
    gradient (fun y => ζ (y + R)) x = gradient ζ (x + R) := by
  have h := ((hζ.differentiable (by simp)) (x + R)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const R)
  simp only [ContinuousLinearMap.comp_id] at h
  change HasFDerivAt (fun y : R3 => ζ (y + R)) (fderiv ℝ ζ (x + R)) x at h
  simp only [gradient, h.fderiv]

lemma integral_sq_translate (ζ : R3 → ℝ) (R : R3) :
    (∫ x, ζ (x + R) ^ 2) = ∫ x, ζ x ^ 2 := by
  simpa using integral_add_right_eq_self (μ := vol3) (fun x => ζ x ^ 2) R

lemma integral_gradient_translate {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (R : R3) :
    (∫ x, ‖gradient (fun y => ζ (y + R)) x‖ ^ 2) = ∫ x, ‖gradient ζ x‖ ^ 2 := by
  simp_rw [gradient_translate hζ R]
  exact integral_add_right_eq_self (μ := vol3) (fun x => ‖gradient ζ x‖ ^ 2) R

lemma integral_coulomb_translate (ζ : R3 → ℝ) (R : R3) :
    (∫ x, ζ (x + R) ^ 2 / ‖x‖) = ∫ x, ζ x ^ 2 / ‖x - R‖ := by
  have h := integral_add_right_eq_self (μ := vol3)
    (fun x : R3 => ζ x ^ 2 / ‖x - R‖) R
  simpa using h

lemma integrable_sq_div_norm_at {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hcs : HasCompactSupport ζ) (R : R3) :
    Integrable (fun x => ζ x ^ 2 / ‖x - R‖) vol3 := by
  have h := ProbeHydrogen.integrable_sq_div_norm
    (contDiff_translate hζ R).continuous (hasCompactSupport_translate hcs R)
  simpa using h.comp_sub_right R

/-- The Hardy-type Coulomb bound centred at an arbitrary point `R`. -/
theorem hardy_coulomb_at {a : ℝ} (ha : 0 ≤ a) (R : R3) {ζ : R3 → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hcs : HasCompactSupport ζ) :
    2 * a * (∫ x, ζ x ^ 2 / ‖x - R‖) ≤
      (∫ x, ‖gradient ζ x‖ ^ 2) + a ^ 2 * (∫ x, ζ x ^ 2) := by
  have h := ProbeHydrogen.hardy_coulomb ha (contDiff_translate hζ R)
    (hasCompactSupport_translate hcs R)
  rwa [integral_coulomb_translate, integral_gradient_translate hζ,
    integral_sq_translate] at h

/-- The epsilon-scaled Hardy-type Coulomb bound at `R`. -/
theorem hardy_eps {ε Z : ℝ} (hε : 0 < ε) (hZ : 0 ≤ Z) (R : R3) {ζ : R3 → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hcs : HasCompactSupport ζ) :
    Z * (∫ x, ζ x ^ 2 / ‖x - R‖) ≤
      ε * (∫ x, ‖gradient ζ x‖ ^ 2) + (Z ^ 2 / (4 * ε)) * (∫ x, ζ x ^ 2) := by
  have ha : 0 ≤ Z / (2 * ε) := div_nonneg hZ (by positivity)
  have h := hardy_coulomb_at ha R hζ hcs
  calc
    Z * (∫ x, ζ x ^ 2 / ‖x - R‖) =
        ε * (2 * (Z / (2 * ε)) * (∫ x, ζ x ^ 2 / ‖x - R‖)) := by
          field_simp
    _ ≤ ε * ((∫ x, ‖gradient ζ x‖ ^ 2) + (Z / (2 * ε)) ^ 2 * (∫ x, ζ x ^ 2)) :=
      mul_le_mul_of_nonneg_left h hε.le
    _ = ε * (∫ x, ‖gradient ζ x‖ ^ 2) + (Z ^ 2 / (4 * ε)) * (∫ x, ζ x ^ 2) := by
      field_simp
      ring

end CoulombSystems.MulticentreHardy
