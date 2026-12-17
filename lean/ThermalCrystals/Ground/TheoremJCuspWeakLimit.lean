import ThermalCrystals.Ground.TheoremJCuspSourceLeafStatements
import Mathlib

/-!
# Coulomb weak pairings pass to bounded pointwise limits on a ball

Dominated convergence on the ball. The weight `w = -½Δφ - (ζ/|x|) φ` is integrable on `ℝ³`
(`1/|x|` is locally integrable) and vanishes off `tsupport φ ⊆ ball 0 R`.
-/

noncomputable section
open Set Metric Filter MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.CuspWeakLimit

theorem lap_continuous {φ : Phys → ℝ} (h : ContDiff ℝ ∞ φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact continuous_finsetSum _ fun i _ =>
    (continuous_eval_const _).comp (h.continuous_iteratedFDeriv (by simp))

theorem lap_tsupport (φ : Phys → ℝ) : tsupport (Laplacian.laplacian φ) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra out
  have hn : x ∉ Function.support (iteratedFDeriv ℝ 2 φ) :=
    fun mem => out (tsupport_iteratedFDeriv_subset 2 (subset_tsupport _ mem))
  apply hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [Function.notMem_support.mp hn]

/-- The Coulomb test weight. -/
def weight (ζ : ℝ) (φ : Phys → ℝ) (x : Phys) : ℝ :=
  -(1 / 2 : ℝ) * Laplacian.laplacian φ x - (ζ / ‖x‖) * φ x

theorem weight_zero {ζ : ℝ} {φ : Phys → ℝ} {x : Phys} (hx : x ∉ tsupport φ) :
    weight ζ φ x = 0 := by
  have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h1 : Laplacian.laplacian φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (lap_tsupport φ h))
  simp [weight, h0, h1]

theorem weight_integrable {ζ : ℝ} {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Integrable (weight ζ φ) := by
  have hL : Integrable (Laplacian.laplacian φ) :=
    (lap_continuous hφ).integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (lap_tsupport φ))
  have hinv : LocallyIntegrable (fun x : Phys => ‖x‖⁻¹) volume := by
    refine locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) ?_ (by norm_num) ?_ ?_
    · simp
    · refine ae_of_all _ fun x => ?_
      simp [Real.rpow_neg_one]
    · exact (measurable_norm.inv).aestronglyMeasurable
  have hP : Integrable (fun x : Phys => φ x • ‖x‖⁻¹) :=
    hinv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have := (hL.const_mul (-(1 / 2 : ℝ))).sub (hP.const_mul ζ)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [weight, smul_eq_mul, Pi.sub_apply]
  ring

theorem dom_conv {R M : ℝ} (t : ℕ → Phys → ℂ) (u : Phys → ℂ)
    (hmeas : ∀ n, AEStronglyMeasurable (t n) (volume.restrict (ball (0 : Phys) R)))
    (hbd : ∀ n, ∀ x ∈ ball (0 : Phys) R, ‖t n x‖ ≤ M)
    (hlim : ∀ x ∈ ball (0 : Phys) R, Tendsto (fun n => t n x) atTop (𝓝 (u x)))
    {s : Phys → ℝ} (hs : Integrable s) (hz : ∀ x, x ∉ ball (0 : Phys) R → s x = 0) :
    Tendsto (fun n => ∫ x, s x • t n x) atTop (𝓝 (∫ x, s x • u x)) := by
  have hrestrict : ∀ F : Phys → ℂ, (∀ x, x ∉ ball (0 : Phys) R → s x • F x = 0) →
      ∫ x, s x • F x = ∫ x in ball (0 : Phys) R, s x • F x := fun F hF =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm
  have h0 : ∀ F : Phys → ℂ, ∀ x, x ∉ ball (0 : Phys) R → s x • F x = 0 := fun F x hx => by
    simp [hz x hx]
  simp_rw [hrestrict _ (h0 _)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖s x‖ * M) ?_ ?_ ?_ ?_
  · exact fun n => hs.aestronglyMeasurable.restrict.smul (hmeas n)
  · exact (hs.norm.mul_const M).integrableOn
  · intro n
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hbd n x hx) (norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun x hx => ?_)
    exact (hlim x hx).const_smul (s x)

end ThermalCrystals.Ground.CuspWeakLimit

namespace ThermalCrystals.Ground

/-- Coulomb weak pairings pass to bounded pointwise limits on a ball. -/
theorem theoremJ_cusp_weakLimit_holds : theoremJ_cusp_weakLimit_statement := by
  intro R M ζ t u hmeas hbd hlim φ hφ hc hs
  have hz : ∀ x, x ∉ ball (0 : Phys) R → x ∉ tsupport φ := fun x hx h => hx (hs h)
  refine ⟨?_, ?_⟩
  · exact CuspWeakLimit.dom_conv t u hmeas hbd hlim (s := CuspWeakLimit.weight ζ φ)
      (CuspWeakLimit.weight_integrable hφ hc) (fun x hx => CuspWeakLimit.weight_zero (hz x hx))
  · refine CuspWeakLimit.dom_conv t u hmeas hbd hlim (s := φ)
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (fun x hx => image_eq_zero_of_notMem_tsupport (hz x hx))

end ThermalCrystals.Ground
