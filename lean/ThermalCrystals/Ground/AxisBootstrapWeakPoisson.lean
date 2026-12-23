module

public import ThermalCrystals.Ground.AxisBootstrapDifference
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Recovering the dyadic smoothing difference directly from the distributional equation -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The weak equation −Δu/2=f, with arbitrary smooth compactly supported tests. -/
def WeakPoissonOn {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (Chart d)) (u f : Chart d → E) : Prop :=
  ∀ φ : Chart d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆Ω →
    (∫ z in Ω, laplacian φ z • u z) = (-2:ℝ) • ∫ z in Ω, φ z • f z

/-- Translated test at inverse length a. -/
def scaledTest {d : ℕ} (φ : Chart d → ℝ) (a : ℝ) (w z : Chart d) :=
  a^(dimension d) * φ (a • (w-z))

/-- Smoothing uses the spatial measure restricted to the chart. -/
def average {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (Chart d)) (φ : Chart d → ℝ) (a : ℝ) (u : Chart d → E) (w : Chart d) :=
  ∫ z in Ω, scaledTest φ a w z • u z

theorem scaledTest_smooth {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : ℝ) (w : Chart d) : ContDiff ℝ ∞ (scaledTest φ a w) :=
  contDiff_const.mul (hφ.comp ((contDiff_const.sub contDiff_id).const_smul a))

theorem scaledTest_tsupport {d : ℕ} {φ : Chart d → ℝ}
    (hzero : ∀ z, 1≤‖z‖ → φ z=0) {a : ℝ} (ha : 0<a) (w : Chart d) :
    tsupport (scaledTest φ a w) ⊆ closedBall w a⁻¹ := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  have hr : a⁻¹<‖w-z‖ := by simpa only [mem_closedBall,not_le,dist_comm z w,dist_eq_norm] using hn
  have hs : 1≤‖a•(w-z)‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    calc 1 = a*a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
         _ ≤ a*‖w-z‖ := mul_le_mul_of_nonneg_left hr.le ha.le
  exact hz (by simp [scaledTest,hzero _ hs])

theorem scaledTest_compact {d : ℕ} {φ : Chart d → ℝ}
    (hzero : ∀ z, 1≤‖z‖ → φ z=0) {a : ℝ} (ha : 0<a) (w : Chart d) :
    HasCompactSupport (scaledTest φ a w) :=
  (isCompact_closedBall w a⁻¹).of_isClosed_subset (isClosed_tsupport _) (scaledTest_tsupport hzero ha w)

theorem scaledTest_laplacian {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : ℝ) (w z : Chart d) : laplacian (scaledTest φ a w) z =
      a^2 * scaledTest (laplacian φ) a w z := by
  have h := affine_laplacian hφ (a^(dimension d)) (-a) (a•w) z
  simp only [neg_smul,← sub_eq_add_neg,← smul_sub,neg_sq] at h
  calc _ = _ := h
       _ = _ := by unfold scaledTest; ring

/-- The scaled dyadic test gives the difference of two consecutive normalized kernels. -/
theorem scaledTest_difference_laplacian {d : ℕ} (a : ℝ) (w z : Chart d) :
    laplacian (scaledTest (differenceTest d) a w) z =
      a^2 * (scaledTest (kernel d) a w z - scaledTest (kernel d) (2*a) w z) := by
  rw [scaledTest_laplacian (differenceTest_smooth d)]
  simp only [scaledTest,differenceTest_laplacian,mul_pow,smul_smul]
  ring

/-- One application of the weak equation gives the exact dyadic difference. No
derivative of the density or source enters. The uniform centre estimate follows by
testing the resulting smoothed source at smaller and smaller scales. -/
theorem WeakPoissonOn.average_difference {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Ω : Set (Chart d)} {u f : Chart d → E}
    (hpde : WeakPoissonOn Ω u f) (hu : IntegrableOn u Ω) {a : ℝ} (ha : 0<a)
    {w : Chart d} (hball : closedBall w a⁻¹ ⊆ Ω) :
    a^2 • (average Ω (kernel d) a u w - average Ω (kernel d) (2*a) u w) =
      (-2:ℝ) • average Ω (differenceTest d) a f w := by
  have hk {b : ℝ} (hb : 0<b) := hu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    (scaledTest_smooth (kernel_smooth d) b w).continuous
    (scaledTest_compact (fun _ => kernel_zero) hb w)
  have h := hpde (scaledTest (differenceTest d) a w) (scaledTest_smooth (differenceTest_smooth d) a w)
    (scaledTest_compact (fun _ => differenceTest_zero) ha w)
    ((scaledTest_tsupport (fun _ => differenceTest_zero) ha w).trans hball)
  simp only [scaledTest_difference_laplacian,mul_smul,sub_smul,integral_smul,
    integral_sub (hk ha) (hk (show 0<2*a by positivity))] at h
  exact h

end ThermalCrystals.Ground.AxisBootstrap
