module

public import ThermalCrystals.Ground.AxisBootstrapWeakPoisson

/-! # All spatial derivatives of the scaled kernel -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The multilinear spatial derivative of the scaled kernel. -/
def kernelJet {d : ℕ} (φ : Chart d → ℝ) (a : ℝ) (k : ℕ) (w z : Chart d) :=
  a^(dimension d+k) • iteratedFDeriv ℝ k φ (a•(w-z))

/-- A nonnegative uniform bound for the norm of the k-th kernel derivative. -/
def jetBound {d : ℕ} (φ : Chart d → ℝ) (k : ℕ) :=
  max 0 (⨆ w, ‖iteratedFDeriv ℝ k φ w‖)

theorem jetBound_nonneg {d : ℕ} (φ : Chart d → ℝ) (k : ℕ) : 0≤jetBound φ k := le_max_left ..

theorem iteratedFDeriv_le_jetBound {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (k : ℕ) (w : Chart d) : ‖iteratedFDeriv ℝ k φ w‖ ≤ jetBound φ k :=
  (le_ciSup (((hφ.continuous_iteratedFDeriv (m := k) (by simp)).norm).bddAbove_range_of_hasCompactSupport
    (hc.iteratedFDeriv (𝕜 := ℝ) k).norm) w).trans (le_max_right ..)

/-- The k-th derivative of the translated scaled test is the kernel jet. -/
theorem scaledTest_iteratedFDeriv {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : ℝ) (k : ℕ) (w z : Chart d) :
    iteratedFDeriv ℝ k (fun y => scaledTest φ a y z) w = kernelJet φ a k w z := by
  have hs : ContDiff ℝ ∞ (fun y : Chart d => φ (a•(y-z))) :=
    hφ.comp ((contDiff_id.sub contDiff_const).const_smul a)
  change iteratedFDeriv ℝ k (fun y : Chart d => a^(dimension d) • φ (a•(y-z))) w = _
  rw [iteratedFDeriv_const_smul_apply' ((hs.of_le (by simp : (k:ℕ∞ω)≤∞)).contDiffAt)]
  rw [iteratedFDeriv_comp_sub (f := fun y => φ (a•y)) k z w]
  rw [iteratedFDeriv_comp_const_smul a (hφ.of_le (by simp : (k:ℕ∞ω)≤∞))]
  simp only [kernelJet,smul_smul,pow_add]

theorem kernelJet_continuous {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : ℝ) (k : ℕ) (w : Chart d) : Continuous (kernelJet φ a k w) :=
  ((hφ.continuous_iteratedFDeriv (m := k) (by simp)).comp
    (((continuous_const (y := w)).sub (continuous_id (X := Chart d))).const_smul a)).const_smul (a^(dimension d+k))

theorem kernelJet_norm_le {d : ℕ} {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {a : ℝ} (ha : 0≤a) (k : ℕ) (w z : Chart d) :
    ‖kernelJet φ a k w z‖ ≤ a^(dimension d+k)*jetBound φ k := by
  rw [kernelJet,norm_smul,Real.norm_of_nonneg (pow_nonneg ha _)]
  exact mul_le_mul_of_nonneg_left (iteratedFDeriv_le_jetBound hφ hc ..) (pow_nonneg ha _)

theorem kernelJet_zero {d : ℕ} {φ : Chart d → ℝ} (hzero : ∀ x, 1≤‖x‖ → φ x=0)
    {a : ℝ} (ha : 0<a) (k : ℕ) (w z : Chart d) (hz : z ∉ ball w (2*a⁻¹)) :
    kernelJet φ a k w z=0 := by
  have hr : 2*a⁻¹≤‖w-z‖ := by simpa only [mem_ball,not_lt,dist_comm z w,dist_eq_norm] using hz
  have hd : 1<‖a•(w-z)‖ := by
    rw [norm_smul,Real.norm_of_nonneg ha.le]
    have hi : a*a⁻¹=1 := mul_inv_cancel₀ ha.ne'
    nlinarith [mul_le_mul_of_nonneg_left hr ha.le]
  have hs : tsupport φ ⊆ closedBall 0 1 := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hn
    rw [mem_closedBall_zero_iff] at hn
    exact hx (hzero x (le_of_not_ge hn))
  have hz' : a•(w-z) ∉ tsupport (iteratedFDeriv ℝ k φ) := by
    intro hx
    exact hd.not_ge (mem_closedBall_zero_iff.mp (hs (tsupport_iteratedFDeriv_subset k hx)))
  simp [kernelJet,image_eq_zero_of_notMem_tsupport hz']

/-- The derivative of a scaled scalar test times a fixed vector is the corresponding vector-valued
kernel jet. -/
theorem scaledTest_smul_iteratedFDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Chart d → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : ℝ) (k : ℕ) (w z : Chart d) (v : E) :
    iteratedFDeriv ℝ k (fun y => scaledTest φ a y z • v) w = (kernelJet φ a k w z).smulRight v := by
  have hs : ContDiff ℝ ∞ (fun y => scaledTest φ a y z) :=
    contDiff_const.mul (hφ.comp ((contDiff_id.sub contDiff_const).const_smul a))
  rw [iteratedFDeriv_smul_const_apply ((hs.of_le (by simp : (k:ℕ∞ω)≤∞)).contDiffAt),scaledTest_iteratedFDeriv hφ]
  rfl

end ThermalCrystals.Ground.AxisBootstrap
