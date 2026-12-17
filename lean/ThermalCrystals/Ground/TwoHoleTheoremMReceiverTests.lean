import ThermalCrystals.Ground.TwoHoleLeafStatements
import Mathlib.MeasureTheory.Function.Holder

/-! # Theorem M: integral realization of receiver slice tests

The kinetic test with the Coulomb pole and the ordinary source test are
bounded on receiver `L²`. An `L²` field of exterior-form tests gives the
other bounded functional used by the tested axis row.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace ThermalCrystals.Ground

private theorem receiver_test_inv_memLp (φ : Phys → ℝ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) : MemLp (fun y => φ y * ‖y‖⁻¹) 2 volume := by
  let v := fun y : Phys => (‖y‖⁻¹) ^ 2
  have hloc : LocallyIntegrable v volume := by
    have d₀ : 1 ≤ Module.finrank ℝ Phys := by simp [Phys]
    have d₂ : (2 : ℝ) < Module.finrank ℝ Phys := by norm_num [Phys]
    apply locallyIntegrable_of_norm_le_rpow (C := 1) d₀ d₂ _ (by dsimp [v]; fun_prop)
    filter_upwards with y
    simp [v, Real.rpow_neg (norm_nonneg y), inv_pow]
  have hp := hloc.integrable_smul_left_of_hasCompactSupport (hφ.mul hφ) hc.mul_right
  apply (memLp_two_iff_integrable_sq_norm
    (by fun_prop : AEStronglyMeasurable (fun y => φ y * ‖y‖⁻¹) volume)).2
  apply hp.congr
  filter_upwards with y
  simp [v, Real.norm_eq_abs, mul_pow, sq_abs, ← sq]

/-- The exact scalar coefficient of the ungauged kinetic test, expressed
as a test on the gauged `L²` slice. -/
def twoHoleReceiverKineticTest (ζ : ℝ) (φ : Phys → ℝ) (y : Phys) : ℝ :=
  Real.exp (-ζ * ‖y‖) * (-(1 / 2 : ℝ) * (∑ i : Fin 3,
    iteratedFDeriv ℝ 2 φ y (fun _ => EuclideanSpace.single i (1 : ℝ))) - (ζ / ‖y‖) * φ y)

/-- The frozen receiver Coulomb test acts on the gauged kinetic slice in `L²`.
In dimension three the test multiplied by `1 / ‖y‖` is still square integrable. -/
theorem twoHoleReceiverKineticTest_memLp (ζ : ℝ) (φ : Phys → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (twoHoleReceiverKineticTest ζ φ) 2 volume := by
  let g := fun y : Phys => Real.exp (-ζ * ‖y‖)
  have hg : Continuous g := by dsimp [g]; fun_prop
  let H (i : Fin 3) := fun y : Phys =>
    iteratedFDeriv ℝ 2 φ y (fun _ => EuclideanSpace.single i (1 : ℝ))
  let Δ := fun y => ∑ i, H i y
  have hΔ : Continuous Δ := continuous_finsetSum Finset.univ fun i _ =>
    (continuous_eval_const (fun _ => EuclideanSpace.single i (1 : ℝ))).comp
      (hφ.continuous_iteratedFDeriv (m := 2) (by simp))
  have hcΔ : HasCompactSupport Δ := by
    refine hc.mono' fun y hy => ?_
    by_contra hn
    apply hy
    have hDy : iteratedFDeriv ℝ 2 φ y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_iteratedFDeriv_subset 2 h))
    simp [Δ, H, hDy]
  have h1 : MemLp (fun y => g y * Δ y) 2 volume :=
    (hg.mul hΔ).memLp_of_hasCompactSupport hcΔ.mul_left
  have h2 : MemLp (fun y => (g y * φ y) * ‖y‖⁻¹) 2 volume :=
    receiver_test_inv_memLp _ (hg.mul hφ.continuous) hc.mul_left
  have he : twoHoleReceiverKineticTest ζ φ =
      fun y => (-(1 / 2 : ℝ)) * (g y * Δ y) - ζ * ((g y * φ y) * ‖y‖⁻¹) := by
    funext y
    simp only [twoHoleReceiverKineticTest, g, Δ, H, div_eq_mul_inv]
    ring
  rw [he]
  exact (h1.const_mul _).sub (h2.const_mul _)

/-- The source test after moving the receiver ungauging factor into the test. -/
def twoHoleReceiverSourceTest (ζ : ℝ) (φ : Phys → ℝ) (y : Phys) : ℝ :=
  Real.exp (-ζ * ‖y‖) * φ y

theorem twoHoleReceiverSourceTest_memLp (ζ : ℝ) (φ : Phys → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (twoHoleReceiverSourceTest ζ φ) 2 volume := by
  have h : Continuous (fun y : Phys => Real.exp (-ζ * ‖y‖)) := by fun_prop
  exact (h.mul hφ).memLp_of_hasCompactSupport hc.mul_left

/-- A field of `L²` linear tests on the receiver slice gives a bounded
functional through the Bochner integral. -/
def twoHoleReceiverDualTest {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (b : Phys → Q →L[ℂ] ℂ) (hb : MemLp b 2 volume) :
    Lp Q 2 (volume : Measure Phys) →L[ℂ] ℂ :=
  (ContinuousLinearMap.id ℂ (Q →L[ℂ] ℂ)).lpPairing (volume : Measure Phys) 2 2 (hb.toLp b)

theorem twoHoleReceiverDualTest_apply {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (b : Phys → Q →L[ℂ] ℂ) (hb : MemLp b 2 volume) (q : Lp Q 2 (volume : Measure Phys)) :
    twoHoleReceiverDualTest b hb q = ∫ y, b y (q y) := by
  change ((ContinuousLinearMap.id ℂ (Q →L[ℂ] ℂ)).lpPairing (volume : Measure Phys) 2 2
    (hb.toLp b)) q = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp] with y hy
  simp only [ContinuousLinearMap.id_apply, hy]

/-- A real `L²` receiver test times a fixed kinetic functional is a particular
case of the varying dual test. This applies to both receiver test coefficients. -/
def twoHoleReceiverScalarTest {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : Phys → ℝ) (ha : MemLp a 2 volume) (Θ : K →L[ℂ] ℂ) :
    Lp K 2 (volume : Measure Phys) →L[ℂ] ℂ :=
  let T : ℝ →L[ℝ] (K →L[ℂ] ℂ) := (ContinuousLinearMap.id ℝ ℝ).smulRight Θ
  twoHoleReceiverDualTest (fun y => a y • Θ) (T.comp_memLp' ha)

theorem twoHoleReceiverScalarTest_apply {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (a : Phys → ℝ) (ha : MemLp a 2 volume) (Θ : K →L[ℂ] ℂ)
    (v : Lp K 2 (volume : Measure Phys)) :
    twoHoleReceiverScalarTest a ha Θ v = ∫ y, a y • Θ (v y) := by
  exact twoHoleReceiverDualTest_apply _ _ v

end ThermalCrystals.Ground
