module

public import ThermalCrystals.Ground.LiftDifferenceTranslation
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Strong difference quotients for the Hilbert-valued weak derivative -/

@[expose] public noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace Convolution ContDiff ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The continuous L² observation obtained by integration against a scalar test. -/
def testPairing {φ : Euclid n → ℝ} (hm : MemLp φ 2 volume) : Column n H →L[ℝ] H :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).lpPairing volume 2 2 (hm.toLp φ)

theorem testPairing_apply {φ : Euclid n → ℝ} (hm : MemLp φ 2 volume) (f : Column n H) :
    testPairing hm f = ∫ x, φ x • f x := by
  rw [testPairing,lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  simp [hx]

private theorem testPairing_translate {φ : Euclid n → ℝ} (hm : MemLp φ 2 volume) (f : Column n H) (a : Euclid n) :
    testPairing hm (translate a f) = ((fun z => φ (-z)) ⋆[lsmul ℝ ℝ,volume] (f : Euclid n → H)) a := by
  rw [testPairing_apply,convolution_lsmul_swap]
  calc _ = ∫ x, (fun z => φ (-(a-z)) • f z) (x+a) := by
             apply integral_congr_ae
             filter_upwards [translate_ae a f] with x hx
             simp [hx]
       _ = _ := integral_add_right_eq_self (μ := (volume : Measure (Euclid n))) (fun z => φ (-(a-z)) • f z) a

private theorem testPairing_orbit_derivative {φ : Euclid n → ℝ} (smooth : ContDiff ℝ ∞ φ)
    (compact : HasCompactSupport φ) (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) (i : Fin n) (t : ℝ) :
    let P := testPairing (H := H) (smooth.continuous.memLp_of_hasCompactSupport compact)
    let e := EuclideanSpace.single i (1:ℝ)
    HasDerivAt (fun s : ℝ => P (translate (s • e) f)) (P (translate (t • e) (g i))) t := by
  dsimp only
  let ρ (x : Euclid n) := φ (-x)
  let e := EuclideanSpace.single i (1:ℝ)
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  have hd : ContDiff ℝ ∞ ρ := smooth.comp contDiff_neg
  have hc : HasCompactSupport ρ := compact.comp_homeomorph (Homeomorph.neg _)
  have localF := (Lp.memLp f).locallyIntegrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
  have hf : ContDiff ℝ ∞ (ρ ⋆[L,volume] (f : Euclid n → H)) :=
    hc.contDiff_convolution_left L hd localF
  have path : HasDerivAt (fun s : ℝ => s • e) e t := by simpa using (hasDerivAt_id t).smul_const e
  simp_rw [testPairing_translate]
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t path).congr_deriv
    (weak.partial_convolution localF hd hc _ i)

/-- A weak derivative integrates along the translation orbit as a Bochner integral
in the ambient L² space. This includes negative increments. -/
theorem translate_sub_eq_integral (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) (i : Fin n) (h : ℝ) :
    translate (h • EuclideanSpace.single i (1:ℝ)) f - f =
      ∫ t in (0:ℝ)..h, translate (t • EuclideanSpace.single i (1:ℝ)) (g i) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let v (t : ℝ) := translate (t • e) (g i)
  have cv : Continuous v := (translate_continuous _).comp (continuous_id.smul continuous_const)
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro φ hd hc
  let P := testPairing (H := H) (hd.continuous.memLp_of_hasCompactSupport hc (p := 2))
  rw [←testPairing_apply (hd.continuous.memLp_of_hasCompactSupport hc),←testPairing_apply (hd.continuous.memLp_of_hasCompactSupport hc)]
  change P (translate (h • e) f - f) = P (∫ t in (0:ℝ)..h, v t)
  rw [P.map_sub,← P.intervalIntegral_comp_comm (cv.intervalIntegrable _ _)]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun t _ => testPairing_orbit_derivative hd hc f g weak i t) ((P.continuous.comp cv).intervalIntegrable _ _)
  simpa only [zero_smul,translate_zero] using ft.symm

/-- Strong convergence to the identified weak Cartesian derivative, in the L² norm. -/
theorem difference_tendsto (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) (i : Fin n) :
    Tendsto (fun h => difference (EuclideanSpace.single i (1:ℝ)) h f) (𝓝[≠] 0) (𝓝 (g i)) := by
  let e := EuclideanSpace.single i (1:ℝ)
  let v (t : ℝ) := translate (t • e) (g i)
  have cv : Continuous v := (translate_continuous _).comp (continuous_id.smul continuous_const)
  have prim := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 0)
    cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have sl : Tendsto (fun h => slope (fun b => ∫ t in (0:ℝ)..b, v t) 0 h) (𝓝[≠] 0) (𝓝 (v 0)) := prim.tendsto_slope
  simp only [slope_def_module,sub_zero,intervalIntegral.integral_same,sub_zero] at sl
  have eq (h : ℝ) : difference e h f = h⁻¹ • ∫ t in (0:ℝ)..h, v t := by
    rw [difference,translate_sub_eq_integral f g weak]
  change Tendsto (fun h => difference e h f) _ _
  simp only [eq]
  simpa only [v,zero_smul,translate_zero] using sl

end ThermalCrystals.Ground.LiftRegularity
