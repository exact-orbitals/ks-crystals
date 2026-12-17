import ThermalCrystals.Ground.LiftDifferenceTranslation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Strong difference quotients for the actual Hilbert-valued weak derivative -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace Convolution ContDiff ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The continuous L² observation obtained by integration against a scalar test. -/
def probe {φ : Space n → ℝ} (hm : MemLp φ 2 volume) : Column n H →L[ℝ] H :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).lpPairing volume 2 2 (hm.toLp φ)

theorem probe_apply {φ : Space n → ℝ} (hm : MemLp φ 2 volume) (f : Column n H) :
    probe hm f = ∫ x, φ x • f x := by
  rw [probe,lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  simp [hx]

private theorem probe_translate {φ : Space n → ℝ} (hm : MemLp φ 2 volume) (f : Column n H) (a : Space n) :
    probe hm (translate a f) = ((fun z => φ (-z)) ⋆[lsmul ℝ ℝ,volume] (f : Space n → H)) a := by
  rw [probe_apply,convolution_lsmul_swap]
  calc _ = ∫ x, (fun z => φ (-(a-z)) • f z) (x+a) := by
             apply integral_congr_ae
             filter_upwards [translate_ae a f] with x hx
             simp [hx]
       _ = _ := integral_add_right_eq_self (μ := (volume : Measure (Space n))) (fun z => φ (-(a-z)) • f z) a

private theorem probe_orbit_derivative {φ : Space n → ℝ} (smooth : ContDiff ℝ ∞ φ)
    (compact : HasCompactSupport φ) (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) (i : Fin n) (t : ℝ) :
    let P := probe (H := H) (smooth.continuous.memLp_of_hasCompactSupport compact)
    let e := EuclideanSpace.single i (1:ℝ)
    HasDerivAt (fun s : ℝ => P (translate (s • e) f)) (P (translate (t • e) (g i))) t := by
  dsimp only
  let ρ (x : Space n) := φ (-x)
  let e := EuclideanSpace.single i (1:ℝ)
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  have hd : ContDiff ℝ ∞ ρ := smooth.comp contDiff_neg
  have hc : HasCompactSupport ρ := compact.comp_homeomorph (Homeomorph.neg _)
  have localF := (Lp.memLp f).locallyIntegrable (by norm_num : 1 ≤ (2:ℝ≥0∞))
  have hf : ContDiff ℝ ∞ (ρ ⋆[L,volume] (f : Space n → H)) :=
    hc.contDiff_convolution_left L hd localF
  have path : HasDerivAt (fun s : ℝ => s • e) e t := by simpa using (hasDerivAt_id t).smul_const e
  simp_rw [probe_translate]
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t path).congr_deriv
    (weak.partial_convolution localF hd hc _ i)

/-- A genuine weak derivative integrates along the translation orbit as a Bochner integral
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
  let P := probe (H := H) (hd.continuous.memLp_of_hasCompactSupport hc (p := 2))
  rw [←probe_apply (hd.continuous.memLp_of_hasCompactSupport hc),←probe_apply (hd.continuous.memLp_of_hasCompactSupport hc)]
  change P (translate (h • e) f - f) = P (∫ t in (0:ℝ)..h, v t)
  rw [P.map_sub,← P.intervalIntegral_comp_comm (cv.intervalIntegrable _ _)]
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
    (fun t _ => probe_orbit_derivative hd hc f g weak i t) ((P.continuous.comp cv).intervalIntegrable _ _)
  simpa only [zero_smul,translate_zero] using ft.symm

/-- No step-size loss in the L² estimate, including at step zero. -/
theorem difference_norm_le (f : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN f (fun i => g i)) (i : Fin n) (h : ℝ) :
    ‖difference (EuclideanSpace.single i (1:ℝ)) h f‖ ≤ ‖g i‖ := by
  by_cases hz : h = 0
  · simp [hz,difference]
  rw [difference,norm_smul,Real.norm_eq_abs,abs_inv,translate_sub_eq_integral f g weak]
  apply (inv_mul_le_iff₀ (abs_pos.mpr hz)).2
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h)
    (f := fun t => translate (t • EuclideanSpace.single i (1:ℝ)) (g i))
    (fun t _ => ((translate _).norm_map (g i)).le)
  simpa [mul_comm] using bound

/-- Strong convergence to the identified weak Cartesian derivative, in the physical L² norm. -/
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
