import ThermalCrystals.Ground.LogShellSmooth
import ThermalCrystals.Ground.LogShellWeakDerivative
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Interpolation for weak Hilbert-valued derivative towers -/

noncomputable section
open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Convolution ContDiff ENNReal

namespace ThermalCrystals.Ground
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem normalized_average {w : ℝ → ℝ} {f : ℝ → H} (hn : ∀ x, 0 ≤ w x)
    (hw : Integrable w) (h1 : ∫ x, w x = 1)
    (hv : Integrable (fun x => w x • f x)) (hs : Integrable (fun x => w x * ‖f x‖^2)) :
    ‖∫ x, w x • f x‖^2 ≤ ∫ x, w x * ‖f x‖^2 := by
  let A := ∫ x, w x * ‖f x‖
  have e (x : ℝ) : ‖w x • f x‖ = w x * ‖f x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hn x)]
  have hn1 : Integrable (fun x => w x * ‖f x‖) := by simpa only [e] using hv.norm
  have hb : ‖∫ x, w x • f x‖ ≤ A := by simpa only [A,e] using norm_integral_le_integral_norm (fun x => w x • f x)
  have var : 0 ≤ ∫ x, w x * ‖f x‖^2 - (2*A)*(w x * ‖f x‖) + A^2*w x := by
    apply integral_nonneg
    intro x
    change 0 ≤ w x * ‖f x‖^2 - (2*A)*(w x * ‖f x‖) + A^2*w x
    nlinarith only [mul_nonneg (hn x) (sq_nonneg (‖f x‖-A))]
  have hsub : Integrable (fun x => w x * ‖f x‖^2 - (2*A)*(w x * ‖f x‖)) := hs.sub (hn1.const_mul _)
  rw [integral_add hsub (hw.const_mul (A^2)), integral_sub hs (hn1.const_mul (2*A)),
    integral_const_mul, integral_const_mul, h1] at var
  change 0 ≤ (∫ x, w x * ‖f x‖^2) - 2*A*A + A^2*1 at var
  nlinarith only [var, pow_le_pow_left₀ (norm_nonneg _) hb 2]

omit [CompleteSpace H] in
private theorem smooth_norm_bound (b : ContDiffBump (0 : ℝ)) {f : ℝ → H} (hf : MemLp f 2 volume) :
    MemLp (b.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume ∧
      lpNorm (b.normed volume ⋆[lsmul ℝ ℝ, volume] f) 2 volume ≤ lpNorm f 2 volume := by
  let ρ := b.normed (volume : Measure ℝ)
  have hc : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hd : Continuous ρ := b.continuous_normed
  have hρ : Integrable ρ := b.integrable_normed
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) := hf.integrable_norm_pow (by norm_num)
  have he : Integrable (ρ ⋆[lsmul ℝ ℝ, volume] (fun x => ‖f x‖^2)) :=
    hρ.integrable_convolution (lsmul ℝ ℝ) hsq
  have hm := hc.continuous_convolution_left (lsmul ℝ ℝ) hd (hf.locallyIntegrable (by norm_num))
  have hb (x : ℝ) : ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖^2 ≤ (ρ ⋆[lsmul ℝ ℝ, volume] (fun t => ‖f t‖^2)) x := by
    let w := fun t => ρ (x-t)
    have hw : Integrable w := hρ.comp_sub_left x
    have hw1 : (∫ t, w t) = 1 := by simpa only [w, ρ, integral_sub_left_eq_self] using b.integral_normed (μ := volume)
    have hwf : Integrable (fun t => w t • f t) :=
      hc.convolutionExists_right (lsmul ℝ ℝ).flip (hf.locallyIntegrable (by norm_num)) hd x
    have hws : Integrable (fun t => w t * ‖f t‖^2) :=
      hc.convolutionExists_right (lsmul ℝ ℝ).flip hsq.locallyIntegrable hd x
    simpa only [convolution_lsmul_swap, w, smul_eq_mul] using
      normalized_average (fun t => b.nonneg_normed (x-t)) hw hw1 hwf hws
  have hi : Integrable (fun x => ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2) := by
    refine he.mono' (hm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb x
  have hv := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi
  refine ⟨hv, ?_⟩
  have ineq := integral_mono hi he hb
  rw [integral_convolution (lsmul ℝ ℝ) hρ hsq, show ∫ x, ρ x = 1 from b.integral_normed] at ineq
  simp only [lsmul_apply, smul_eq_mul, one_mul] at ineq
  exact (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp ((logShell_lpNorm_sq hv).le.trans (ineq.trans (logShell_lpNorm_sq hf).symm.le))

omit [CompleteSpace H] in
private theorem HasLogShellDerivativeOn.smooth {u du : ℝ → H}
    (h : HasLogShellDerivativeOn univ u du) (hu : MemLp u 2 volume)
    (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    HasDerivAt (b.normed volume ⋆[lsmul ℝ ℝ, volume] u)
      ((b.normed volume ⋆[lsmul ℝ ℝ, volume] du) x) x := by
  let ρ := b.normed (volume : Measure ℝ)
  have hc : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hd : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have D := hc.hasDerivAt_convolution_left (lsmul ℝ ℝ) (hd.of_le (by simp))
    (hu.locallyIntegrable (by norm_num)) x
  have eq : (deriv ρ ⋆[lsmul ℝ ℝ, volume] u) x = (ρ ⋆[lsmul ℝ ℝ, volume] du) x := by
    let φ := fun s => ρ (x-s)
    have hφ : ContDiff ℝ ∞ φ := hd.comp (contDiff_const.sub contDiff_id)
    have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
    have dφ (s : ℝ) : deriv φ s = -deriv ρ (x-s) := by
      simpa only [φ, Function.comp_def, mul_neg_one] using
        (((hd.differentiable (by simp)) (x-s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub x)).deriv
    have e := h φ hφ hφc (subset_univ _)
    simp only [dφ, neg_smul, integral_neg, neg_inj] at e
    simpa only [convolution_lsmul_swap, φ] using e
  exact eq ▸ D

private def logBump (m : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1/((m:ℝ)+1), 2/((m:ℝ)+1), by positivity, div_lt_div_of_pos_right (by norm_num) (by positivity)⟩

/-- The sharp homogeneous interpolation inequality on the whole real line for an arbitrary
weak L² tower. The caller can start at any derivative level. -/
theorem logShell_weak_interpolation (F : ℕ → ℝ → H) {p i : ℕ} (hp : 0 < p) (hi : i ≤ p)
    (hLp : ∀ j, j ≤ p → MemLp (F j) 2 (volume : Measure ℝ))
    (hD : ∀ j, j < p → HasLogShellDerivativeOn univ (F j) (F (j+1))) :
    lpNorm (F i) 2 volume ≤ (lpNorm (F 0) 2 volume)^(1-(i:ℝ)/p) *
      (lpNorm (F p) 2 volume)^((i:ℝ)/p) := by
  let U (m j : ℕ) := (logBump m).normed volume ⋆[lsmul ℝ ℝ, volume] F j
  let θ := (i:ℝ)/p
  let C := (lpNorm (F 0) 2 volume)^(1-θ) * (lpNorm (F p) 2 volume)^θ
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ' : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hp)).mpr (by exact_mod_cast hi))
  have hU m j (hj : j ≤ p) := smooth_norm_bound (logBump m) (hLp j hj)
  have bound (m : ℕ) : lpNorm (U m i) 2 volume ≤ C := by
    have hh := logShell_smooth_interpolation (U m) hp hi (fun j hj => (hU m j hj).1)
      (fun j hj => (hD j hj).smooth (hLp j hj.le) (logBump m))
    exact hh.trans (mul_le_mul (Real.rpow_le_rpow lpNorm_nonneg (hU m 0 (Nat.zero_le p)).2 hθ')
      (Real.rpow_le_rpow lpNorm_nonneg (hU m p le_rfl).2 hθ) (Real.rpow_nonneg lpNorm_nonneg _)
      (Real.rpow_nonneg lpNorm_nonneg _))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun m => U m i x) atTop (𝓝 (F i x)) := by
    apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) _ _ ((hLp i hi).locallyIntegrable (by norm_num))
    · simpa [logBump, div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    · exact Eventually.of_forall fun m => by simp [logBump, div_eq_mul_inv]
  have hfat := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun m => (hU m i hi).1.aestronglyMeasurable)
    (F i) (hLp i hi).aestronglyMeasurable hlim
  have hb (m : ℕ) : eLpNorm (U m i) 2 volume ≤ ENNReal.ofReal C := by
    rw [← ofReal_lpNorm (hU m i hi).1]
    exact ENNReal.ofReal_le_ofReal (bound m)
  have e : eLpNorm (F i) 2 volume ≤ ENNReal.ofReal C :=
    hfat.trans (by simpa using liminf_le_liminf (f := atTop) (Eventually.of_forall hb))
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg lpNorm_nonneg _) (Real.rpow_nonneg lpNorm_nonneg _)
  simpa only [toReal_eLpNorm, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top e

end ThermalCrystals.Ground
