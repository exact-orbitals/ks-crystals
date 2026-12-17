import ThermalCrystals.Ground.PartialWaveRadialGradientBase
import Common.Analysis.HoffmannOstenhof.ConfigGradient
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution

/-! # Mollification of actual Cartesian weak jets in finite-dimensional Euclidean space -/

noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ContDiff Convolution ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The derivative of a smoothing by an arbitrary scalar test kernel is the smoothing of the
corresponding weak Cartesian derivative. In particular, the kernel may be chosen radial. -/
theorem HasHilbertWeakGradientN.fderiv_convolution {f : E n → H} {g : Fin n → E n → H}
    (h : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f volume)
    {ρ : E n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (x v : E n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) x v =
      (ρ ⋆[lsmul ℝ ℝ, volume] (fun t => ∑ j, v j • g j t)) x := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  have hswap : (ρ ⋆[L, volume] f) = (f ⋆[L.flip, volume] ρ) := by rw [convolution_flip]
  have hD := hc.hasFDerivAt_convolution_right L.flip hf (hd.of_le (by simp)) x
  change fderiv ℝ (ρ ⋆[L, volume] f) x v = _
  rw [hswap, hD.fderiv, convolution_def]
  have hex := (hc.fderiv ℝ).convolutionExists_right (L.flip.precompR (E n)) hf
    (hd.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply hex.integrable]
  change (∫ t, (fderiv ℝ ρ (x-t) v) • f t) = _
  let φ : E n → ℝ := fun t => ρ (x-t)
  have hφ : ContDiff ℝ ∞ φ := hd.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hφd (t : E n) : fderiv ℝ φ t v = -fderiv ℝ ρ (x-t) v := by
    have hl : HasFDerivAt (fun y : E n => x-y) (-ContinuousLinearMap.id ℝ (E n)) t := by
      simpa using (hasFDerivAt_id t).const_sub x
    change fderiv ℝ (ρ ∘ (fun y : E n => x-y)) t v = _
    rw [(((hd.differentiable (by simp)) _).hasFDerivAt.comp t hl).fderiv]
    simp
  have hw := h φ hφ hφc v
  simp only [hφd, neg_smul, integral_neg, neg_inj] at hw
  simpa only [convolution_lsmul_swap, φ] using hw

/-- Differentiation of a mollified jet in one coordinate. -/
theorem HasHilbertWeakGradientN.partial_convolution {f : E n → H} {g : Fin n → E n → H}
    (h : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f volume)
    {ρ : E n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x : E n) (i : Fin n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) x (EuclideanSpace.single i (1 : ℝ)) =
      (ρ ⋆[lsmul ℝ ℝ, volume] g i) x := by
  rw [h.fderiv_convolution hf hd hc]
  congr 1
  ext t
  simp [EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']


section Contraction

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- A nonnegative scalar test kernel of mass one contracts the full unweighted Cartesian
energy of each component. This applies to radial as well as general test kernels. -/
theorem hilbert_mollifier_norm_sq_le {ρ : E n → ℝ} (hc : HasCompactSupport ρ)
    (hd : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (h1 : (∫ x, ρ x) = 1)
    {f : E n → K} (hf : MemLp f 2 volume) :
    MemLp (ρ ⋆[lsmul ℝ ℝ, volume] f) 2 volume ∧
      (∫ x, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hρ : Integrable ρ := hd.integrable_of_hasCompactSupport hc
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) := hf.integrable_norm_pow (by norm_num)
  have he : Integrable (ρ ⋆[lsmul ℝ ℝ, volume] (fun x => ‖f x‖ ^ 2)) :=
    hρ.integrable_convolution (lsmul ℝ ℝ) hsq
  have hm := hc.continuous_convolution_left (lsmul ℝ ℝ) hd (hf.locallyIntegrable (by norm_num))
  have hb (x : E n) : ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2 ≤
      (ρ ⋆[lsmul ℝ ℝ, volume] (fun t => ‖f t‖ ^ 2)) x := by
    let w := fun t => ρ (x-t)
    have hw : Integrable w := hρ.comp_sub_left x
    have hw1 : (∫ t, w t) = 1 := by simpa only [w, integral_sub_left_eq_self] using h1
    have hwf : Integrable (fun t => w t • f t) :=
      hc.convolutionExists_right (lsmul ℝ ℝ).flip (hf.locallyIntegrable (by norm_num)) hd x
    have hws : Integrable (fun t => w t * ‖f t‖^2) :=
      hc.convolutionExists_right (lsmul ℝ ℝ).flip hsq.locallyIntegrable hd x
    simpa only [convolution_lsmul_swap, w, smul_eq_mul] using
      CoulombSystems.HoffmannOstenhof.ConfigAnalysis.norm_integral_sq_le hw hw1
        (fun t => hp (x-t)) hwf hws
  have hi : Integrable (fun x => ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2) := by
    refine he.mono' (hm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hb x
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hi, ?_⟩
  refine (integral_mono hi he hb).trans_eq ?_
  rw [integral_convolution (lsmul ℝ ℝ) hρ hsq, h1]
  simp

end Contraction

end ThermalCrystals.Ground
