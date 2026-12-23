module

public import ThermalCrystals.Ground.PartialWaveRadialGradientBase
public import Common.Analysis.HoffmannOstenhof.ConfigGradient
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convolution

/-! # Mollification of weakly differentiable functions with values in a Hilbert space -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ContDiff Convolution ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
/-- The derivative of the convolution with a smooth kernel of compact support is the convolution
with the weak derivative. -/
theorem HasHilbertWeakGradientN.fderiv_convolution {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (h : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f volume)
    {ρ : Euclid n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (x v : Euclid n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) x v =
      (ρ ⋆[lsmul ℝ ℝ, volume] (fun t => ∑ j, v j • g j t)) x := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  have hswap : (ρ ⋆[L, volume] f) = (f ⋆[L.flip, volume] ρ) := by rw [convolution_flip]
  have hD := hc.hasFDerivAt_convolution_right L.flip hf (hd.of_le (by simp)) x
  change fderiv ℝ (ρ ⋆[L, volume] f) x v = _
  rw [hswap, hD.fderiv, convolution_def]
  have hex := (hc.fderiv ℝ).convolutionExists_right (L.flip.precompR (Euclid n)) hf
    (hd.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply hex.integrable]
  change (∫ t, (fderiv ℝ ρ (x-t) v) • f t) = _
  let φ : Euclid n → ℝ := fun t => ρ (x-t)
  have hφ : ContDiff ℝ ∞ φ := hd.comp (contDiff_const.sub contDiff_id)
  have hφc : HasCompactSupport φ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hφd (t : Euclid n) : fderiv ℝ φ t v = -fderiv ℝ ρ (x-t) v := by
    have hl : HasFDerivAt (fun y : Euclid n => x-y) (-ContinuousLinearMap.id ℝ (Euclid n)) t := by
      simpa using (hasFDerivAt_id t).const_sub x
    change fderiv ℝ (ρ ∘ (fun y : Euclid n => x-y)) t v = _
    rw [(((hd.differentiable (by simp)) _).hasFDerivAt.comp t hl).fderiv]
    simp
  have hw := h φ hφ hφc v
  simp only [hφd, neg_smul, integral_neg, neg_inj] at hw
  simpa only [convolution_lsmul_swap, φ] using hw

/-- The partial derivative of a convolution. -/
theorem HasHilbertWeakGradientN.partial_convolution {f : Euclid n → H} {g : Fin n → Euclid n → H}
    (h : HasHilbertWeakGradientN f g) (hf : LocallyIntegrable f volume)
    {ρ : Euclid n → ℝ} (hd : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x : Euclid n) (i : Fin n) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, volume] f) x (EuclideanSpace.single i (1 : ℝ)) =
      (ρ ⋆[lsmul ℝ ℝ, volume] g i) x := by
  rw [h.fderiv_convolution hf hd hc]
  congr 1
  ext t
  simp [EuclideanSpace.single, PiLp.single_apply, ite_smul, Finset.sum_ite_eq']

section Contraction

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The convolution with a nonnegative kernel of integral one does not increase the `L²` norm. -/
theorem hilbert_mollifier_norm_sq_le {ρ : Euclid n → ℝ} (hc : HasCompactSupport ρ)
    (hd : Continuous ρ) (hp : ∀ x, 0 ≤ ρ x) (h1 : (∫ x, ρ x) = 1)
    {f : Euclid n → K} (hf : MemLp f 2 volume) :
    MemLp (ρ ⋆[lsmul ℝ ℝ, volume] f) 2 volume ∧
      (∫ x, ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2) ≤ ∫ x, ‖f x‖ ^ 2 := by
  have hρ : Integrable ρ := hd.integrable_of_hasCompactSupport hc
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) := hf.integrable_norm_pow (by norm_num)
  have he : Integrable (ρ ⋆[lsmul ℝ ℝ, volume] (fun x => ‖f x‖ ^ 2)) :=
    hρ.integrable_convolution (lsmul ℝ ℝ) hsq
  have hm := hc.continuous_convolution_left (lsmul ℝ ℝ) hd (hf.locallyIntegrable (by norm_num))
  have hb (x : Euclid n) : ‖(ρ ⋆[lsmul ℝ ℝ, volume] f) x‖ ^ 2 ≤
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
