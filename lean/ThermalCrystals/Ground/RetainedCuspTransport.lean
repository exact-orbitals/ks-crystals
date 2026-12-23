module

public import ThermalCrystals.Ground.RetainedTraceEquation
public import ThermalCrystals.Ground.AngularCuspGauge

/-! # The gradient of the leading trace against the gradient of the pair field

The leading trace has a cusp at the second nucleus. In the product rule for the pair field times the
trace, the products of the two gradients therefore have a part that depends on the direction
`y / |y|` only. Without this part they are continuous at `y = 0`. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport ColumnRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
    (P : U.RetainedChart)

/-- The derivative of the projected trace: with `v = e^(-ζ ‖y‖) u`, it is the derivative of the
exponential times `u` plus the exponential times the derivative of `u`. -/
def traceGradient (j i : Fin 3) (y : Phys) : ℂ :=
  let ζ := centreCharge M U.nucleus
  let v := P.projectedTrace ([],false) j
  (-ζ * cuspDirection i y) • v y + cuspGauge (-ζ) y •
    fderiv ℝ (fun w => cuspGauge ζ w • v w) y (EuclideanSpace.single i 1)

/-- Minus the sum of the products of the gradients of the pair field and of the projected trace. The
derivative of the pair field is minus the Hessian of the pair potential. -/
def cuspTransport (y : Phys) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    cartesianHessian (fun x : Phys => ‖x‖⁻¹) (c-U.nucleus-y) i j • P.traceGradient j i y

private theorem direction_zero (i : Fin 3) {f : Phys → ℂ} (hf : ContinuousAt f 0)
    (h0 : f 0 = 0) : ContinuousAt (fun y => cuspDirection i y • f y) 0 := by
  change Tendsto _ _ (𝓝 (cuspDirection i 0 • f 0))
  rw [h0, smul_zero]
  have t : Tendsto (fun y => ‖f y‖) (𝓝 0) (𝓝 0) := by simpa [h0] using hf.norm.tendsto
  refine squeeze_zero_norm (fun y => ?_) t
  have bound : ‖cuspDirection i y‖ ≤ 1 := by
    change ‖y i / ‖y‖‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, abs_norm]
    by_cases hy : y = 0
    · simp [hy]
    exact (div_le_one (norm_pos_iff.mpr hy)).mpr (PiLp.norm_apply_le y i)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) bound

private theorem hessian_continuous_zero {x : Phys} (hx : x ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun y => cartesianHessian (fun z : Phys => ‖z‖⁻¹) (x-y) i j) 0 := by
  have h : ContDiffAt ℝ ∞ (fun z : Phys => ‖z‖⁻¹) (x-0) := by
    rw [sub_zero]
    exact (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  have g : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun w : Phys => ‖w‖⁻¹)
      z (EuclideanSpace.single j 1)) (x-0) :=
    (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have d : ContinuousAt (fun z => cartesianHessian (fun w : Phys => ‖w‖⁻¹) z i j) (x-0) :=
    ((g.fderiv_right (m := 1) (by simp)).clm_apply
      (contDiffAt_const (c := EuclideanSpace.single i (1 : ℝ)))).continuousAt
  exact d.comp (show ContinuousAt (fun y : Phys => x-y) 0 by fun_prop)

private theorem transport_term (i : Fin 3) {ζ : ℝ} {h : Phys → ℝ} {v : Phys → ℂ}
    (hh : ContinuousAt h 0) (hg : ContDiffAt ℝ 1 (fun y => cuspGauge ζ y • v y) 0) :
    ContinuousAt (fun y : Phys => h y • ((-ζ * cuspDirection i y) • v y + cuspGauge (-ζ) y •
      fderiv ℝ (fun w => cuspGauge ζ w • v w) y (EuclideanSpace.single i 1)) +
      (ζ * cuspDirection i y) • (h 0 • v 0)) 0 := by
  have ce : ContinuousAt (cuspGauge (n := 3) (-ζ)) 0 := by
    have : Continuous (cuspGauge (n := 3) (-ζ)) := by unfold cuspGauge; fun_prop
    exact this.continuousAt
  have hv : ContinuousAt v 0 := by
    have eq : v = fun y => cuspGauge (-ζ) y • (cuspGauge ζ y • v y) := by
      funext y
      simp only [cuspGauge, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
        Real.exp_zero, one_smul]
    rw [eq]
    exact ce.smul hg.continuousAt
  have hd : ContinuousAt (fun y => fderiv ℝ (fun w => cuspGauge ζ w • v w) y
      (EuclideanSpace.single i 1)) 0 :=
    ((hg.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt
  have dz : ContinuousAt (fun y => cuspDirection i y • (h 0 • v 0 - h y • v y)) 0 :=
    direction_zero i (continuousAt_const.sub (hh.smul hv)) (sub_self _)
  refine ((hh.smul (ce.smul hd)).add (dz.const_smul ζ)).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply']
  module

private theorem transport_sum {ζ : ℝ} {H : Phys → Matrix (Fin 3) (Fin 3) ℝ}
    {v : Fin 3 → Phys → ℂ} (hh : ∀ i j, ContinuousAt (fun y => H y i j) 0)
    (hg : ∀ j, ContDiffAt ℝ 1 (fun y => cuspGauge ζ y • v j y) 0) :
    ContinuousAt (fun y : Phys => (∑ i : Fin 3, ∑ j : Fin 3, H y i j •
        ((-ζ * cuspDirection i y) • v j y + cuspGauge (-ζ) y •
          fderiv ℝ (fun w => cuspGauge ζ w • v j w) y (EuclideanSpace.single i 1))) +
      (ζ / ‖y‖) • corner_dipole (leadingTraceDipole (H 0) v) y) 0 := by
  have sum := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (transport_term i (hh i j) (hg j)).tendsto
  refine ContinuousAt.congr (f := fun y => ∑ i : Fin 3, ∑ j : Fin 3, (H y i j •
        ((-ζ * cuspDirection i y) • v j y + cuspGauge (-ζ) y •
          fderiv ℝ (fun w => cuspGauge ζ w • v j w) y (EuclideanSpace.single i 1)) +
      (ζ * cuspDirection i y) • (H 0 i j • v j 0))) sum (Eventually.of_forall fun y => ?_)
  simp only [Finset.sum_add_distrib, corner_dipole_apply, leadingTraceDipole, Finset.smul_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [cuspDirection, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div]
  ring

/-- After subtraction of the leading directional term `cuspTransport` is continuous at zero. -/
theorem cuspTransport_regular :
    ContinuousAt (fun y : Phys => P.cuspTransport y +
      (centreCharge M U.nucleus / ‖y‖) • corner_dipole P.dipole y) 0 := by
  have h := transport_sum (ζ := centreCharge M U.nucleus)
    (H := fun y => cartesianHessian (fun x : Phys => ‖x‖⁻¹) (c-U.nucleus-y))
    (v := P.projectedTrace ([],false))
    (hessian_continuous_zero (sub_ne_zero.mpr U.ne_centre.symm))
    (fun j => (P.projectedTrace_equation ([],false) j).1.contDiffAt (ball_mem_nhds _ P.r_pos))
  rw [sub_zero] at h
  exact h

/-- The odd part of `cuspTransport` is the directional term of the dipole up to a function that
tends to zero. -/
theorem cuspTransport_odd :
    Tendsto (fun y : Phys => (P.cuspTransport y - P.cuspTransport (-y)) / 2 +
      (centreCharge M U.nucleus / ‖y‖) • corner_dipole P.dipole y)
      (𝓝 0) (𝓝 0) := by
  let f := fun y : Phys => P.cuspTransport y +
    (centreCharge M U.nucleus / ‖y‖) • corner_dipole P.dipole y
  have hf : ContinuousAt f 0 := P.cuspTransport_regular
  have hn : Tendsto (fun y : Phys => -y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : Phys))
  have ht := (hf.tendsto.sub (hf.tendsto.comp hn)).div_const (2 : ℂ)
  rw [sub_self, zero_div] at ht
  refine ht.congr fun y => ?_
  simp only [Function.comp_apply, f, norm_neg, map_neg, Complex.real_smul]
  ring

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
