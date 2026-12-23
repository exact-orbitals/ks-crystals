module

public import ThermalCrystals.Ground.PartialWaveRadialGradientPolar

/-! # Test functions and coordinate bounds for radial weak derivatives -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff Topology
namespace ThermalCrystals.Ground

/-- A smooth flux supported on a compact interval of positive radii can be used as
an ordinary compactly supported test on the real line. -/
theorem partialWave_positive_test {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A)
    {ε R : ℝ} (he : 0 < ε) (hzero : ∀ r, 0 < r → r ∉ Icc ε R → A r = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      ∀ r, 0 < r → ψ r = A r ∧ deriv ψ r = deriv A r := by
  let ψ := (Ioi (0:ℝ)).indicator A
  have hs : Function.support ψ ⊆ Icc ε R := by
    intro r hr
    by_contra hout
    apply hr
    by_cases hp : 0 < r
    · simpa only [ψ, indicator_of_mem (show r ∈ Ioi (0:ℝ) from hp)] using hzero r hp hout
    · exact indicator_of_notMem hp A
  have ht : tsupport ψ ⊆ Icc ε R := closure_minimal hs isClosed_Icc
  have heq (r : ℝ) (hr : 0 < r) : ψ =ᶠ[𝓝 r] A :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds (show r ∈ Ioi (0:ℝ) from hr))
      (fun _ hx => indicator_of_mem hx A)
  refine ⟨ψ, contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs,
    fun r hr => he.trans_le (ht hr).1, fun r hr => ⟨(heq r hr).self_of_nhds, (heq r hr).deriv_eq⟩⟩
  intro r
  by_cases hr : r ∈ tsupport ψ
  · exact hA.contDiffAt.congr_of_eventuallyEq (heq _ (he.trans_le (ht hr).1))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hr)

/-- Each direction cosine is a measurable bounded multiplier, including at the origin. -/
theorem partialWave_radialGradient_memLp {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {B : ℝ → H} (hg : MemLp (fun z : EuclideanSpace ℝ (Fin n) => B ‖z‖) 2)
    (j : Fin n) : MemLp (fun z : EuclideanSpace ℝ (Fin n) => (z j / ‖z‖) • B ‖z‖) 2 := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n) => z j / ‖z‖) :=
    (PiLp.continuous_apply 2 _ j).measurable.div continuous_norm.measurable
  apply hg.norm.mono' (hm.aestronglyMeasurable.smul hg.aestronglyMeasurable)
  apply ae_of_all
  intro z
  change ‖(z j / ‖z‖) • B ‖z‖‖ ≤ ‖B ‖z‖‖
  rw [norm_smul, norm_div]
  have h : ‖z j‖ / ‖‖z‖‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact div_le_one_of_le₀ (PiLp.norm_apply_le z j) (norm_nonneg z)
  exact mul_le_of_le_one_left (norm_nonneg _) h

end ThermalCrystals.Ground
