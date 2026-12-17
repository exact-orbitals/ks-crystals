import ThermalCrystals.QuotientGradientIteration
import ThermalCrystals.QuotientHarmonicDecay
import ThermalCrystals.QuotientGradientData

/-! Physical essential gradient bound obtained by freezing the Hölder coefficient
and iterating the normalized comparison on concentric balls. -/
noncomputable section
open CoulombSystems CoulombSystems.ProbeFree MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.GradientIteration

/-- Only the ellipticity floor and Hölder modulus enter the multiplicative
constant. The forcing and initial root-mean-square gradient enter linearly. -/
theorem gradient_bound_of_ball_data {ell J α : ℝ} (hell : 0 < ell) (hJ : 0 ≤ J)
    (hα : 0 < α) (hα' : α ≤ 1) :
    ∃ M > (0:ℝ), ∀ {R K E : ℝ} {U : Phys → ℝ} {D : Fin 3 → Phys → ℝ} {A F : Phys → ℝ},
      0 < R → R ≤ 1 → 0 ≤ K →
      (∀ c : Phys, ∃ a : ℝ, Interior.GradientBallData c R U D A F a ell J α K E) →
      ∀ᵐ x ∂(volume : Measure Phys), ‖Interior.derivativeField D x‖ ≤ M*(E+K) := by
  obtain ⟨C,hC,hd⟩ := HarmonicDecay.harmonic_gradient_decay
  obtain ⟨θ,hθ,hθ',hgain⟩ := contraction_scale hC.le
  have ht : θ < 1 := by linarith
  obtain ⟨M,hM,hbound⟩ := physical_gradient_rms hC.le hθ ht hgain hα hα' hell hJ
  refine ⟨M,hM,?_⟩
  intro R K E U D A F hR hR' hK hdata
  obtain ⟨a₀,hd₀⟩ := hdata 0
  have hE : 0 ≤ E := nonneg_of_mul_nonneg_left
    (lpNorm_nonneg.trans hd₀.initial) (size_pos 0 hR)
  apply ae_bound_of_geometric_rms hR hθ ht (mul_nonneg hM.le (add_nonneg hE hK))
  · intro c
    obtain ⟨a,ha⟩ := hdata c
    have hp := (ha.subball R hR le_rfl).1
    apply memLp_finsetSum Finset.univ
    intro i _
    exact (hp i).2.1.continuousLinearMap_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single i (1:ℝ) : Phys))
  · intro c
    obtain ⟨a,ha⟩ := hdata c
    apply hbound hR hR' ha.floor hK ha.initial ha.subball
    intro r hr _ u H hp hz m
    exact ⟨_,hd hr hθ hθ' hp hz m⟩

end ThermalCrystals.GradientIteration
