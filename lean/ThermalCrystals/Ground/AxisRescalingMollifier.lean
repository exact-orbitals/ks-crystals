module

public import ThermalCrystals.Ground.AxisBootstrapLocalError

/-! Uniform error between a rescaled profile and one fixed radial average. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

/-- The first compactness estimate in the axis rescaling criterion. The weak
source may be as large as ε times the sum of the two Coulomb poles plus ε.
The bound is uniform in the center, including either axis. -/
theorem WeakPoissonOn.rescaled_average_error {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Set (Chart d)} {u f : Chart d → E}
    (hpde : WeakPoissonOn Ω u f) (hu : IntegrableOn u Ω) (hf : IntegrableOn f Ω)
    {w : Chart d} (hcont : ContinuousAt u w) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hball : ball w (2*t) ⊆ Ω)
    (hs : ∀ᵐ z ∂volume.restrict (ball w (2*t)), ‖f z‖ ≤ ε*(1+poles z)) :
    ‖average Ω (kernel d) t⁻¹ u w-u w‖ ≤
      ε * (4*jetBound (differenceTest d) 0 *
        (chartPoleConstant d*2^(2*d+5)*t + volumeConstant d*2^(dimension d)*t^2)) := by
  let R := max (2*t) ‖w‖
  have hs' : ∀ᵐ z ∂volume.restrict (ball w (2*t)),
      ‖f z‖ ≤ ε * radius z ^ (0:ℝ) * poles z +
        ε * radius z ^ (0:ℝ) + 0 * radius z ^ (0:ℝ) * poles z := by
    filter_upwards [hs] with z hz
    simpa only [Real.rpow_zero, mul_one, zero_mul, zero_add, add_zero, mul_add, add_comm] using hz
  have H := hpde.local_error hu hf hcont ht (le_max_left (2*t) ‖w‖)
    (le_max_right (2*t) ‖w‖) hball (q := 0) (p := 0) (h := 0)
    (a := ε) (b := ε) (c := 0) le_rfl le_rfl le_rfl hε hε le_rfl hs'
  refine H.trans_eq ?_
  simp only [poleEnvelope, regularEnvelope, Real.rpow_zero, mul_one, add_zero]
  ring

end ThermalCrystals.Ground.AxisBootstrap
