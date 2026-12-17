import ThermalCrystals.Rellich
import ThermalCrystals.ProbeFree

/-! # Density and Bessel bound of real Fourier windows on the reference cube -/
noncomputable section
open MeasureTheory Finset
namespace ThermalCrystals.BlobBudget
variable {n : ℕ}


/-- Along any physical coordinate line a real sine/cosine pair has the
original root kinetic term plus the squared phase derivative times density.
This also includes the zero-frequency column. -/
theorem window_directional_energy {u θ : ℝ → ℝ} {du dθ t : ℝ}
    (hu : HasDerivAt u du t) (hθ : HasDerivAt θ dθ t) :
    (deriv (fun s => u s * Real.cos (θ s)) t)^2 +
      (deriv (fun s => u s * Real.sin (θ s)) t)^2 = du^2 + (u t)^2*dθ^2 := by
  change (deriv (u * (fun s => Real.cos (θ s))) t)^2 + (deriv (u * (fun s => Real.sin (θ s))) t)^2 = _
  rw [(hu.mul hθ.cos).deriv,(hu.mul hθ.sin).deriv]
  linear_combination (du^2+(u t)^2*dθ^2) * Real.sin_sq_add_cos_sq (θ t)

end ThermalCrystals.BlobBudget
