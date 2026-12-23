module

public import ThermalCrystals.Rellich
public import ThermalCrystals.FreeElectrons

/-! Along a line, the kinetic energy of the pair `u cos θ`, `u sin θ` is that of `u` plus `u²`
times the squared derivative of the phase `θ`. -/

@[expose] public noncomputable section
open MeasureTheory Finset
namespace ThermalCrystals.Crowding

/-- At each point, `(u cos θ)'² + (u sin θ)'² = u'² + u² θ'²`. -/
theorem window_directional_energy {u θ : ℝ → ℝ} {du dθ t : ℝ}
    (hu : HasDerivAt u du t) (hθ : HasDerivAt θ dθ t) :
    (deriv (fun s => u s * Real.cos (θ s)) t)^2 +
      (deriv (fun s => u s * Real.sin (θ s)) t)^2 = du^2 + (u t)^2*dθ^2 := by
  change (deriv (u * (fun s => Real.cos (θ s))) t)^2 + (deriv (u * (fun s => Real.sin (θ s))) t)^2 = _
  rw [(hu.mul hθ.cos).deriv,(hu.mul hθ.sin).deriv]
  linear_combination (du^2+(u t)^2*dθ^2) * Real.sin_sq_add_cos_sq (θ t)

end ThermalCrystals.Crowding
