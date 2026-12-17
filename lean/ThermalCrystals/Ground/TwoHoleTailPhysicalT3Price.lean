import ThermalCrystals.Ground.TwoHoleTailPhysicalT3Trace
import ThermalCrystals.Ground.GenericAngularWeight

noncomputable section

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

/-- The price uses the maxima preceding the cell in
physical_retained_uniform. -/
def physicalT3Price (k : ℕ) (ε Eroot Emax Cmax : ℝ) : ℝ :=
  8*(5:ℝ)^(angularExponent k ε) * (Eroot + 3*Emax + 9*(5*(5*(Cmax+1)+1)))

theorem physical_t3_price_trace (m₀ : ℕ) (ζ : ℝ) {s ε Eroot Emax Cmax : ℝ}
    (hs : 0 < s) (he : ε < 1/4)
    (h₀ : 0 ≤ Eroot) (h₁ : 0 ≤ Emax) (hc : 0 ≤ Cmax) :
    ∃ A ≥ (0:ℝ), PhysicalT3Trace ζ s (physicalT3Price (m₀+1) ε Eroot Emax Cmax)
      (((m₀+1:ℕ):ℝ)-ε) A := by
  apply physical_t3_trace _ _ _ _ hs
  · unfold physicalT3Price
    positivity
  · push_cast
    linarith only [he, Nat.cast_nonneg (α := ℝ) m₀]

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
