import ThermalCrystals.Ground.TheoremJBSourceGeometry
import ThermalCrystals.Ground.TheoremJInstanceTests
import ThermalCrystals.Ground.TheoremJBSourceFieldSphere
import ThermalCrystals.Ground.TheoremJBSourceCoeff

/-!
# Theorem J (R-inst-B): pair Taylor coefficients

`pairCoeffs P j ι y`: the pair Taylor coefficients `c_{jι}(y) = D^j P_y(0)[e_ι]`.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Nat InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap

section
variable {S : Lattice} {n : ℕ}

/-- The pair Taylor coefficients `c_{jι}(y) = D^j P_y(0)[e_ι]`. -/
def pairCoeffs (P : Phys → Phys → ℝ) (j : ℕ) (ι : Fin j → Fin 3) (y : Phys) : ℝ :=
  iteratedFDeriv ℝ j (P y) 0 (unitVecs ι)

end

end ThermalCrystals.Ground
