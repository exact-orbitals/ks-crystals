import ThermalCrystals.Defs

noncomputable section
namespace ThermalCrystals.GridMinimizer

/-- The zeroth-order coefficient of the real ground supersolution in the
normalization of the physical Laplacian. -/
def groundMajorant (v : Cell → ℝ) (e : ℝ) (x : Cell) : ℝ := 2*(max (v x) 0+|e|)

end ThermalCrystals.GridMinimizer
