import ThermalCrystals.Ground.LocalGateSupport

/-! Nested spectator cutoffs and a common physical propagation distance. -/
noncomputable section
set_option autoImplicit false
namespace ThermalCrystals.Ground.LocalGate
open PhysicalBoundary GateKinetic
variable {S : Lattice} {n : ℕ} {g : Rep n}

open Set
open scoped ContDiff

private def innerStep (x : ℝ) := Real.smoothTransition (8*x-6)

private theorem innerSmooth : ContDiff ℝ ∞ innerStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The final gate turns on strictly above 3/4 and equals one from 7/8 on. -/
def terminal (g : Rep n) : Rep n :=
  ⟨fun q => innerStep (g q),innerSmooth.continuous.comp g.continuous⟩

def terminalFirst (G : FirstDerivatives S g) : FirstDerivatives S (terminal g) where
  d i k := ⟨fun q => deriv innerStep (g q)*G.d i k q,
    ((innerSmooth.continuous_deriv (by simp)).comp g.continuous).mul (G.d i k).continuous⟩
  first i k q t := ((innerSmooth.differentiable (by simp) _).hasDerivAt).comp t (G.first i k q t)

theorem terminal_one {q : SectorConfig n} (h : g q = 1) : terminal g q = 1 := by
  change Real.smoothTransition (8*g q-6) = 1
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem terminal_source {q : SectorConfig n} (h : terminal g q ≠ 0) : 3/4 ≤ g q := by
  by_contra! small
  apply h
  change Real.smoothTransition (8*g q-6) = 0
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

end ThermalCrystals.Ground.LocalGate
