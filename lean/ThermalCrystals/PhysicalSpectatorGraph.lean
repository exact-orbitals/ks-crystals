import ThermalCrystals.PhysicalSpectatorDamping
import ThermalCrystals.SharedCountConfigurationGate

/-! # The spectator damping in the physical Fourier Hamiltonian graph

The physical multiplier previously defined on labelled spin configurations has
a continuous representative obtained from the smooth one-body cutoff. Its
first and second physical derivatives give the exact graph-domain kinetic
correction, including periodic cell seams, for every H² spectator ket.
-/

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.PhysicalSpectator
open GateKinetic RadialCountGate
variable {S : Lattice} {n : ℕ}

private def productProfile (g k : WardPilot.Profile S) : WardPilot.Profile S where
  val := g.val*k.val
  d j := g.d j*k.val + g.val*k.d j
  dd j := (g.dd j*k.val+g.d j*k.d j) + (g.d j*k.d j+g.val*k.dd j)
  deriv j x t := ((g.deriv j x t).mul (k.deriv j x t))
  deriv₂ j x t := ((g.deriv₂ j x t).mul (k.deriv j x t)).add ((g.deriv j x t).mul (k.deriv₂ j x t))

private def fourthProfile (g : WardPilot.Profile S) : WardPilot.Profile S :=
  productProfile (productProfile g g) (productProfile g g)

private theorem fourth_value (g : WardPilot.Profile S) (x : Cell) : (fourthProfile g).val x = g.val x ^ 4 := by
  change (g.val x*g.val x)*(g.val x*g.val x) = _
  ring

private theorem exp_smooth (ε : ℝ) : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-ε*t) := by fun_prop

/-- Continuous representative of the exponential of the fourth-power profile
count on the physical cell. -/
def periodicDamping (ε : ℝ) (g : WardPilot.Profile S) : Rep n :=
  mapRep _ (exp_smooth ε).continuous (profileCount (fourthProfile g).val)

def periodicDampingDerivatives (ε : ℝ) (g : WardPilot.Profile S) :
    Derivatives S (periodicDamping (n := n) ε g) :=
  scalarJet (profileCountJet (fourthProfile g)) (exp_smooth ε)

/-- The domain assertion and the kinetic identity refer to the concrete
Hilbert-space operator used between annihilation and creation. -/
theorem sectorDamping_graph (g : WardPilot.Profile S) {ε : ℝ} (hε : 0 ≤ ε)
    {h : Phys → ℝ} (hh : Measurable h) {pos : Cell → Phys} (hp : Measurable pos)
    (profile : ∀ x, g.val x = h (pos x)) (ψ : FermionSpace S n) (hψ : sectorMemH2 S ψ.val) :
    let Jψ := (sectorDamping S n hε hh hp ψ).val
    ∃ d : sectorMemH2 S Jψ, sectorKinOp S Jψ d =
      mult S (periodicDamping ε g) (sectorKinOp S ψ.val hψ) +
        correction S (periodicDampingDerivatives ε g) ψ.val := by
  intro Jψ
  have eqn : Jψ = mult S (periodicDamping ε g) ψ.val := by
    apply Lp.ext
    filter_upwards [sectorDamping_ae S hε hh hp ψ, mult_ae S (periodicDamping ε g) ψ.val] with q hj hm
    apply hj.trans
    rw [hm]
    have same : periodicDamping ε g q = spectatorWeight ε h (fun i => pos (q i).1) := by
      change Real.exp (-ε * profileCount (fourthProfile g).val q) = _
      simp only [profileCount_value, fourth_value, profile, spectatorWeight]
    rw [same]
  rw [eqn]
  exact graph_mult S (periodicDampingDerivatives ε g) ψ.val hψ

end ThermalCrystals.PhysicalSpectator
