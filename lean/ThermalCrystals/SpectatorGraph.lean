module

public import ThermalCrystals.SpectatorDamping
public import ThermalCrystals.CountConfigurationCutoff

/-!
# The damping and the kinetic operator

The damping maps the H² domain of the kinetic operator into itself, and the commutator is given by
the first and second derivatives of the damping. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Spectator
open SmoothMultiplier RadialCountCutoff
variable {S : Lattice} {n : ℕ}

/-- The product of two cutoffs, with its derivatives. -/
def productProfile (g k : WeightedDerivatives.Profile S) : WeightedDerivatives.Profile S where
  val := g.val*k.val
  d j := g.d j*k.val + g.val*k.d j
  dd j := (g.dd j*k.val+g.d j*k.d j) + (g.d j*k.d j+g.val*k.dd j)
  deriv j x t := ((g.deriv j x t).mul (k.deriv j x t))
  deriv₂ j x t := ((g.deriv₂ j x t).mul (k.deriv j x t)).add ((g.deriv j x t).mul (k.deriv₂ j x t))

/-- The fourth power of a cutoff, with its derivatives. -/
def fourthProfile (g : WeightedDerivatives.Profile S) : WeightedDerivatives.Profile S :=
  productProfile (productProfile g g) (productProfile g g)

private theorem fourth_value (g : WeightedDerivatives.Profile S) (x : Cell) : (fourthProfile g).val x = g.val x ^ 4 := by
  change (g.val x*g.val x)*(g.val x*g.val x) = _
  ring

theorem exp_smooth (ε : ℝ) : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-ε*t) := by fun_prop

/-- The damping `exp(-ε Σ_i g(x_i)⁴)` as a continuous function of the configuration. -/
def periodicDamping (ε : ℝ) (g : WeightedDerivatives.Profile S) : Rep n :=
  mapRep _ (exp_smooth ε).continuous (profileCount (fourthProfile g).val)

/-- The first and second derivatives of the damping. -/
def periodicDampingDerivatives (ε : ℝ) (g : WeightedDerivatives.Profile S) :
    Derivatives S (periodicDamping (n := n) ε g) :=
  scalarJet (profileCountJet (fourthProfile g)) (exp_smooth ε)

/-- The damping maps the H² domain into itself, and `K J ψ = J K ψ + [K, J] ψ`, where the
commutator is given by the derivatives of the damping. -/
theorem sectorDamping_graph (g : WeightedDerivatives.Profile S) {ε : ℝ} (hε : 0 ≤ ε)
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

end ThermalCrystals.Spectator
