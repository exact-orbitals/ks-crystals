module

public import ThermalCrystals.ExchangeCorrelation
public import ThermalCrystals.NuclearLevelSets
public import ThermalCrystals.PositiveTemperature
public import ThermalCrystals.Ground.GroundState

/-!
# What the potential of a crystal density contains

For every Kato potential of a density limit, at positive temperature or in the ground state, the
exchange-correlation potential is in `L³`, and the measure of the high level sets of the
potential gives the sum of the cubes of the nuclear charges.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals

attribute [local instance] NeutralMotif.fintypeSite

/-- A measure has at most one continuous nonnegative density. -/
private theorem continuous_density_unique {Λ : Lattice} {n d : C(Cell, ℝ)} (hn : ∀ x, 0 ≤ n x)
    (hd : ∀ x, 0 ≤ d x) (h : (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) =
      (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (d x))) : n = d := by
  have ae := (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).1 h
  have ae' : n =ᵐ[μcell] d := by
    have ac : μcell ≪ cellMeasure Λ :=
      Measure.absolutelyContinuous_smul (by simpa using vol_pos Λ)
    filter_upwards [ac.ae_le ae] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (hn x) (hd x)).1 hx
  exact DFunLike.coe_injective ((n.continuous.ae_eq_iff_eq _ d.continuous).1 ae')

/-- **The potential of a crystal density.** Let `V` be the nuclear potential of a crystal for a
periodic Green function `G`. Let `n` be the continuous density of a density limit, at some `β > 0`
or in the ground state, and let the Kato potential `v` represent `n` there, at any chemical
potential or Fermi level. Then the exchange-correlation potential `v + V - G * n` lies in `L³`,
and `t³ |{|v| > t}|` over the primitive cell tends to `(4π/3) ∑ Z³` as `t → ∞`. -/
theorem crystal_potential {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) {ν : Measure Cell} {n : C(Cell, ℝ)}
    (hn : ∀ x, 0 ≤ n x)
    (density : ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)))
    {v : Cell → ℝ} (hv : Kato Λ v)
    (represents : (∃ β μ t, 0 < β ∧ Interacting.IsGibbsLimit M β t ν ∧
        Nonempty (BlochFDRep Λ β μ v n)) ∨
      Ground.IsGroundLimit M ν ∧
        ∃ (μ q : ℝ) (O : Ground.GroundOccupation Λ v μ q), O.density =ᵐ[μcell] n) :
    MemLp (fun x => v x + Interacting.nuclear Λ M G x -
        Interacting.hartree Λ G n x) 3 μcell ∧
      Tendsto (fun t : ℝ => t ^ 3 * (cellMeasure Λ).real {x | t < |v x|}) atTop
        (𝓝 (4 * Real.pi / 3 * ∑ a, M.charge a ^ 3)) := by
  suffices cubic : MemLp (fun x => v x + Interacting.nuclear Λ M G x) 3 μcell from
    ⟨Interacting.exchange_correlation_cubic M hG n cubic,
      Interacting.potential_level_sets M hG cubic⟩
  have shift {w : Cell → ℝ} {c : ℝ} (h : v =ᵐ[μcell] fun x => w x + c)
      (hw : MemLp (fun x => w x + Interacting.nuclear Λ M G x) 3 μcell) :
      MemLp (fun x => v x + Interacting.nuclear Λ M G x) 3 μcell := by
    refine (memLp_congr_ae (h.mono fun x hx => ?_)).2 (hw.add (memLp_const c))
    simp only [Pi.add_apply, hx]
    ring
  rcases represents with ⟨β, μ, t, hβ, hν, rep⟩ | ⟨hν, μ, q, O, hO⟩
  · obtain ⟨d, w, density', ⟨m, hm, floor⟩, -, -, -, -, -, cubic, unique, -⟩ :=
      (Interacting.positive_temperature_representation M hG hβ t).2 ν hν
    obtain rfl := continuous_density_unique hn (fun x => hm.le.trans (floor x))
      (density.symm.trans density')
    exact shift (unique v μ hv rep) cubic
  · obtain ⟨d, w, -, -, density', ⟨m, hm, floor⟩, -, -, -, -, -, cubic, unique, -⟩ :=
      (Ground.ground_state_representation M hG).2 ν hν
    obtain rfl := continuous_density_unique hn (fun x => hm.le.trans (floor x))
      (density.symm.trans density')
    obtain ⟨c, hc⟩ := (unique v μ q O hO).2 hv
    exact shift hc cubic

end ThermalCrystals
