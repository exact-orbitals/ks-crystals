module

public import ThermalCrystals.PositiveTemperature

/-!
# One lower bound for all density limits at positive temperature

At fixed `β > 0` the lower bound of the density depends on the crystal and on `β`, and not on
the density limit.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section
namespace ThermalCrystals.Interacting

/-- **No zeros at positive temperature.** For every neutral crystal and `β > 0` there is one
`m > 0` such that every density limit at `β`, with free or fixed numbers of electrons of each spin,
has a continuous density that is at least `m` everywhere. -/
theorem uniform_density_floor {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    ∃ m > (0 : ℝ), ∀ t (ν : Measure Cell), IsGibbsLimit M β t ν →
      ∃ n : C(Cell, ℝ), ν = (cellMeasure Λ).withDensity (fun x => ENNReal.ofReal (n x)) ∧
        ∀ x, m ≤ n x := by
  have q : (0:ℝ) < M.q := Nat.cast_pos.mpr M.q_pos
  obtain ⟨m, hm, floor⟩ := spin_density_floor M hβ Finset.univ (half_pos q)
  refine ⟨m, hm, fun t ν hν => ?_⟩
  obtain ⟨G, hG, -⟩ := periodicGreen_exists Λ
  obtain ⟨n, -, rep, ⟨c, hc, pos⟩, -⟩ := hν.regular_density hβ hG
  exact ⟨n, rep, floor t ν (isSpinGibbsLimit_univ.2 hν)
    ((half_lt_self q).trans_eq (mass_of_gibbsLimit hν).symm) n (fun x => hc.le.trans (pos x)) rep⟩

end ThermalCrystals.Interacting
