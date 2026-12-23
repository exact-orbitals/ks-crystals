module

public import ThermalCrystals.PrimitiveMotifNuclearBounds
public import ThermalCrystals.GibbsTrialCoulomb
public import Mathlib.Analysis.Convolution

/-!
# The exchange and correlation part of the potential

The periodic Hartree potential of a continuous density is continuous and bounded. Subtracting it from
`v + V`, where `V` is the nuclear attraction, leaves the exchange-correlation potential, which
is cubic whenever `v + V` is.
-/

open MeasureTheory Set Filter
open scoped ENNReal Convolution

@[expose] public noncomputable section
namespace ThermalCrystals.Interacting

/-- **The Hartree potential.** The integral that defines the Hartree potential of a continuous
density converges at every point, and the potential is continuous and bounded. -/
theorem hartree_continuous {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (n : C(Cell, ℝ)) :
    (∀ x, Integrable (fun y => G (x - y) * n y) (cellMeasure Λ)) ∧
      Continuous (hartree Λ G n) ∧ ∃ C, ∀ x, |hartree Λ G n x| ≤ C := by
  have cont : Continuous (hartree Λ G n) := by
    have bound : BddAbove (range fun x => ‖n x‖) :=
      ⟨‖n‖, by rintro _ ⟨x, rfl⟩; exact n.norm_coe_le_norm x⟩
    have h := bound.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
      hG.1 n.continuous
    have eqn : hartree Λ G n =
        fun x => Λ.vol * (G ⋆[ContinuousLinearMap.mul ℝ ℝ, μcell] n) x := by
      funext x
      rw [hartree, cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,
        smul_eq_mul, convolution_eq_swap]
      rfl
    rw [eqn]
    exact h.const_mul _
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  exact ⟨fun x => ((memLp_one_iff_integrable.2 (hG.1.comp_sub_left x)).integrable_mul (q := ∞)
    (n.continuous.memLp_of_hasCompactSupport (.of_compactSpace _))).smul_measure
      ENNReal.ofReal_ne_top, cont, C, fun x => hC x (mem_univ x)⟩

/-- **Exchange and correlation.** If `v + V ∈ L³`, where `V` is the nuclear potential, then
`v + V - G * n ∈ L³` for every continuous density `n`. -/
theorem exchange_correlation_cubic {Λ : Lattice} (M : NeutralMotif Λ) {G : Cell → ℝ}
    (hG : IsPeriodicGreen Λ G) (n : C(Cell, ℝ)) {v : Cell → ℝ}
    (hv : MemLp (fun x => v x + nuclear Λ M G x) 3 μcell) :
    MemLp (fun x => v x + nuclear Λ M G x - hartree Λ G n x) 3 μcell :=
  hv.sub ((hartree_continuous hG n).2.1.memLp_of_hasCompactSupport (.of_compactSpace _))

end ThermalCrystals.Interacting
