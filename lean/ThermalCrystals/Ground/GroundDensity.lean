module

public import ThermalCrystals.Ground.DensityFloor
public import ThermalCrystals.Ground.OrbitalFamily
public import ThermalCrystals.SpinDensityRegularity

/-!
# The continuous density of a ground state

All levels with nonzero weight in a ground state on a supercell have the lowest energy, and `exp
(-E_n)` is summable, so only finitely many weights are nonzero. The second derivatives of the
state per primitive cell are therefore finite, and the density has a continuous representative
with a Laplacian in `L²`. A ground sequence is hence determined by its states.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

/-- Only finitely many levels have nonzero weight in a ground state: they all have the lowest
energy, and `exp (-β E_n)` is summable. -/
theorem weight_support_finite (E : GroundCell M l hl) : {n | E.weight n ≠ 0}.Finite := by
  obtain ⟨n₀, h₀⟩ := E.exists_weighted
  let f := fun n => Real.exp (-E.cell.levels.β * E.cell.levels.energy n)
  let c := f n₀
  have hc : 0 < c := Real.exp_pos _
  have ev := E.cell.levels.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  apply (Filter.eventually_cofinite.mp ev).subset
  intro n hn
  simp only [Set.mem_ofPred_eq, not_lt]
  have e : E.cell.levels.energy n = E.cell.levels.energy n₀ :=
    le_antisymm (E.ground n hn n₀) (E.ground n₀ h₀ n)
  simp only [f, c, e, le_refl]

/-- The second derivatives of a ground state per primitive cell are summable over the levels. -/
theorem tagHessianCost_summable (E : GroundCell M l hl) : Summable E.toStateMixture.tagHessianCost := by
  classical
  apply summable_of_ne_finset_zero (s := E.weight_support_finite.toFinset)
  intro n hn
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
  simp [StateMixture.tagHessianCost, hn]

/-- A continuous function that agrees almost everywhere with the density per primitive cell is the
density of the state. -/
theorem isDensity_of_ae_eq (E : GroundCell M l hl) {D : Cell → ℝ} (hD : Continuous D)
    (h : E.toStateMixture.primitiveDensity =ᵐ[μcell] D) : E.IsDensity D := by
  have hmax : (fun x => max (D x) 0) =ᵐ[μcell] D := by
    filter_upwards [h] with x hx
    rw [← hx]
    exact max_eq_left (E.toStateMixture.primitiveDensity_nonneg x)
  have heq := (Continuous.ae_eq_iff_eq μcell (hD.max continuous_const) hD).1 hmax
  have nonneg (x : Cell) : 0 ≤ D x := by
    have := congrFun heq x
    rw [← this]; exact le_max_right _ _
  refine ⟨hD, nonneg, ?_⟩
  rw [E.toStateMixture.primitiveDensity_represents, cellMeasure, withDensity_smul_measure, physDensityMeasure]
  have hv : (fun x => ENNReal.ofReal (Λ.vol * D x)) =
      ENNReal.ofReal Λ.vol • fun x => ENNReal.ofReal (D x) := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul]; exact ENNReal.ofReal_mul (vol_pos Λ).le
  rw [hv, withDensity_smul _ (hD.measurable.ennreal_ofReal)]
  congr 1
  exact withDensity_congr_ae (h.mono fun x hx => by simp only [hx])

end GroundCell

/-- **The density of a ground state.** If the second derivatives per primitive cell are at most
`H`, then the state has a continuous density that is bounded by `U` and has a Laplacian bounded by
`K` in `L²`. The constants depend only on the crystal and on `H`. -/
theorem ground_density_of_hessian (M : NeutralMotif Λ) (H : ℝ) :
    ∃ U K : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl),
      (∑' t, E.toStateMixture.tagHessianCost t) ≤ H →
      ∃ u : Cell → ℝ, E.IsDensity u ∧ (∀ x, |u x| ≤ U) ∧
        ∃ g, IsLaplacian Λ u g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal K := by
  obtain ⟨U, K, reg⟩ := spin_density_of_intensive_hessian Λ M H
  refine ⟨U, K, fun E h => ?_⟩
  obtain ⟨D, g, hD, hU, lap, hg, hK⟩ := reg E.toStateMixture Finset.univ E.tagHessianCost_summable h
  rw [E.toStateMixture.spinDensity_univ] at hD lap
  exact ⟨D, E.isDensity_of_ae_eq D.continuous hD, hU, g, isLaplacian_congr_ae hD .rfl lap,
    (ofReal_lpNorm hg).symm.trans_le (ENNReal.ofReal_le_ofReal hK)⟩

namespace GroundCell

/-- **Every ground state has a continuous density.** -/
theorem exists_isDensity (E : GroundCell M l hl) : ∃ u : Cell → ℝ, E.IsDensity u :=
  let ⟨_, _, h⟩ := ground_density_of_hessian M (∑' t, E.toStateMixture.tagHessianCost t)
  let ⟨u, hu, _⟩ := h E le_rfl
  ⟨u, hu⟩

/-- The continuous density of a ground state. -/
def density (E : GroundCell M l hl) : Cell → ℝ := Classical.choose E.exists_isDensity

theorem isDensity_density (E : GroundCell M l hl) : E.IsDensity E.density :=
  Classical.choose_spec E.exists_isDensity

end GroundCell

/-- The ground sequence of given states, with their continuous densities. -/
def GroundSequence.ofCells (size : ℕ → ℕ) (size_pos : ∀ j, 1 ≤ size j)
    (size_tendsto : Tendsto size atTop atTop) (ensemble : ∀ j, GroundCell M (size j) (size_pos j)) :
    GroundSequence M where
  size := size
  size_pos := size_pos
  size_tendsto := size_tendsto
  ensemble := ensemble
  density j := (ensemble j).density
  isDensity j := (ensemble j).isDensity_density

end ThermalCrystals.Ground
