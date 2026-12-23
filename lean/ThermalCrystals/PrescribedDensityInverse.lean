module

public import ThermalCrystals.PrescribedDensityReduction
public import ThermalCrystals.Ground.RepresentedPotentialBound

/-! Every positive `H²` density on the primitive cell is represented by a potential in `L²` at
every positive temperature. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
local notation "V" => Lp ℝ 2 μcell
local notation "R" => C(Cell,ℝ)

/-- Every continuous density with a positive lower bound and Laplacian in `L²` is represented at
chemical potential zero by a real potential in `L²`. -/
theorem direct_continuum_inverse (L : Lattice) {β : ℝ} (hβ : 0 < β) (d : R) (g : V)
    (hLap : IsLaplacian L d g) {m : ℝ} (hm : 0 < m) (floor : ∀ x, m ≤ d x) :
    ∃ v : V, Nonempty (BlochFDRep L β 0 v d) := by
  let d₀ := freeDensity L β 0
  have hd₀ : 0 < d₀ := freeDensity_pos L hβ 0
  have box (x : Cell) : m ≤ d x ∧ d x ≤ ‖d‖ := ⟨floor x,(le_abs_self _).trans (d.norm_coe_le_norm x)⟩
  obtain ⟨P,_,bound⟩ := Ground.represented_potential_bound L (M:=max ‖d‖ d₀) (K:=‖g‖) hβ (lt_min hm hd₀)
  refine inverse_of_a_priori_bound L hβ d g hLap (le_max_right P 0) fun s hs v ⟨B⟩ => ?_
  have hs' : ‖s • g‖ ≤ ‖g‖ := by
    rw [norm_smul,Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg g) hs.2
  have h := (bound le_rfl B (ContinuousMap.continuous _) (densityPath_laplacian hLap d₀ s)
    (densityPath_box box hs) (Lp.memLp _) (by
      rw [←ofReal_lpNorm (Lp.memLp _)]
      exact ENNReal.ofReal_le_ofReal hs')).1
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    (h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

end ThermalCrystals.PrescribedDensity
