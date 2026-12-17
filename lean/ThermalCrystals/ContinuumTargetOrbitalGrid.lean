import ThermalCrystals.ContinuumTargetOrbitalEquation
import ThermalCrystals.ContinuumTargetSpectralGrid

/-! The physical grid samples of one fixed continuum forward state satisfy
the same product equation, with the original common potential on every mesh. -/
noncomputable section
open MeasureTheory
namespace ThermalCrystals.ContinuumTarget
local notation "R" => C(Cell,ℝ)
local notation "V" => Lp ℝ 2 μcell

private theorem gridField_pair {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (L : Lattice) {G : ℕ} (hG : 0 < G)
    (f : BZ → X) (g : BZ → Y) :
    physicalGridField L G (fun k => (f k,g k)) = (physicalGridField L G f,physicalGridField L G g) := by
  unfold physicalGridField zoneGridAverage
  simp only [dite_eq_left hG,←prod_mk_sum]
  rfl

private theorem mode_grid_mean {L : Lattice} {v : V} (n : Fin 3 → ℤ) {G : ℕ} (hG : 0 < G)
    {r e : BZ → R} {τ : BZ → V} (vanish : ∀ k, orbitalMode L v n (r k,e k,τ k) = 0) :
    orbitalMode L v n (physicalGridField L G r,physicalGridField L G e,physicalGridField L G τ) = 0 := by
  let F k := (r k,e k,τ k)
  have triple : physicalGridField L G F =
      (physicalGridField L G r, physicalGridField L G e, physicalGridField L G τ) :=
    (gridField_pair L hG r (fun k => (e k,τ k))).trans
      (congrArg (physicalGridField L G r, ·) (gridField_pair L hG e τ))
  let T := orbitalMode L v n
  change T _ = 0
  rw [←triple,physicalGridField,zoneGridAverage_pos hG,map_smul,map_smul,map_sum]
  have z (j : Fin 3 → Fin G) : T (F ⟨gridPoint G j, gridPoint_mem_BZ hG j⟩) = 0 :=
    vanish _
  rw [Finset.sum_eq_zero (fun j _ => z j),smul_zero,smul_zero]

/-- The sampled Laplacian is given by the same closed linear function of
the three sampled fields, for every positive mesh size and every input v. -/
theorem selected_grid_laplacian (L : Lattice) {β : ℝ} (hβ : 0 < β) (μ : ℝ)
    {G : ℕ} (hG : 0 < G) (v : V) :
    IsLaplacian L (selectedGridFields L hβ μ G v).1
      (orbitalLaplacianCLM v (selectedGridFields L hβ μ G v)) :=
  isLaplacian_of_orbitalModes L v _ _ _ fun n =>
    mode_grid_mean n hG fun k => fibre_orbitalMode hβ (forwardBasis L hβ μ v k) n

end ThermalCrystals.ContinuumTarget
