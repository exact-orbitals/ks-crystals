import ThermalCrystals.Ground.TaggedColumn

/-!
# The graph equation on the tagged column

The physical eigen equation of every weighted ground level, read with the tag split off:
for almost every tag position `x` in the supercell, the slice `ψ_k((x, ·), ·)` of the level
satisfies `(Kψ_k)((x,σ),q) + V((x,σ),q) ψ_k((x,σ),q) = E₀ ψ_k((x,σ),q)` for almost every tag spin
and spectator configuration, with the common ground energy `E₀` of the ensemble. Here `K` is
the physical Fourier kinetic operator `sectorKinOp` and `V` the conducting-Ewald Coulomb energy
of the actual `GibbsCell` eigensystem. This is the slice form of the tagged equation; its kinetic operator still acts
on all electrons, and the tag/spectator split of `K` is in `TagKinetic.lean`.
-/

noncomputable section

open MeasureTheory Set Function Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

namespace GroundCell

/-- The ground energy of the ensemble: the level of a weighted eigenvector. -/
def groundEnergy (E : GroundCell M l hl) : ℝ :=
  E.cell.levels.energy (Classical.choose E.exists_weighted)

/-- Every weighted level sits at the ground energy. -/
theorem energy_eq_groundEnergy (E : GroundCell M l hl) {k : ℕ} (hk : E.weight k ≠ 0) :
    E.cell.levels.energy k = E.groundEnergy :=
  le_antisymm (E.ground k hk _) (E.ground _ (Classical.choose_spec E.exists_weighted) k)

theorem groundEnergy_le (E : GroundCell M l hl) (m : ℕ) :
    E.groundEnergy ≤ E.cell.levels.energy m :=
  E.ground _ (Classical.choose_spec E.exists_weighted) m

/-- **Slice graph equation.** For a weighted level `k`, for almost every tag position `x`, the
eigen equation holds for almost every tag spin and spectator configuration, at the common
ground energy. -/
theorem graph_slice (E : GroundCell M l hl) {k : ℕ} (hk : E.weight k ≠ 0) :
    ∀ᵐ x ∂cellMeasure (Λ.supercell l hl),
      ∀ᵐ z ∂(Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))),
        sectorKinOp _ (E.cell.ψ k) (E.cell.graph k)
            (tagJoin (particles_succ M hl) ((x, z.1), z.2)) +
          (coulomb M l hl E.cell.green (tagJoin (particles_succ M hl) ((x, z.1), z.2)) : ℂ) *
            E.cell.ψ k (tagJoin (particles_succ M hl) ((x, z.1), z.2)) =
          (E.groundEnergy : ℂ) * E.cell.ψ k (tagJoin (particles_succ M hl) ((x, z.1), z.2)) := by
  let P : (Fin (M.q * l ^ 3) → Cell × Fin 2) → Prop := fun c =>
    sectorKinOp _ (E.cell.ψ k) (E.cell.graph k) c +
        (coulomb M l hl E.cell.green c : ℂ) * E.cell.ψ k c = (E.groundEnergy : ℂ) * E.cell.ψ k c
  have heig : ∀ᵐ c ∂fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3), P c := by
    have h := E.cell.eigen k
    rw [E.energy_eq_groundEnergy hk] at h
    exact h
  have h₁ : ∀ᵐ w ∂((spaceSpinMeasure (Λ.supercell l hl)).prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))), P (tagJoin (particles_succ M hl) w) :=
    (measurePreserving_tagJoin (Λ.supercell l hl) (particles_succ M hl)).quasiMeasurePreserving.ae heig
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Cell) (β := Fin 2) (γ := Fin (spectators M l) → Cell × Fin 2)).symm
      ((cellMeasure (Λ.supercell l hl)).prod (Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))))
      (((cellMeasure (Λ.supercell l hl)).prod Measure.count).prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l))) :=
    MeasurePreserving.symm _ (measurePreserving_prodAssoc (cellMeasure (Λ.supercell l hl)) Measure.count
      (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)))
  have h₂ : ∀ᵐ p ∂((cellMeasure (Λ.supercell l hl)).prod (Measure.count.prod (fermionConfigMeasure (Λ.supercell l hl) (spectators M l)))),
      P (tagJoin (particles_succ M hl) ((p.1, p.2.1), p.2.2)) := by
    have h := hassoc.quasiMeasurePreserving.ae h₁
    filter_upwards [h] with p hp
    exact hp
  exact Measure.ae_ae_of_ae_prod h₂

end GroundCell

end ThermalCrystals.Ground
