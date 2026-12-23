module

public import ThermalCrystals.Ground.TaggedColumn

/-!
# Kinetic symbol of a tagged mode

The many-body Fourier kinetic symbol separates into the tagged one-body term and the sum over
spectators. `tagJoinTuple` uses exactly the index map of `tagJoin`, for values in an arbitrary
type; specializing it to Fourier labels gives the symbol of a joined mode.
-/

@[expose] public noncomputable section

namespace ThermalCrystals.Ground

/-- Join a tagged value and its spectators using the same indices as `tagJoin`. -/
def tagJoinTuple {N n : ℕ} {α : Type*} (hN : N = n + 1) (tag : α)
    (spectators : Fin n → α) : Fin N → α :=
  fun i => (Fin.cons tag spectators : Fin (n + 1) → α) (Fin.cast hN i)

@[simp] theorem tagJoinTuple_tagIndex {N n : ℕ} {α : Type*} (hN : N = n + 1)
    (tag : α) (spectators : Fin n → α) :
    tagJoinTuple hN tag spectators (tagIndex hN) = tag := by
  simp [tagJoinTuple, tagIndex]

/-- Split a kinetic symbol into one tagged term and the spectator sum. -/
theorem sectorSymbol_split (S : Lattice) {N : ℕ} (m : SectorFreq N) (tag : Fin N) :
    sectorSymbol S m = S.kin 0 (m tag) +
      ∑ i ∈ Finset.univ.erase tag, S.kin 0 (m i) := by
  classical
  exact (Finset.add_sum_erase Finset.univ (fun i => S.kin 0 (m i))
    (Finset.mem_univ tag)).symm

/-- The kinetic split at the tagged electron used by the ground column. -/
theorem sectorSymbol_split_tagIndex (S : Lattice) {N n : ℕ} (hN : N = n + 1)
    (m : SectorFreq N) :
    sectorSymbol S m = S.kin 0 (m (tagIndex hN)) +
      ∑ i ∈ Finset.univ.erase (tagIndex hN), S.kin 0 (m i) :=
  sectorSymbol_split S m (tagIndex hN)

/-- The symbol of a joined Fourier mode is the tag symbol plus the spectator symbol. -/
theorem sectorSymbol_tagJoinTuple (S : Lattice) {N n : ℕ} (hN : N = n + 1)
    (k : Fin 3 → ℤ) (q : SectorFreq n) :
    sectorSymbol S (tagJoinTuple hN k q) = S.kin 0 k + sectorSymbol S q := by
  subst N
  simp [sectorSymbol, tagJoinTuple, Fin.sum_univ_succ]

end ThermalCrystals.Ground
