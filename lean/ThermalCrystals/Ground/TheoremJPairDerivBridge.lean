import ThermalCrystals.Ground.TheoremJPairDerivWords
import ThermalCrystals.Ground.FieldWeightedJetWeights
import ThermalCrystals.Ground.TheoremJTestedEquationStatements

/-!
# (C6-pair) from the Cartesian-derivative bound

`theoremJ_pairDeriv_bounded_of_m6` proves `theoremJ_pairDeriv_bounded_statement` outright from
`supercell_green_partial_physCartesianDeriv_bound`: for every lattice `Λ`, direction
`d'` and multi-index `γ` there is `C_γ`, uniform in `l`, `G` and the representative `g`, with
`|∂_{d'} ∂^γ (S.lift g.value) w| ≤ C_γ / ‖w‖^{|γ| + 2}` for `w ≠ 0` in the `3/4` chart.

* Smoothness: `GreenLocalRepresentative.smooth` makes `S.lift g.value` `C^∞` on the open set
  `greenOffPole S`, which contains every `w ≠ 0` of the `3/4` chart
  (`mem_greenOffPole_of_toCoord_le`).
* For `j = n + 1`, each basis value `D^j F(w)(e ∘ i)` is the word derivative along
  `List.ofFn i` (`iteratedFDeriv_basis_eq_wordDeriv`). That word is a permutation of
  `i 0 :: sortedWord γ`, with `γ` the letter counts of the tail and `|γ| = n`, so its value is the
  M6 partial `∂_{i 0} ∂^γ F(w)` (`wordDeriv_perm`). M6 bounds it by `C(i 0, γ) / ‖w‖^{n + 2}`.
* `norm_le_sum_basis` bounds `‖D^j F(w)‖` by the sum of the `3^j` basis values, so
  `C = ∑_{i : Fin j → Fin 3} C(i 0, γ(i))` works.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ThermalCrystals.Ground
open FieldWeightedJets

open private isOpen_greenOffPole from ThermalCrystals.GreenLocalRepresentative
open private mem_greenOffPole_of_toCoord_le from ThermalCrystals.Ground.FieldWeightedJetWeights

/-- The letter counts of the tail of an index tuple. -/
def tailCount {n : ℕ} (i : Fin (n + 1) → Fin 3) : Fin 3 → ℕ :=
  wordCount (List.ofFn fun k : Fin n => i k.succ)

theorem sum_tailCount {n : ℕ} (i : Fin (n + 1) → Fin 3) : ∑ a, tailCount i a = n := by
  rw [tailCount, sum_wordCount, List.length_ofFn]

/-- The word of an index tuple is a permutation of its head followed by the sorted tail. -/
theorem ofFn_perm_head_sorted {n : ℕ} (i : Fin (n + 1) → Fin 3) :
    (List.ofFn i).Perm (i 0 :: sortedWord (tailCount i)) := by
  rw [List.ofFn_succ]
  exact (perm_sortedWord_wordCount _).cons _

/-- **(C6-pair) from the Cartesian-derivative bound.** -/
theorem theoremJ_pairDeriv_bounded_of_m6 : theoremJ_pairDeriv_bounded_statement := by
  intro Λ j hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  choose Cγ hCγ0 hCγ using fun p : Fin 3 × (Fin 3 → ℕ) =>
    supercell_green_partial_physCartesianDeriv_bound Λ p.1 p.2
  let Cw : (Fin (n + 1) → Fin 3) → ℝ := fun i => Cγ (i 0, tailCount i)
  refine ⟨∑ i, Cw i, Finset.sum_nonneg fun i _ => hCγ0 _, ?_⟩
  intro l hl G hG g w hw0 hcoord
  have hU : IsOpen (greenOffPole (Λ.supercell l hl)) := isOpen_greenOffPole _
  have hw : w ∈ greenOffPole (Λ.supercell l hl) :=
    mem_greenOffPole_of_toCoord_le (Λ.supercell l hl) hw0 hcoord
  have hF : ContDiffOn ℝ ∞ ((Λ.supercell l hl).lift g.value) (greenOffPole (Λ.supercell l hl)) :=
    g.smooth
  have hFw : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) w := hF.contDiffAt (hU.mem_nhds hw)
  refine ⟨hFw.of_le (by exact_mod_cast le_top), ?_⟩
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine (norm_le_sum_basis _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [iteratedFDeriv_basis_eq_wordDeriv hU hF (n + 1) i w hw,
    wordDeriv_perm hU hF (ofFn_perm_head_sorted i) hw,
    ← physPartial_physCartesianDeriv_eq_wordDeriv]
  have h := hCγ (i 0, tailCount i) l hl hG g w hw0 hcoord
  rw [sum_tailCount] at h
  exact h

end ThermalCrystals.Ground
