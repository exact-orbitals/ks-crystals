module

public import ThermalCrystals.Ground.CartesianDerivativeWords
public import ThermalCrystals.Ground.CountWeights
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-!
# Bounds of the derivatives of the periodic Green function

For every order `j ≥ 1` there is a constant, uniform in the size `l` of the supercell, such that
the `j`-th derivative of the periodic Green function at a point `w ≠ 0` of the cube of side `3/4`
of the supercell about the origin is at most `C / ‖w‖^{j+1}`. The operator norm of the derivative
is at most the sum of its values on the basis vectors, and these values are the partial
derivatives in Cartesian coordinates.
-/

@[expose] public noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace ThermalCrystals.Ground
open FieldWeightedJets


/-- The number of occurrences of each letter in the tail of an index tuple. -/
def tailCount {n : ℕ} (i : Fin (n + 1) → Fin 3) : Fin 3 → ℕ :=
  wordCount (List.ofFn fun k : Fin n => i k.succ)

theorem sum_tailCount {n : ℕ} (i : Fin (n + 1) → Fin 3) : ∑ a, tailCount i a = n := by
  rw [tailCount, sum_wordCount, List.length_ofFn]

/-- The word of an index tuple is a permutation of its head followed by the sorted tail. -/
theorem ofFn_perm_head_sorted {n : ℕ} (i : Fin (n + 1) → Fin 3) :
    (List.ofFn i).Perm (i 0 :: sortedWord (tailCount i)) := by
  rw [List.ofFn_succ]
  exact (perm_sortedWord_wordCount _).cons _

/-- **Derivatives of the periodic Green function.** For every order `j ≥ 1`, uniformly in the size
of the supercell, the `j`-th derivative of the lifted periodic Green function at a nonzero point
`w` with reduced coordinates at most `3/4` in absolute value is at most `C / ‖w‖^{j+1}`. -/
theorem greenDeriv_bounded :
  ∀ (Λ : Lattice) (j : ℕ), 1 ≤ j → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) (w : Phys), w ≠ 0 →
          (∀ i : Fin 3, |toCoord (Λ.supercell l hl) w i| ≤ 3 / 4) →
            ContDiffAt ℝ j ((Λ.supercell l hl).lift g.value) w ∧
            ‖iteratedFDeriv ℝ j ((Λ.supercell l hl).lift g.value) w‖ ≤ C / ‖w‖ ^ (j + 1) := by
  intro Λ j hj
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  choose Cγ hCγ0 hCγ using fun p : Fin 3 × (Fin 3 → ℕ) =>
    supercell_green_partial_iteratedPartial_bound Λ p.1 p.2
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
    ← partialDeriv_iteratedPartial_eq_wordDeriv]
  have h := hCγ (i 0, tailCount i) l hl hG g w hw0 hcoord
  rw [sum_tailCount] at h
  exact h

end ThermalCrystals.Ground
