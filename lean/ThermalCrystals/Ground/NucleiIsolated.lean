module

public import ThermalCrystals.CountCalibratedNuclearField

/-!
# The nuclei of a crystal are isolated

Every point `c` has a ball that contains no nucleus other than possibly `c`.
-/

@[expose] public noncomputable section
open Set Metric
namespace ThermalCrystals.Ground
open Interacting

/-- Finitely many positive numbers have a positive lower bound. -/
private theorem finite_floor {ι : Type*} (K : Finset ι) (d : ι → ℝ)
    (pos : ∀ i ∈ K, 0 < d i) : ∃ a > (0 : ℝ), a ≤ 1 ∧ ∀ i ∈ K, a ≤ d i := by
  classical
  by_cases ne : K.Nonempty
  · obtain ⟨i, hi, least⟩ := K.exists_min_image d ne
    exact ⟨min 1 (d i), lt_min one_pos (pos i hi), min_le_left _ _,
      fun j hj => (min_le_right _ _).trans (least j hj)⟩
  · exact ⟨1, one_pos, le_rfl, fun j hj => (ne ⟨j, hj⟩).elim⟩

/-- For every point `c` there is `a > 0` such that every nucleus is at `c` or at distance at least
`a` from `c`. -/
theorem exists_crystalNucleus_clearance {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) :
    ∃ a > (0 : ℝ), ∀ p, crystalNucleus M p = c ∨ a ≤ ‖c - crystalNucleus M p‖ := by
  classical
  let _ := M.fintypeSite
  have near (s : M.Site) :
      {v : Fin 3 → ℤ | ‖crystalNucleus M ⟨s, v⟩ - c‖ ≤ 1}.Finite := by
    refine (translates_finite Λ (toCoord Λ (M.site s - c)) 1).subset fun v hv => ?_
    simp only [mem_ofPred_eq] at hv ⊢
    rw [show ∀ x y : Fin 3 → ℝ, fromCoord Λ (x + y) = fromCoord Λ x + fromCoord Λ y from
      fun x y => by simp only [fromCoord, Matrix.mulVec_add]; rfl, fromCoord_toCoord]
    convert hv using 2
    simp only [crystalNucleus]
    abel
  let I := Finset.univ.sigma fun s : M.Site => (near s).toFinset
  let J := I.filter fun p => crystalNucleus M p ≠ c
  obtain ⟨a, ha, small, lower⟩ := finite_floor J (fun p => ‖crystalNucleus M p - c‖)
    (fun p hp => norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2))
  refine ⟨a, ha, ?_⟩
  rintro ⟨s, v⟩
  by_cases eq : crystalNucleus M ⟨s, v⟩ = c
  · exact Or.inl eq
  right
  rw [norm_sub_rev]
  by_cases d : ‖crystalNucleus M ⟨s, v⟩ - c‖ ≤ 1
  · apply lower
    exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
      ⟨Finset.mem_univ s, (near s).mem_toFinset.mpr d⟩, eq⟩
  · exact small.trans (le_of_not_ge d)

end ThermalCrystals.Ground
