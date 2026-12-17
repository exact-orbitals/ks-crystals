import ThermalCrystals.Ground.SignedTransport
import ThermalCrystals.Ground.EmptyShellClearance

/-!
# The nuclei of a ball form one finite set

`Transport.ballNuclearSum M c r f` is a `tsum` over all crystal nuclei. For the closing step the
sum must run over one finite set `s`, independent of the supercell size. `nucleiBall M c r` is
that set, and `ballNuclearSum_eq_sum_nucleiBall` rewrites the `tsum`.
-/

noncomputable section

open Set

namespace ThermalCrystals.Ground

open PhysicalBoundary

variable {Λ : Lattice}

/-- The crystal nuclei within distance `r` of `c` form a finite set. -/
theorem finite_nucleiBall (M : NeutralMotif Λ) (c : Phys) (r : ℝ) :
    {p : (_ : M.Site) × (Fin 3 → ℤ) | ‖crystalNucleus M p - c‖ ≤ r}.Finite := by
  classical
  let _ := M.fintypeSite
  have near (s : M.Site) :
      {v : Fin 3 → ℤ | ‖crystalNucleus M ⟨s, v⟩ - c‖ ≤ r}.Finite := by
    refine (translates_finite Λ (toCoord Λ (M.site s - c)) r).subset fun v hv => ?_
    simp only [mem_ofPred_eq] at hv ⊢
    rw [show ∀ x y : Fin 3 → ℝ, fromCoord Λ (x + y) = fromCoord Λ x + fromCoord Λ y from
      fun x y => by simp only [fromCoord, Matrix.mulVec_add]; rfl, fromCoord_toCoord]
    convert hv using 2
    simp only [crystalNucleus]
    abel
  refine (Set.finite_iUnion fun s => (near s).image (Sigma.mk s)).subset fun p hp => ?_
  obtain ⟨s, v⟩ := p
  exact Set.mem_iUnion.mpr ⟨s, v, hp, rfl⟩

/-- The finite set of crystal nuclei within distance `r` of `c`. -/
def nucleiBall (M : NeutralMotif Λ) (c : Phys) (r : ℝ) :
    Finset ((_ : M.Site) × (Fin 3 → ℤ)) :=
  (finite_nucleiBall M c r).toFinset

theorem mem_nucleiBall {M : NeutralMotif Λ} {c : Phys} {r : ℝ}
    {p : (_ : M.Site) × (Fin 3 → ℤ)} :
    p ∈ nucleiBall M c r ↔ ‖crystalNucleus M p - c‖ ≤ r :=
  Set.Finite.mem_toFinset _

/-- `ballNuclearSum` as a finite sum over `nucleiBall`. -/
theorem ballNuclearSum_eq_sum_nucleiBall (M : NeutralMotif Λ) (c : Phys) (r : ℝ)
    (f : Phys → ℝ) :
    Transport.ballNuclearSum M c r f =
      ∑ p ∈ nucleiBall M c r, M.charge p.1 * f (crystalNucleus M p) := by
  classical
  rw [Transport.ballNuclearSum, tsum_eq_sum (s := nucleiBall M c r)
      (fun p hp => ite_eq_right (by rwa [mem_nucleiBall] at hp))]
  exact Finset.sum_congr rfl fun p hp => ite_eq_left (mem_nucleiBall.mp hp)

end ThermalCrystals.Ground
