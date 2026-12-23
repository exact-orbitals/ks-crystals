module

public import ThermalCrystals.Ground.NucleiInBall
public import ThermalCrystals.Ground.OrientationMean
public import ThermalCrystals.Ground.AveragedRotationContact

/-! # Contact kernels summed over the nuclei of a ball -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport


/-- The periodized sum of contact kernels at `x` equals the finite sum over the nuclei of a ball,
since the kernel vanishes at the other nuclei. -/
theorem nuclearContactKernels_eq_nucleiBall {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ)
    (hl : 1 ≤ l) {s r : ℝ} (hs : 0 ≤ s) (c x : Phys) (hx : ‖x - c‖ + s ≤ r) :
    nuclearContactKernels M l hl s x =
      ∑ p ∈ nucleiBall M c r, M.charge p.1 * rotationContactKernel s (x - crystalNucleus M p) := by
  classical
  let := M.fintypeSite
  let e : ((Fin 3 → Fin l) × (Fin 3 → ℤ)) ≃ (Fin 3 → ℤ) :=
    Equiv.ofBijective (fun p i => ((p.1 i : ℕ) : ℤ) - (l : ℤ) * p.2 i)
      ⟨pc_split_injective l hl, fun n => by
        obtain ⟨j, m, he⟩ := exists_supercell_split hl n
        exact ⟨(j, m), he⟩⟩
  let f := fun p : (_ : M.Site) × (Fin 3 → ℤ) =>
    M.charge p.1 * rotationContactKernel s (x - crystalNucleus M p)
  have hz (p : (_ : M.Site) × (Fin 3 → ℤ)) (hp : p ∉ nucleiBall M c r) : f p = 0 := by
    have hfar : r < ‖crystalNucleus M p - c‖ := lt_of_not_ge (fun h => hp (mem_nucleiBall.mpr h))
    have htriangle := norm_sub_le_norm_sub_add_norm_sub (crystalNucleus M p) x c
    rw [norm_sub_rev (crystalNucleus M p) x] at htriangle
    have hdist : s ≤ ‖x - crystalNucleus M p‖ := by linarith
    rcases hs.eq_or_lt with h | h
    · simp [f, rotationContactKernel, ← h]
    · simp [f, rotationContactKernel, h.ne', contactKernel_eq_zero h hdist]
  have hsum : Summable f := summable_of_ne_finset_zero hz
  have hrep (σ : M.Site) :
      (∑ j : Fin 3 → Fin l,
        M.charge σ * greenPeriodize (Λ.supercell l hl) (rotationContactKernel s)
          (reducePosition (Λ.supercell l hl) x - nucleusCell M l hl j σ)) =
        ∑' n : Fin 3 → ℤ, f ⟨σ, n⟩ := by
    have hσ : Summable (fun n => f ⟨σ, n⟩) := hsum.sigma_factor σ
    have he : Summable (fun p : (Fin 3 → Fin l) × (Fin 3 → ℤ) => f ⟨σ, e p⟩) :=
      e.summable_iff.mpr hσ
    calc
      _ = ∑ j : Fin 3 → Fin l, ∑' m : Fin 3 → ℤ, f ⟨σ, e (j, m)⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        change M.charge σ * greenPeriodize (Λ.supercell l hl) (rotationContactKernel s)
          (greenProjection (Λ.supercell l hl) x - nucleusCell M l hl j σ) = _
        rw [greenPeriodize_sub_nucleusCell, ← tsum_mul_left]; rfl
      _ = ∑' p : (Fin 3 → Fin l) × (Fin 3 → ℤ), f ⟨σ, e p⟩ := by
        rw [he.tsum_prod, tsum_fintype]
      _ = _ := e.tsum_eq (fun n : Fin 3 → ℤ => f ⟨σ, n⟩)
  unfold nuclearContactKernels
  rw [Finset.sum_comm]
  simp_rw [hrep]
  calc
    _ = ∑' σ : M.Site, ∑' n : Fin 3 → ℤ, f ⟨σ, n⟩ := (tsum_fintype _).symm
    _ = ∑' p, f p := hsum.tsum_sigma.symm
    _ = _ := tsum_eq_sum hz

end ThermalCrystals.Ground.AveragedRotation
