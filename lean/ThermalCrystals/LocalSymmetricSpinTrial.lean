import ThermalCrystals.LocalizedSlaterSector

/-! # Fixed-spin lift of a spatial correlated preparation -/
noncomputable section
open MeasureTheory Finset
namespace ThermalCrystals.PhysicalBoundary
variable {n : ℕ}

private def nUp (s : Fin n → Fin 2) := (univ.filter fun i => s i = 0).card

private def words (old : Fin n → Fin 2) : Finset (Fin n → Fin 2) :=
  univ.filter fun s => nUp s = nUp old

/-- A normalized symmetric spin vector in the spin sector of the measured
interior configuration. This uses only its number of up spins. -/
def symmetricSpin (old s : Fin n → Fin 2) : ℝ :=
  if s ∈ words old then (Real.sqrt (words old).card)⁻¹ else 0

theorem symmetricSpin_normalized (old : Fin n → Fin 2) :
    ∑ s, (symmetricSpin old s)^2 = 1 := by
  have pos : 0 < (words old).card := card_pos.mpr ⟨old,by simp [words]⟩
  have nonzero : ((words old).card:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [symmetricSpin,ite_pow,zero_pow (by decide : 2≠0),
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),mul_inv_cancel₀ nonzero]

private theorem nUp_perm (s : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    nUp (s ∘ σ) = nUp s := by
  simp only [nUp,card_filter,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if s i = 0 then (1:ℕ) else 0)

/-- Tensoring the entire spatial determinant with the symmetric spin vector
preserves its off-diagonal spatial kernel after the finite spin trace. -/
def fixedSpinTrial (old : Fin n → Fin 2) (f : (Fin n → Cell) → ℝ)
    (z : SectorConfig n) : ℝ :=
  symmetricSpin old (fun i => (z i).2) * f (fun i => (z i).1)

theorem fixedSpinTrial_sector (old : Fin n → Fin 2) (f : (Fin n → Cell) → ℝ)
    (z : SectorConfig n) (ne : upSpinCount z ≠ (univ.filter (fun i => old i=0)).card) :
    fixedSpinTrial old f z = 0 := by
  have bad : nUp (fun i => (z i).2) ≠ nUp old := ne
  simp [fixedSpinTrial,symmetricSpin,words,bad]

theorem fixedSpinTrial_antisymmetric (old : Fin n → Fin 2) (u : Fin n → Cell → ℝ)
    (σ : Equiv.Perm (Fin n)) (z : SectorConfig n) :
    fixedSpinTrial old (boxSlater u) (z ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ):ℝ) * fixedSpinTrial old (boxSlater u) z := by
  let s := fun i => (z i).2
  let x := fun i => (z i).1
  have hs : symmetricSpin old (s ∘ σ) = symmetricSpin old s := by
    simp [symmetricSpin,words,nUp_perm]
  change symmetricSpin old (s ∘ σ) * boxSlater u (x ∘ σ) = _ * (symmetricSpin old s * boxSlater u x)
  rw [hs,boxSlater_permute]
  ring

end ThermalCrystals.PhysicalBoundary
