module

public import ThermalCrystals.LocalizedSlaterSector

/-! Tensor product of a spatial function with the normalized symmetric spin function that has the
same number of up spins as a given configuration. -/

@[expose] public noncomputable section
open MeasureTheory Finset
namespace ThermalCrystals.Interacting
variable {n : ℕ}

/-- The number of up spins. -/
def upCount (s : Fin n → Fin 2) := (univ.filter fun i => s i = 0).card

/-- The spin configurations with the same number of up spins as `old`. -/
def sameUpCount (old : Fin n → Fin 2) : Finset (Fin n → Fin 2) :=
  univ.filter fun s => upCount s = upCount old

/-- The normalized symmetric spin function with the same number of up spins as `old`. -/
def symmetricSpin (old s : Fin n → Fin 2) : ℝ :=
  if s ∈ sameUpCount old then (Real.sqrt (sameUpCount old).card)⁻¹ else 0

theorem symmetricSpin_normalized (old : Fin n → Fin 2) :
    ∑ s, (symmetricSpin old s)^2 = 1 := by
  have pos : 0 < (sameUpCount old).card := card_pos.mpr ⟨old,by simp [sameUpCount]⟩
  have nonzero : ((sameUpCount old).card:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  simp only [symmetricSpin,ite_pow,zero_pow (by decide : 2≠0),
    Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),mul_inv_cancel₀ nonzero]

private theorem upCount_perm (s : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    upCount (s ∘ σ) = upCount s := by
  simp only [upCount,card_filter,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if s i = 0 then (1:ℕ) else 0)

/-- The product of the spatial function `f` with this spin function. -/
def fixedSpinTrial (old : Fin n → Fin 2) (f : (Fin n → Cell) → ℝ)
    (z : SectorConfig n) : ℝ :=
  symmetricSpin old (fun i => (z i).2) * f (fun i => (z i).1)

/-- The product vanishes on configurations with a different number of up spins. -/
theorem fixedSpinTrial_sector (old : Fin n → Fin 2) (f : (Fin n → Cell) → ℝ)
    (z : SectorConfig n) (ne : upSpinCount z ≠ (univ.filter (fun i => old i=0)).card) :
    fixedSpinTrial old f z = 0 := by
  have bad : upCount (fun i => (z i).2) ≠ upCount old := ne
  simp [fixedSpinTrial,symmetricSpin,sameUpCount,bad]

/-- For a determinant `f` the product is antisymmetric. -/
theorem fixedSpinTrial_antisymmetric (old : Fin n → Fin 2) (u : Fin n → Cell → ℝ)
    (σ : Equiv.Perm (Fin n)) (z : SectorConfig n) :
    fixedSpinTrial old (boxSlater u) (z ∘ σ) =
      ((Equiv.Perm.sign σ : ℤ):ℝ) * fixedSpinTrial old (boxSlater u) z := by
  let s := fun i => (z i).2
  let x := fun i => (z i).1
  have hs : symmetricSpin old (s ∘ σ) = symmetricSpin old s := by
    simp [symmetricSpin,sameUpCount,upCount_perm]
  change symmetricSpin old (s ∘ σ) * boxSlater u (x ∘ σ) = _ * (symmetricSpin old s * boxSlater u x)
  rw [hs,boxSlater_permute]
  ring

end ThermalCrystals.Interacting
