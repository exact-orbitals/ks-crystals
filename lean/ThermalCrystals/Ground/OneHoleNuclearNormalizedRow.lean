import ThermalCrystals.Ground.OneHoleNuclearRowSum
import ThermalCrystals.Ground.OneHoleNuclearOccupationShell

/-! # Exchange the physical occupation sum with a finite set of modes -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary PhysicalSpectator TaggedHessian Transport

private theorem annihilator_pos {S : Lattice} {n : ℕ} (f : Lp ℂ 2 (spaceSpinMeasure S))
    (u : SpaceSpinL2 S n) : 0 ≤ annihilatorSquare S f u := by
  cases n <;> rw [annihilatorSquare] <;> positivity

/-- The sole factor S.vol comes from occupation on the physical shell.
The two spin sums have different roles and both are retained. -/
theorem oneHoleNuclear_normalized_row {S : Lattice} {n m : ℕ} (hn : n = m+1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (y : Phys) (fit : ChartFits S (2*r₀))
    (χ : C(Cell,ℝ)) (j : ℕ) (z : ColumnSpace S n)
    (hf : ∀ r σ, columnSlice z r σ ∈ FermionSpace S n) (I : Finset (Fin 3 → ℤ)) :
    let θ := (oneHoleNuclear_original_profile S hr₀ y fit).val
    let g := oneHoleNuclear_selectedModes S hn hr₀ y (oneHoleNuclear_shellColumn χ 0 j z)
    let v := fun r σ => physicalShell S n χ j ⟨columnSlice z r σ,hf r σ⟩
    ENNReal.ofReal (S.vol * ∑ i ∈ I, (S.kin 0 i)^2 * ‖g i‖^2) =
      oneHoleNuclear_rows (fun r σ => ENNReal.ofReal
        (∑ p ∈ (Finset.univ : Finset (Fin 2)) ×ˢ I, (S.kin 0 p.2)^2 *
          annihilatorSquare S (cutoffPlaneWave S θ p.1 p.2) (v r σ).val)) := by
  intro θ g v
  let X (r : ℕ) (σ s : Fin 2) (i : Fin 3 → ℤ) :=
    (S.kin 0 i)^2 * annihilatorSquare S (cutoffPlaneWave S θ s i) (v r σ).val
  have nn (r σ s i) : 0 ≤ X r σ s i := mul_nonneg (sq_nonneg _) (annihilator_pos _ _)
  have occ (i : Fin 3 → ℤ) :
      HasSum (fun r => ∑ σ, ∑ s, X r σ s i) (S.vol * ((S.kin 0 i)^2 * ‖g i‖^2)) := by
    rw [mul_left_comm]
    refine ((oneHoleNuclear_shell_occupation hn hr₀ y fit χ j z hf i).mul_left
      ((S.kin 0 i)^2)).congr_fun fun r => ?_
    simp only [Finset.mul_sum,X,θ,v]
  have hs : HasSum (fun r => ∑ σ, ∑ s, ∑ i ∈ I, X r σ s i)
      (S.vol * ∑ i ∈ I, (S.kin 0 i)^2 * ‖g i‖^2) := by
    rw [Finset.mul_sum]
    refine (hasSum_sum (s := I) fun i _ => occ i).congr_fun fun r => ?_
    rw [Finset.sum_comm (s := I)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have nn' (r σ) : 0 ≤ ∑ s, ∑ i ∈ I, X r σ s i :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => nn r σ s i
  rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg
    (fun r => Finset.sum_nonneg fun σ _ => nn' r σ) hs.summable]
  unfold oneHoleNuclear_rows
  refine tsum_congr fun r => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun σ _ => nn' r σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact congrArg ENNReal.ofReal
    (Finset.sum_product' (Finset.univ : Finset (Fin 2)) I (X r σ)).symm

end ThermalCrystals.Ground
