import ThermalCrystals.Ground.TwoHoleDifferenceQuotientLimit

/-! Sum the ordered physical kinetic slots at one radius. The
index type is definitionally the one used in the T3 bundle. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "volX" => (volume : Measure Phys)
local notation "Slots" => Unit ⊕ (Fin 3 ⊕ (Fin 3 × Fin 3))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sum one empty slot, three axes and nine ordered pairs. -/
theorem physical_annulus_sum (S : Set Phys) (u : Slots → Lp H 2 volX)
    {A B C : ℝ}
    (base : (∫ x in S, ‖u (.inl ()) x‖^2) ≤ A)
    (first : ∀ i, (∫ x in S, ‖u (.inr (.inl i)) x‖^2) ≤ B)
    (second : ∀ i j, (∫ x in S, ‖u (.inr (.inr (i,j))) x‖^2) ≤ C) :
    (∫⁻ x in S, ENNReal.ofReal (∑ j, ‖u j x‖^2)) ≤ ENNReal.ofReal (A + 3*B + 9*C) := by
  let cost : Slots → ℝ := Sum.elim (fun _ => A) (Sum.elim (fun _ => B) (fun _ => C))
  have bound (j : Slots) : (∫ x in S, ‖u j x‖^2) ≤ cost j := by
    rcases j with ⟨⟩ | i | ⟨i,j⟩
    · exact base
    · exact first i
    · exact second i j
  have hi (j : Slots) : Integrable (fun x => ‖u j x‖^2) (Measure.restrict volX S) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (u j)).aestronglyMeasurable).mp
      (Lp.memLp (u j))).integrableOn
  have hs := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have nn : 0 ≤ᵐ[Measure.restrict volX S] (fun x => ∑ j, ‖u j x‖^2) :=
    ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← ofReal_integral_eq_lintegral_ofReal hs nn, integral_finsetSum _ (fun j _ => hi j)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ j, cost j := Finset.sum_le_sum fun j _ => bound j
    _ = _ := by simp [cost, Fintype.sum_sum_type, Fintype.sum_prod_type] <;> ring

/-- The two x rows are charged once each. All three energy
ceilings have already been chosen uniformly before the cell. -/
theorem physical_annulus_total {a t γ E₀ E₁ E₂ : ℝ} (ht : 0 < t)
    (h₀ : 0 ≤ E₀) (h₁ : 0 ≤ E₁) (h₂ : 0 ≤ E₂) {U D : ℝ≥0∞} :
    let cost := fun E : ℝ => 4*(5:ℝ)^a * E * t^3 * t^(2*γ)
    let row := ENNReal.ofReal (cost E₀ + 3*cost E₁ + 9*cost E₂)
    U ≤ row → D ≤ row →
    U + D ≤ ENNReal.ofReal (8*(5:ℝ)^a * (E₀ + 3*E₁ + 9*E₂) * t^3 * t^(2*γ)) := by
  intro cost row hu hd
  refine (add_le_add hu hd).trans_eq ?_
  have nn : 0 ≤ cost E₀ + 3*cost E₁ + 9*cost E₂ := by unfold cost; positivity
  unfold row
  rw [← ENNReal.ofReal_add nn nn]
  congr 1
  unfold cost
  ring

end ThermalCrystals.Ground.ColumnEngine
