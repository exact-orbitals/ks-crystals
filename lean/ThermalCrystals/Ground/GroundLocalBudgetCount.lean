import ThermalCrystals.Ground.GroundLocalBudgetCover
import ThermalCrystals.Ground.GroundTaggedHessian

/-!
# Local budgets on a ground cell: the count budget

For the ground ensembles of a neutral crystal, with the ground count moment
`GroundCountExpMoment M` as the only analytic premise:

* `ground_count_square`: the expected squared number of electrons in the projected ball of any
  fixed radius about any centre is bounded, uniformly in the supercell size, the ensemble and
  the centre. The moment gives this at one radius; a ball of another radius is covered by
  finitely many balls of the moment radius.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport LocalBudget

variable {Λ : Lattice}

/-- The second moment of the count at the radius of the count moment. -/
private theorem count_square_moment_radius (M : NeutralMotif Λ)
    (moment : GroundCountExpMoment M) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (Γ : GroundCell M l hl) (z : Phys),
        ∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall (Λ.supercell l hl) z r) x ^ 2)
          ∂Γ.configurationLaw ≤ ENNReal.ofReal C := by
  obtain ⟨r, hr, c, hc, D, hD, h⟩ := moment
  have hb : 0 < c / 2 := by positivity
  have hden : 0 < 1 - Real.exp (-c / 2) := by
    have hlt : Real.exp (-c / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  let Cm : ℝ := (Nat.factorial 2 : ℝ) * Real.exp (2 * (c / 2)) / (c / 2) ^ 2
  have hCm : 0 ≤ Cm := by positivity
  refine ⟨r, hr, Cm * (D / (1 - Real.exp (-c / 2))), by positivity, fun l hl Γ z => ?_⟩
  let S := Λ.supercell l hl
  let N := M.q * l ^ 3
  let small := taggedCount (N := N) (radialCoreBall S z r)
  have hsm : Measurable small := measurable_taggedCount (measurableSet_radialCoreBall S z r)
  have hE : (∫ x, Real.exp (c / 2 * small x ^ (5 / 4 : ℝ)) ∂Γ.configurationLaw) ≤
      D / (1 - Real.exp (-c / 2)) := (h (l := l) (hl := hl) Γ z).2
  have hG : Integrable (fun x => Real.exp (c / 2 * small x ^ (5 / 4 : ℝ)))
      Γ.configurationLaw := by
    apply Integrable.of_bound (C := Real.exp (c / 2 * (N : ℝ) ^ (5 / 4 : ℝ)))
    · exact (Real.measurable_exp.comp ((hsm.pow_const _).const_mul _)).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      gcongr
      · exact taggedCount_nonneg _ x
      · exact taggedCount_le_card _ x
  calc
    (∫⁻ x, ENNReal.ofReal (small x ^ 2) ∂Γ.configurationLaw) ≤
        ∫⁻ x, ENNReal.ofReal (Cm * Real.exp (c / 2 * small x ^ (5 / 4 : ℝ)))
          ∂Γ.configurationLaw := by
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      have hn : 0 ≤ small x := taggedCount_nonneg _ x
      exact (pow_le_pow_left₀ hn (by linarith) 2).trans (pow_le_exp_rpow 2 hb hn)
    _ = ENNReal.ofReal (∫ x, Cm * Real.exp (c / 2 * small x ^ (5 / 4 : ℝ))
          ∂Γ.configurationLaw) :=
      (ofReal_integral_eq_lintegral_ofReal (hG.const_mul Cm)
        (ae_of_all _ fun x => mul_nonneg hCm (Real.exp_pos _).le)).symm
    _ ≤ ENNReal.ofReal (Cm * (D / (1 - Real.exp (-c / 2)))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hE hCm

/-- **Uniform second moment of the local count.** For every radius `ρ` the expected squared
number of electrons in the projected ball of radius `ρ` is bounded by a constant independent
of the supercell size, the ground ensemble and the centre. -/
theorem ground_count_square (M : NeutralMotif Λ) (moment : GroundCountExpMoment M) (ρ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (Γ : GroundCell M l hl) (z : Phys),
      ∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall (Λ.supercell l hl) z ρ) x ^ 2)
        ∂Γ.configurationLaw ≤ ENNReal.ofReal C := by
  obtain ⟨r, hr, C₀, hC₀, h₀⟩ := count_square_moment_radius M moment
  have hh : 0 < r / 2 := by positivity
  let m := ⌈ρ / (r / 2)⌉₊
  let K : ℝ := Fintype.card (Fin 3 → Fin (2 * m + 1))
  have hK : 0 ≤ K := Nat.cast_nonneg _
  refine ⟨K * (K * C₀), by positivity, fun l hl Γ z => ?_⟩
  let S := Λ.supercell l hl
  let U (j : Fin 3 → Fin (2 * m + 1)) : Set Cell :=
    radialCoreBall S (z + budgetGrid (r / 2) m j) r
  have cover : radialCoreBall S z ρ ⊆ ⋃ j, U j := by
    have hc := radialCoreBall_subset_grid S z ρ hh
    rwa [show 2 * (r / 2) = r by ring] at hc
  have point (x : SectorConfig (M.q * l ^ 3)) :
      taggedCount (radialCoreBall S z ρ) x ^ 2 ≤ K * ∑ j, taggedCount (U j) x ^ 2 := by
    have h1 := (taggedCount_mono cover x).trans (taggedCount_iUnion_le U x)
    have h2 := pow_le_pow_left₀ (taggedCount_nonneg _ x) h1 2
    have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j => taggedCount (U j) x)
    rw [Finset.card_univ] at h3
    exact h2.trans h3
  calc
    (∫⁻ x, ENNReal.ofReal (taggedCount (radialCoreBall S z ρ) x ^ 2) ∂Γ.configurationLaw) ≤
        ∫⁻ x, ENNReal.ofReal (K * ∑ j, taggedCount (U j) x ^ 2) ∂Γ.configurationLaw :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (point x)
    _ ≤ ENNReal.ofReal (K * (K * C₀)) :=
      lintegral_ofReal_mul_sum_le _ hK (fun j x => taggedCount (U j) x ^ 2)
        (fun j => (measurable_taggedCount (measurableSet_radialCoreBall _ _ _)).pow_const 2)
        (fun j x => sq_nonneg _) (fun j => h₀ l hl Γ _)

end ThermalCrystals.Ground
