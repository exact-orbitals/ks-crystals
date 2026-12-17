import ThermalCrystals.Ground.CrossRadiusPairBound
import ThermalCrystals.Ground.CrossRadiusMaskSelection

/-!
# Fixed-`j` integration of the cross-radius derivative bound

For one member `j`, the pairing bound (a) integrated over `[r, s]` bounds `‖U_a(r) - U_a(s)‖²` and
`|H_j(s) - H_j(r)|` by `4 C Ā (∫_r^s e_j/t + e_j(s) + s)` (times `2m+1` for the summed `H_j`).
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace ThermalCrystals.Ground

variable {Λ : Lattice}

/-- The fixed-`j` integrated bounds. -/
theorem crossRadius_fixedj {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) (ρ K : ℝ)
    (m : ℕ) (η : ℝ → ℝ) (j : ℕ) {Ca r₀a Ā r s : ℝ} (hCa : 0 ≤ Ca) (hr : 0 < r) (hrs : r < s)
    (hsr₀ : s ≤ r₀a)
    (hform : ∀ (b d : Fin (2 * m + 1)) (r s : ℝ), 0 < r → r ≤ s → s ≤ r₀a → ∀ D : G.ColumnHilbert,
      HasDerivAt (fun t => G.crossRadiusU c m η j b t) D r →
        ‖inner ℂ (G.crossRadiusU c m η j d s) (r • D)‖ ≤
          Ca * Real.sqrt (G.crossRadiusA c m j r * G.crossRadiusA c m j s) *
            (Real.sqrt (r / s) *
              Real.sqrt (G.crossRadiusEnergy c ρ K j r * G.crossRadiusEnergy c ρ K j s) + r))
    (hderiv : ∀ (a : Fin (2 * m + 1)) (t : ℝ), t ∈ Icc r s →
      ∃ D, HasDerivAt (fun t => G.crossRadiusU c m η j a t) D t)
    (hA : ∀ t ∈ Icc r s, 0 ≤ G.crossRadiusA c m j t ∧ G.crossRadiusA c m j t ≤ Ā)
    (he : ∀ t ∈ Icc r s, 0 ≤ G.crossRadiusEnergy c ρ K j t)
    (hint : IntervalIntegrable (fun t => G.crossRadiusEnergy c ρ K j t / t) volume r s) :
    (∀ a : Fin (2 * m + 1), ‖G.crossRadiusU c m η j a r - G.crossRadiusU c m η j a s‖ ^ 2 ≤
      4 * Ca * Ā * ((∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) +
        G.crossRadiusEnergy c ρ K j s + s)) ∧
    |G.crossRadiusH c m η j s - G.crossRadiusH c m η j r| ≤ (2 * m + 1) *
      (4 * Ca * Ā * ((∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) +
        G.crossRadiusEnergy c ρ K j s + s)) := by
  have comp : ∀ a : Fin (2 * m + 1),
      |‖G.crossRadiusU c m η j a s‖ ^ 2 - ‖G.crossRadiusU c m η j a r‖ ^ 2| ≤
        4 * Ca * Ā * ((∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) +
          G.crossRadiusEnergy c ρ K j s + s) ∧
      ‖G.crossRadiusU c m η j a r - G.crossRadiusU c m η j a s‖ ^ 2 ≤
        4 * Ca * Ā * ((∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) +
          G.crossRadiusEnergy c ρ K j s + s) := by
    intro a
    choose! U' hU' using hderiv a
    refine pair_bound_of_pairing (U := fun t => G.crossRadiusU c m η j a t) (U' := U')
      (A := fun t => G.crossRadiusA c m j t) (e := fun t => G.crossRadiusEnergy c ρ K j t)
      hr hrs hU' hA he hCa hint ?_ ?_
    · intro t ht
      exact hform a a t t (hr.trans_le ht.1) le_rfl (ht.2.trans hsr₀) (U' t) (hU' t ht)
    · intro t ht
      exact hform a a t s (hr.trans_le ht.1) ht.2 hsr₀ (U' t) (hU' t ht)
  refine ⟨fun a => (comp a).2, ?_⟩
  unfold GroundSequence.crossRadiusH
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a, |‖G.crossRadiusU c m η j a s‖ ^ 2 - ‖G.crossRadiusU c m η j a r‖ ^ 2|
      ≤ ∑ _a : Fin (2 * m + 1), 4 * Ca * Ā * ((∫ t in r..s, G.crossRadiusEnergy c ρ K j t / t) +
          G.crossRadiusEnergy c ρ K j s + s) := Finset.sum_le_sum fun a _ => (comp a).1
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      simp [nsmul_eq_mul]
