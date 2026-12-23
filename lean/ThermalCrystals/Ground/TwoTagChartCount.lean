module

public import ThermalCrystals.Ground.TwoTagCount
public import ThermalCrystals.Ground.CountMoment

/-! # The two-tag column on balls of fixed radius

The squared norm of the two-tag column, weighted by a power of the number of the other electrons in
a third ball, is bounded by moments of the count in the three balls. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground
open Interacting

/-- The squared norm of the two-tag column, weighted by a power of the count of the other electrons
in `U` and integrated over `A × B`, is bounded uniformly in the supercell, the state and the centres
when `A`, `B` and `U` lie in balls of fixed radii. The three balls may overlap. -/
theorem GroundCell.twoTag_count_moment {Λ : Lattice} {M : NeutralMotif Λ} (R₁ R₂ R₃ : ℝ) (b : ℕ) :
    ∃ C : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
      (z₁ z₂ z₃ : Phys) {A B U : Set Cell}, MeasurableSet A → MeasurableSet B → MeasurableSet U →
      A ⊆ torusBall (Λ.supercell l hl) z₁ R₁ →
      B ⊆ torusBall (Λ.supercell l hl) z₂ R₂ →
      U ⊆ torusBall (Λ.supercell l hl) z₃ R₃ →
      ∫⁻ xy in A ×ˢ B, ‖twoCountMul (Λ.supercell l hl) (M.q * l ^ 3 - 2) U b (Γ.twoColumn hN xy)‖ₑ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) ≤
        ENNReal.ofReal C := by
  obtain ⟨C₁, h₁, m₁⟩ := ground_count_moment M R₁ (2 * b + 2)
  obtain ⟨C₂, h₂, m₂⟩ := ground_count_moment M R₂ (2 * b + 2)
  obtain ⟨C₃, h₃, m₃⟩ := ground_count_moment M R₃ (2 * b + 2)
  refine ⟨C₁ + C₂ + C₃, fun {l hl} Γ hN z₁ z₂ z₃ {A B U} hA hB hU subA subB subU => ?_⟩
  let S := Λ.supercell l hl
  let n (z : Phys) (R : ℝ) (x : SectorConfig (M.q * l ^ 3)) := 1 + electronCount (torusBall S z R) x
  have meas (z : Phys) (R : ℝ) : Measurable fun x => ENNReal.ofReal (n z R x ^ (2 * b + 2)) :=
    (((measurable_electronCount (measurableSet_radialCoreBall S z R)).const_add 1).pow_const
      _).ennreal_ofReal
  have n0 (z : Phys) (R : ℝ) (x) : 0 ≤ n z R x := by
    linarith [electronCount_nonneg (torusBall S z R) x]
  have point (x : SectorConfig (M.q * l ^ 3)) :
      configCountE A x * configCountE B x * ENNReal.ofReal ((1 + electronCount U x) ^ (2 * b)) ≤
        ENNReal.ofReal (n z₁ R₁ x ^ (2 * b + 2)) + ENNReal.ofReal (n z₂ R₂ x ^ (2 * b + 2)) +
          ENNReal.ofReal (n z₃ R₃ x ^ (2 * b + 2)) := by
    have p0 (z : Phys) (R : ℝ) := pow_nonneg (n0 z R x) (2 * b + 2)
    rw [configCountE_eq_ofReal, configCountE_eq_ofReal, ← ENNReal.ofReal_mul (electronCount_nonneg A x),
      ← ENNReal.ofReal_mul (mul_nonneg (electronCount_nonneg A x) (electronCount_nonneg B x)),
      ← ENNReal.ofReal_add (p0 _ _) (p0 _ _), ← ENNReal.ofReal_add (add_nonneg (p0 _ _) (p0 _ _)) (p0 _ _)]
    apply ENNReal.ofReal_le_ofReal
    let m := max (n z₁ R₁ x) (max (n z₂ R₂ x) (n z₃ R₃ x))
    have m0 : 0 ≤ m := (n0 z₁ R₁ x).trans (le_max_left _ _)
    have a : electronCount A x ≤ m := le_trans
      (by linarith [electronCount_mono subA x] : electronCount A x ≤ n z₁ R₁ x) (le_max_left _ _)
    have b' : electronCount B x ≤ m := le_trans
      (by linarith [electronCount_mono subB x] : electronCount B x ≤ n z₂ R₂ x)
      ((le_max_left _ _).trans (le_max_right _ _))
    have u : 1 + electronCount U x ≤ m := le_trans
      (by linarith [electronCount_mono subU x] : 1 + electronCount U x ≤ n z₃ R₃ x)
      ((le_max_right _ _).trans (le_max_right _ _))
    calc _ ≤ m * m * m ^ (2 * b) :=
          mul_le_mul (mul_le_mul a b' (electronCount_nonneg _ _) m0)
            (pow_le_pow_left₀ (by linarith [electronCount_nonneg U x]) u _)
            (pow_nonneg (by linarith [electronCount_nonneg U x]) _) (mul_nonneg m0 m0)
      _ = m ^ (2 * b + 2) := by ring
      _ ≤ _ := by
          rcases max_choice (n z₁ R₁ x) (max (n z₂ R₂ x) (n z₃ R₃ x)) with h | h
          · rw [show m = _ from h]; linarith [p0 z₂ R₂, p0 z₃ R₃]
          · rcases max_choice (n z₂ R₂ x) (n z₃ R₃ x) with h' | h'
            · rw [show m = _ from h.trans h']; linarith [p0 z₁ R₁, p0 z₃ R₃]
            · rw [show m = _ from h.trans h']; linarith [p0 z₁ R₁, p0 z₂ R₂]
  refine (Γ.twoTag_count_le_law hN hA hB hU b).trans ((lintegral_mono point).trans ?_)
  rw [lintegral_add_left (by exact (meas z₁ R₁).add (meas z₂ R₂)), lintegral_add_left (meas z₁ R₁),
    ENNReal.ofReal_add (add_nonneg h₁ h₂) h₃, ENNReal.ofReal_add h₁ h₂]
  exact add_le_add (add_le_add (m₁ Γ z₁) (m₂ Γ z₂)) (m₃ Γ z₃)

end ThermalCrystals.Ground
