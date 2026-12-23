module

public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.OneHoleTraceMoments
public import ThermalCrystals.Ground.ColumnLocalEnergies
public import ThermalCrystals.Ground.ColumnTransport

/-! # Second moment of the counts in the normalized trace -/

@[expose] public noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Ground.Transport
open Interacting LocalEnergy FieldWeightedJets SmoothMultiplier

/-- The second moment of the number of spectators in a ball of radius two is bounded in the law of
the normalized trace, uniformly in the supercell, the ensemble, the component and the centre of the
ball. -/
theorem normalizedTrace_count_sq {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (A : ℝ) (L : ℕ), 0 ≤ A ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
      let S := Λ.supercell l hl
      let z := oneHoleMaskedTrace E c Z δ k a
      κ ≤ ‖z‖ → ∀ y : Phys,
        (∫⁻ q, ENNReal.ofReal ((1 + electronCount (torusBall S y 2) q) ^ 2)
          ∂columnLaw S (normalizeColumn z)) ≤ ENNReal.ofReal A := by
  obtain ⟨C, L, hC, hcount⟩ :=
    oneHole_trace_count_moments
      M c ρ_c Z δ hc hδ k 2 (by norm_num) 1
  refine ⟨C / κ ^ 2, L, by positivity, ?_⟩
  intro l hl hL E a S z hfloor y
  let U := torusBall S y 2
  have hraw : (∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) ^ 2)
      ∂jetColumnLaw S z) ≤ ENNReal.ofReal C := by
    have hmeas : Measurable fun q : Fin (spectators M l) → Cell × Fin 2 =>
        (1 + electronCount U q) ^ 2 :=
      ((measurable_electronCount (measurableSet_radialCoreBall S y 2)).const_add 1).pow_const 2
    have hb (q : Fin (spectators M l) → Cell × Fin 2) :
        (1 + electronCount U q) ^ 2 ≤ (1 + (spectators M l : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith [electronCount_nonneg U q])
        (by linarith [electronCount_le_card U q]) 2
    rw [lintegral_jetColumnLaw_eq_ofReal_columnIntegral z hmeas (fun q => sq_nonneg _) hb]
    exact ENNReal.ofReal_le_ofReal (hcount l hl hL E a y)
  have hinv : (‖z‖⁻¹ : ℝ) ^ 2 ≤ (κ ^ 2)⁻¹ := by
    rw [inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hκ) (pow_le_pow_left₀ hκ.le hfloor 2)
  change (∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) ^ 2) ∂jetColumnLaw S
    (normalizeColumn z)) ≤ ENNReal.ofReal (C / κ ^ 2)
  rw [normalizeColumn, jetColumnLaw_smul_real, lintegral_smul_measure, smul_eq_mul]
  refine (mul_le_mul (ENNReal.ofReal_le_ofReal hinv) hraw bot_le bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (κ ^ 2)⁻¹), div_eq_mul_inv, mul_comm]

/-- The same along a ground sequence whose traces are bounded below. -/
theorem normalizedTrace_count_sq_eventually {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (k : ℕ) (G : GroundSequence M) (a : ℕ → Fin (2 * k + 1)) {κ : ℝ} (hκ : 0 < κ)
    (hfloor : ∀ j, κ ≤ ‖oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j)‖) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ j in atTop,
      let S := Λ.supercell (G.size j) (G.size_pos j)
      let w := normalizeColumn (oneHoleMaskedTrace (G.ensemble j) c Z δ k (a j))
      ∀ y : Phys, (∫⁻ q, ENNReal.ofReal ((1 + electronCount (torusBall S y 2) q) ^ 2)
        ∂columnLaw S w) ≤ ENNReal.ofReal A := by
  obtain ⟨A, L, hA, h⟩ := normalizedTrace_count_sq M c hc hδ k hκ
  refine ⟨A, hA, ?_⟩
  filter_upwards [G.size_tendsto.eventually_ge_atTop L] with j hj
  exact h (G.size j) (G.size_pos j) hj (G.ensemble j) (a j) (hfloor j)

end ThermalCrystals.Ground.Transport
