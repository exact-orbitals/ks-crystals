import ThermalCrystals.Ground.OneHoleChartCountMass
import ThermalCrystals.Ground.OneHoleJetFieldStatements
import ThermalCrystals.Ground.TheoremJTagMultCentre

/-! # The count-only specialization and the pure-field reduction of Lemma W -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

/-- The pure field moments, at twice the requested maximum power, suffice for the
unchanged mixed moment. All smooth count powers are supplied independently. -/
theorem oneHole_chart_weighted_mass_of_pure_field
    (pure :
      ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
        OneHoleCentre M c ρ_c Z → 0 < δ → ∀ A : ℕ,
        ∃ (r_obs ρ : ℝ) (η : NeutralSmear), 0 < r_obs ∧ GreenSmear ρ η.profile ∧
          ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ ∧
          ∀ (a : ℕ), a ≤ A → ∀ R : ℝ, ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
            ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
              let S := Λ.supercell l hl
              let n := spectators M l
              let b_mask := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
              (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
                ENNReal.ofReal (E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * a)) *
                ENNReal.ofReal (‖b_mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n) ≤
                ENNReal.ofReal C) : oneHole_chart_weighted_mass_statement := by
  intro Λ M c ρ_c Z δ hc hδ A
  obtain ⟨r_obs, ρ, η, hr, hη, hg, hfield⟩ := pure M c ρ_c Z δ hc hδ (2*A)
  refine ⟨r_obs, ρ, η, hr, hη, hg, ?_⟩
  intro a b ha R
  obtain ⟨C_f, L, hCf, pf⟩ := hfield (2*a) (by omega) R
  obtain ⟨C_s, hCs, ps⟩ := oneHole_chart_count_mass_le M R (2*b)
  refine ⟨C_f+C_s, L, by positivity, ?_⟩
  intro l hl hL E S n mask
  let f (p : ColumnIndex n) := E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2*a)
  let s (p : ColumnIndex n) := oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2*b)
  have hs : Measurable s := by
    unfold s oneHoleCountFn twoHoleCountMajorant
    refine ((Finset.measurable_fun_sum Finset.univ fun i _ => ?_).const_add 1).pow_const _
    have m : Measurable (fun p : ColumnIndex n => (p.2.2 i).1) := measurable_fst.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have k := (continuous_twoHoleCountKernel l (cellPoint S c)).measurable.comp m
    exact k.add k
  refine (oneHole_chart_mixed_mass_le_squares E c (δ/(l:ℝ)) R f s hs).trans ?_
  rw [ENNReal.ofReal_add hCf hCs]
  apply add_le_add
  · have hp : ∀ p : ColumnIndex n, f p ^ 2 =
        E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2*(2*a)) := by
      intro p
      dsimp only [f]
      rw [← pow_mul, show 2*a*2 = 2*(2*a) by omega]
    simpa only [hp] using pf l hl hL E
  · have hp : ∀ p : ColumnIndex n, s p ^ 2 =
        twoHoleCountMajorant l (cellPoint S c) (cellPoint S c)
          (fun i => (p.2.2 i).1) ^ (2*(2*b)) := by
      intro p
      dsimp only [s, oneHoleCountFn]
      rw [← pow_mul, show 2*b*2 = 2*(2*b) by omega]
    simpa only [hp] using ps E c (δ/(l:ℝ))

end ThermalCrystals.Ground
