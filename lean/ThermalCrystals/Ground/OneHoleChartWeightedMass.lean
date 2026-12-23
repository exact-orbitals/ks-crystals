module

public import ThermalCrystals.Ground.OneHoleCenteredFieldComparison
public import ThermalCrystals.Ground.OneHoleChartCountMass
public import ThermalCrystals.Ground.OneHoleEvenMomentChartPatch
public import ThermalCrystals.Ground.TagIncrementCentre

/-! # The weighted moments of the one-tag column

The field at the centre is bounded by the field of a neutral patch, whose moments are uniform in the
supercell. The moments of the count are bounded separately, and the Cauchy–Schwarz inequality joins
the two. -/

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport

/-- The moments of the field alone. The observation ball and the smearing lie inside the hole of the
mask of width `δ`. -/
private theorem oneHole_chart_field_moments {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (r_obs ρ : ℝ) (η : NeutralSmear), 0 < r_obs ∧ GreenSmear ρ η.profile ∧
      ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ ∧
      ∀ (a : ℕ) (R : ℝ), ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl),
          let S := Λ.supercell l hl
          let n := spectators M l
          let b_mask := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
          (∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
            ENNReal.ofReal (E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * a)) *
            ENNReal.ofReal (‖b_mask (E.chartColumn c x) p‖ ^ 2) ∂columnMeasure S n) ≤
            ENNReal.ofReal C := by
  obtain ⟨η, δ_sm, ρ, b, _, hη, hsm, hsep, hρsm, hb, _, _, _, hfit, _, _⟩ :=
    oneHole_ground_patch_energy_first_moment M hδ (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨D, hD, hcmp⟩ := oneHole_centered_field_sq_le_neutral_patch M η hη hsm hsep hρsm b
  refine ⟨b, ρ, η, hb, hη, hfit, ?_⟩
  intro a R
  obtain ⟨C, hC, L, hchart⟩ := oneHole_even_independent_chart a M η hη hsm hsep hρsm b R
  refine ⟨D ^ a * C, L, mul_nonneg (pow_nonneg hD _) hC, ?_⟩
  intro l hl hL E S n mask
  let W (p : ColumnIndex n) : ℝ := 1 + CubePartition.fieldEnergy (closedBall 0 b)
    (fullSmearChart E.cell η (tagJoin (particles_succ M hl) ((reducePosition S c, p.2.1), p.2.2))
      (toCoord S c))
  have power (p : ColumnIndex n) :
      ENNReal.ofReal (E.oneHoleFieldFn η c b (fun i => (p.2.2 i).1) ^ (2 * a)) ≤
        ENNReal.ofReal (D ^ a) * ENNReal.ofReal (W p ^ a) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hD a), ← mul_pow, pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg _) (hcmp l hl E c p) a)
  calc
    _ ≤ ∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
        ENNReal.ofReal (D ^ a) * (ENNReal.ofReal (W p ^ a) *
        ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2)) ∂columnMeasure S n := by
      refine lintegral_mono fun x => lintegral_mono fun p => ?_
      rw [← mul_assoc]
      exact mul_le_mul' (power p) le_rfl
    _ ≤ _ := by
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [ENNReal.ofReal_mul (pow_nonneg hD a)]
      exact mul_le_mul' le_rfl (hchart l hl hL E c c (δ / (l : ℝ)))

/-- **The weighted moments of the one-tag column** are bounded for an observation ball and a
smearing that lie inside the hole of the mask of width `δ`. -/
theorem oneHole_chart_moments {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r_obs ρ : ℝ) (η : NeutralSmear), 0 < r_obs ∧ GreenSmear ρ η.profile ∧
      ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ ∧ oneHoleChartMoments M c δ r_obs η := by
  obtain ⟨r_obs, ρ, η, hr, hη, hg, hfield⟩ := oneHole_chart_field_moments M c hδ
  refine ⟨r_obs, ρ, η, hr, hη, hg, ?_⟩
  intro a b R
  obtain ⟨C_f, L, hCf, pf⟩ := hfield (2*a) R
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
    have k := (continuous_twoHoleCountKernel l (reducePosition S c)).measurable.comp m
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
        twoHoleCountMajorant l (reducePosition S c) (reducePosition S c)
          (fun i => (p.2.2 i).1) ^ (2*(2*b)) := by
      intro p
      dsimp only [s, oneHoleCountFn]
      rw [← pow_mul, show 2*b*2 = 2*(2*b) by omega]
    simpa only [hp] using ps E c (δ/(l:ℝ))

end ThermalCrystals.Ground
