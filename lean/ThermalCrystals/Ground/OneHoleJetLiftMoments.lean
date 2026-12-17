import ThermalCrystals.Ground.OneHoleJetLiftHalf
import ThermalCrystals.Ground.OneHoleJetLiftMass
import ThermalCrystals.Ground.OneHoleChartWeightedMass
import ThermalCrystals.PhysicalSmearChoice

/-! # Payment of the half-width mask in the lifted one-hole equation

The auxiliary neutral patch uses a small admissible smear, with both its
centre and its observation radius prescribed. Only its restored field on
the exterior is transported. The multiplier and lifted column keep the
original observation data.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity

/-- The chart and mask widths are arbitrary in the physical comparison.
In particular the observation radius need not come from an existential
choice of data in the weighted chart mass statement. -/
theorem oneHole_lift_small_smear_moments {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) (width r_obs : ℝ) (η : NeutralSmear) {ρ s : ℝ}
    (hη : GreenSmear ρ η.profile) (hs : 0 < s)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * s < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (hρs : 2 * ρ ≤ s) (A : ℕ) : oneHoleChartMoments M c width r_obs η A := by
  obtain ⟨D, hD, cmp⟩ := oneHole_centered_field_sq_le_neutral_patch M η hη hs hsep hρs r_obs
  intro a b _ R
  obtain ⟨C, hC, L, chart⟩ := oneHole_even_independent_chart (2*a) M η hη hs hsep hρs r_obs R
  obtain ⟨B, hB, count⟩ := oneHole_chart_count_mass_le M R (2*b)
  have pos := pow_nonneg hD (2*a)
  refine ⟨D ^ (2*a) * C + B, L, add_nonneg (mul_nonneg pos hC) hB, ?_⟩
  intro l hl hL E S n mask
  let f (p : ColumnIndex n) := E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2*a)
  let u (p : ColumnIndex n) := oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2*b)
  have meas : Measurable u := by
    unfold u oneHoleCountFn twoHoleCountMajorant
    refine ((Finset.measurable_fun_sum Finset.univ fun i _ => ?_).const_add 1).pow_const _
    have m : Measurable (fun p : ColumnIndex n => (p.2.2 i).1) := measurable_fst.comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have k := (continuous_twoHoleCountKernel l (cellPoint S c)).measurable.comp m
    exact k.add k
  refine (oneHole_chart_mixed_mass_le_squares E c (width / (l : ℝ)) R f u meas).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg pos hC) hB]
  apply add_le_add
  · let W (p : ColumnIndex n) := 1 + WardShell.fieldEnergy (closedBall 0 r_obs)
      (fullSmearChart E.cell η (tagJoin (particles_succ M hl) ((cellPoint S c, p.2.1), p.2.2))
        (toCoord S c))
    have power (p : ColumnIndex n) : ENNReal.ofReal (f p ^ 2) ≤
        ENNReal.ofReal (D ^ (2*a)) * ENNReal.ofReal (W p ^ (2*a)) := by
      dsimp only [f]
      rw [← ENNReal.ofReal_mul pos, ← mul_pow, ← pow_mul, mul_comm (2*a) 2, pow_mul]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg _) (cmp l hl E c p) (2*a))
    calc
      _ ≤ ∫⁻ x in ball (0 : Phys) R, ∫⁻ p,
          ENNReal.ofReal (D ^ (2*a)) * (ENNReal.ofReal (W p ^ (2*a)) *
          ENNReal.ofReal (‖mask (E.chartColumn c x) p‖ ^ 2)) ∂columnMeasure S n := by
        refine lintegral_mono fun x => lintegral_mono fun p => ?_
        rw [← mul_assoc]
        exact mul_le_mul' (power p) le_rfl
      _ ≤ _ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [ENNReal.ofReal_mul pos]
        exact mul_le_mul' le_rfl (chart l hl hL E c c (width / (l : ℝ)))
  · have hp : ∀ p : ColumnIndex n, u p ^ 2 =
        twoHoleCountMajorant l (cellPoint S c) (cellPoint S c)
          (fun i => (p.2.2 i).1) ^ (2*(2*b)) := by
      intro p
      dsimp only [u, oneHoleCountFn]
      rw [← pow_mul, show 2*b*2 = 2*(2*b) by omega]
    simpa only [hp] using count E c (width / (l : ℝ))

/-- All derivative costs on the half-width mask have the original centre,
radius and smear. No moment assumption on a wider chart is needed. -/
theorem oneHole_lift_half_moments {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (A : ℕ) : oneHoleChartMoments M c (δ / 2) r_obs η A := by
  obtain ⟨s, σ, θ, hθ, hs, sep, hσs, small⟩ := physical_smear_geometry Λ hη.radius_pos
  have hσ : σ ≤ ρ := by linarith [hθ.radius_pos]
  exact oneHole_lift_chart_moments_of_comparison M c hc hδ η hη hr hfit hclear θ hθ hσ
    (oneHole_lift_small_smear_moments M c (δ / 2) r_obs θ hθ hs sep hσs A)

/-- Pay the half-width weighted gate directly on the original gauged
quarter-width representative. The same bound works for every cutoff
supported in the chart, with its explicit sup norm cost. -/
theorem oneHole_lift_half_cut_mass {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    {R : ℝ} (hR : 0 < R) (d p q : ℕ) :
    ∃ (B : ℝ) (L : ℕ), 0 ≤ B ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2*d+1))
        (v : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l))),
        (∀ᵐ X ∂volume, X ∈ ball 0 R → v X =
          oneHoleMaskedLiftedProfile E c Z (δ / 4) d a X) →
        ∀ χ : Cutoff (2*d+3), tsupport (⇑χ) ⊆ ball 0 R → ∀ D : ℝ, (∀ X, |χ X| ≤ D) →
          let S := Λ.supercell l hl
          let n := spectators M l
          let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
          let b := oneHoleSmoothMask S n (cellPoint S c) (δ / 2 / (l : ℝ))
          let K := ((gateCLM S n W).comp b).restrictScalars ℝ
          ‖cutColumn χ (K.compLpL 2 volume v)‖ ^ 2 ≤ D ^ 2 * B := by
  have mom := oneHole_lift_half_moments M c hc hδ η hη hr hfit hclear p
  obtain ⟨B, L, hB, bound⟩ :=
    oneHole_lift_weighted_mass M c hc.charge_nonneg hR η hη d p q le_rfl mom
  refine ⟨B, L, hB, ?_⟩
  intro l hl hL E a v read χ inside D hχ S n W b K
  refine oneHole_lift_cut_mass_of_plateau E c Z (δ := δ / 2) (raw := δ / 4) ?_
    d a W v read χ inside hχ hB (bound l hl hL E a)
  intro t S' z n'
  let w := (δ / 4) / (l : ℝ)
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  have hw : 0 < w := div_pos (by positivity) hlpos
  rw [show δ / 2 / (l : ℝ) = 2*w by dsimp [w]; ring]
  exact oneHoleSmoothMask_padded S' n' z hw t

end ThermalCrystals.Ground
