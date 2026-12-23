module

public import ThermalCrystals.Ground.OneHoleJetIncrementTestEstimates
public import ThermalCrystals.Ground.OneHoleJetIncrementBound
public import ThermalCrystals.Ground.OneHoleJetLowerShell
public import ThermalCrystals.Ground.OneTagWeightedLift

/-! The residual increment has a uniform tested bound obtained from its angular tail and the
lower-degree coefficients. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport SmoothMultiplier ColumnRegularity

private theorem integrable_sum_and_integral_le {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (k : ℕ) (f : α → H)
    (g : (d : ℕ) → Fin (2 * d + 1) → α → H)
    (B : ℝ) (C : ℕ → ℝ) (hf : Integrable f μ) (hB : ‖∫ x, f x ∂μ‖ ≤ B)
    (hg : ∀ d ∈ Finset.range k, ∀ i, Integrable (g d i) μ)
    (hC : ∀ d ∈ Finset.range k, ∀ i, ‖∫ x, g d i x ∂μ‖ ≤ C d) :
    Integrable (fun x => f x + ∑ d ∈ Finset.range k, ∑ i, g d i x) μ ∧
      ‖∫ x, (f x + ∑ d ∈ Finset.range k, ∑ i, g d i x) ∂μ‖ ≤
        B + ∑ d ∈ Finset.range k, ∑ _i : Fin (2 * d + 1), C d := by
  have hs (d : ℕ) (hd : d ∈ Finset.range k) :
      Integrable (fun x => ∑ i, g d i x) μ :=
    integrable_finsetSum _ fun i _ => hg d hd i
  have hsum : Integrable (fun x => ∑ d ∈ Finset.range k, ∑ i, g d i x) μ :=
    integrable_finsetSum _ hs
  refine ⟨hf.add hsum, ?_⟩
  rw [integral_add hf hsum, integral_finsetSum _ hs]
  refine (norm_add_le _ _).trans (add_le_add hB ((norm_sum_le _ _).trans ?_))
  refine Finset.sum_le_sum fun d hd => ?_
  rw [integral_finsetSum _ fun i _ => hg d hd i]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC d hd i)

/-- The regular-increment source has bounded annular averages at every sufficiently small scale. -/
theorem one_tag_residual_increment :
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
        ∃ (R C : ℝ) (L₀ : ℕ), 0 < R ∧ R ≤ ρ_c ∧ 0 ≤ C ∧
          ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
            (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (a : Fin (2 * k + 1)),
            ∀ ε ∈ Set.Ioo 0 R,
              let source := oneHoleResidualGaugedSource Z k a (oneHoleResidualIncrementColumn E g c δ)
              let f := fun X => oneHoleResidualAnnularTest k ε X • source X
              Integrable f volume ∧ ‖∫ X, f X‖ ≤ C := by
  classical
  intro Λ M c ρ_c Z δ hc hδ k
  have hcoord := norm_toCoordCLM_pos Λ
  let H : ℝ := 2 ^ (2 * k + 9)
  have hH : 0 < H := by dsimp [H]; positivity
  have hH₂ : 2 ≤ H := by
    dsimp [H]
    simpa only [pow_one] using
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ 2 * k + 9 by omega)
  let δs := min (δ / H) (‖toCoordCLM Λ‖ * (4 * ρ_c))
  have hδs : 0 < δs :=
    lt_min (div_pos hδ hH) (mul_pos hcoord (mul_pos (by norm_num) hc.radius_pos))
  have hscale : H * δs ≤ δ := by
    calc
      H * δs ≤ H * (δ / H) := mul_le_mul_of_nonneg_left (min_le_left _ _) hH.le
      _ = δ := by rw [mul_comm, div_mul_cancel₀ _ hH.ne']
  have htwo : 2 * δs ≤ δ := (mul_le_mul_of_nonneg_right hH₂ hδs.le).trans hscale
  obtain ⟨r_obs, ρ, η, hr, hη, hfits, mom⟩ := oneHole_chart_moments M c hδs
  have hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ :=
    hfits.trans_le (show δs ≤ δ by linarith)
  have hclear : r_obs + 2 * ρ ≤ 4 * ρ_c :=
    ((mul_lt_mul_iff_right₀ hcoord).mp (hfits.trans_le (min_le_right _ _))).le
  have width (d : ℕ) (hd : d < k) : 8 * δs ≤ δ / 2 ^ (d + 6) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hscale
    rw [show 8 * δs * 2 ^ (d + 6) = 2 ^ (d + 9) * δs by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hδs.le
  choose r_lift C_lift L_lift hr_lift hC_lift lifts using fun d (hd : d < k) =>
    exists_weighted_lift M c hc hδ d hη hr (hfits.trans_le (by linarith [width d hd])) hclear hδs
      (by linarith [width d hd]) mom
  have hLower (d : ℕ) (hd : d < k) :=
    oneHole_lower_piece_shell hc hδ η hη hr hfit hclear d k hd
      (hr_lift d hd) (hC_lift d hd) (lifts d hd)
  choose R_d B_d L_d hR_d hB_d lower using hLower
  obtain ⟨R_tail, B_tail, L_tail, hR_tail, hB_tail, tail⟩ :=
    oneHole_tail_piece_shell M c ρ_c Z δ hc k hδs hscale hη hr mom
      (oneHoleIncrementRep_le M c hδ hc.separated η hη hr hfit hclear)
  obtain ⟨L_eq, heq⟩ :=
    oneHoleResidualIncrementColumn_eq_columnMult M c hδ hc.separated η hη hr hfit hclear
  obtain ⟨L_chart, hChart⟩ := chartFits_supercell Λ (r_obs / 2)
  let rd (d : ℕ) := if hd : d < k then R_d d hd else 1
  let ld (d : ℕ) := if hd : d < k then L_d d hd else 0
  let bd (d : ℕ) := if hd : d < k then B_d d hd + 1 else 0
  have hne : (Finset.range (k + 1)).Nonempty := Finset.nonempty_range_add_one
  let R_lower := (Finset.range (k + 1)).inf' hne rd
  have hR_lower : 0 < R_lower := (Finset.lt_inf'_iff _).mpr fun d _ => by
    by_cases hd : d < k
    · simpa only [rd, dite_eq_left hd] using hR_d d hd
    · simpa only [rd, dite_eq_right hd] using (one_pos : (0 : ℝ) < 1)
  let L_lower := (Finset.range k).sup ld
  let R := min (min ρ_c 1) (min R_tail (min (r_obs / 2) R_lower))
  have hR : 0 < R :=
    lt_min (lt_min hc.radius_pos one_pos) (lt_min hR_tail (lt_min (half_pos hr) hR_lower))
  have hRρ : R ≤ ρ_c := (min_le_left _ _).trans (min_le_left _ _)
  have hR₁ : R ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hRt : R ≤ R_tail := (min_le_right _ _).trans (min_le_left _ _)
  have hRo : R ≤ r_obs / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRl : R ≤ R_lower :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let L := L_tail + L_eq + L_chart + L_lower
  let cTest := Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2)
  let κ := twoHoleKappa Z k
  let T := cTest * (Real.sqrt ((partialWaveArea k).toReal * Real.exp (2 * |κ|)) * (B_tail + 1))
  let C := T + ∑ d ∈ Finset.range k, ∑ _i : Fin (2 * d + 1), cTest * bd d
  have hC : 0 ≤ C := by
    dsimp only [C, T]
    refine add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (by linarith))) (Finset.sum_nonneg fun d hd => ?_)
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _)
      (by
        have hdk := Finset.mem_range.mp hd
        rw [show bd d = B_d d hdk + 1 by simp only [bd, dite_eq_left hdk]]
        linarith [hB_d d hdk])
  refine ⟨R, C, L, hR, hRρ, hC, ?_⟩
  intro l hl hL E g a ε hε
  change L_tail + L_eq + L_chart + L_lower ≤ l at hL
  let S := Λ.supercell l hl
  let n := spectators M l
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  let v := fun x => b (E.chartColumn c x)
  let rep := E.oneHoleIncrementRep η hη c
  let F_tail := fun x => columnMult S (rep x) (pointwiseTail k v x)
  let test := oneHoleResidualAnnularTest k ε
  let testedTail := fun X => test X • oneHoleResidualGaugedSource Z k a F_tail X
  let testedLower := fun (d : ℕ) (i : Fin (2 * d + 1)) (X : MixedSobolev.PartialWaveSpace k) =>
    test X • oneHoleLowerGaugedCoupling E c Z δ η hη k a d i X
  have hv : StronglyMeasurable v := b.continuous.comp_stronglyMeasurable
    (E.column_stronglyMeasurable.comp_measurable
      ((Spectator.measurable_greenProjection S).comp (measurable_const_add c)))
  have hrep : Continuous rep := E.continuous_oneHoleIncrementRep η hη c
  have htailSM : StronglyMeasurable F_tail :=
    stronglyMeasurable_columnMult hrep (stronglyMeasurable_pointwiseTail k hv)
  have ht := tail l hl (by omega) E g ε hε.1 (hε.2.trans_le hRt)
  have htailMass : (∫⁻ x in oneHolePhysShell ε, ‖F_tail x‖ₑ ^ 2) ≤
      ENNReal.ofReal ((B_tail + 1) ^ 2 * ε ^ (2 * k + 3)) :=
    ht.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hB_tail (by linarith) 2) (pow_nonneg hε.1.le _)))
  have hT := oneHole_gauged_annular_test_bound k a F_tail htailSM κ hε.1
    (show 0 < B_tail + 1 by positivity) htailMass
  have htailI : Integrable testedTail volume := hT.1
  have htailB : ‖∫ X, testedTail X‖ ≤ T := by
    refine hT.2.trans ?_
    dsimp only [T, cTest]
    have hle : 2 * |κ| * ε ≤ 2 * |κ| :=
      mul_le_of_le_one_right (by positivity) (hε.2.trans_le hR₁).le
    have harea := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle)
      (show 0 ≤ (partialWaveArea k).toReal from ENNReal.toReal_nonneg)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt harea) (by linarith [hB_tail]))
      (Real.sqrt_nonneg _)
  have hLow (d : ℕ) (hd : d ∈ Finset.range k) (i : Fin (2 * d + 1)) :
      Integrable (testedLower d i) volume ∧
        ‖∫ X, testedLower d i X‖ ≤ cTest * bd d := by
    have hdk := Finset.mem_range.mp hd
    have hrd : R_lower ≤ R_d d hdk := by
      have h := Finset.inf'_le rd (show d ∈ Finset.range (k + 1) by
        exact Finset.mem_range.mpr (by omega))
      simpa only [R_lower, rd, dite_eq_left hdk] using h
    have hld : L_d d hdk ≤ L_lower := by
      have h := Finset.le_sup (f := ld) hd
      simpa only [L_lower, ld, dite_eq_left hdk] using h
    have hSM := stronglyMeasurable_oneHoleLowerGaugedCoupling E c Z δ η hη k a d i
    have hmass' := lower d hdk l hl (by omega) E a i ε hε.1 (hε.2.trans_le (hRl.trans hrd))
    simpa only [testedLower, test, cTest, bd, dite_eq_left hdk] using
      oneHoleResidualAnnularTest_of_lintegral k hε.1 (hB_d d hdk) hSM hmass'
  have hsum := integrable_sum_and_integral_le k testedTail testedLower T
    (fun d => cTest * bd d) htailI htailB (fun d hd i => (hLow d hd i).1)
    (fun d hd i => (hLow d hd i).2)
  have hRadius := oneHole_ae_chartColumn_sphere_integrable E c (half_pos hr).le
    (hChart l hl (by omega))
  have hLiftRadius := ae_euclidean_norm_of_ae_radius (n := 2 * k + 3) (by omega) hRadius
  let tested := fun X => test X • oneHoleResidualGaugedSource Z k a
    (oneHoleResidualIncrementColumn E g c δ) X
  have hagree : (fun X => testedTail X + ∑ d ∈ Finset.range k, ∑ i, testedLower d i X)
      =ᵐ[volume] tested := by
    filter_upwards [hLiftRadius] with X hsphere
    by_cases hX : X ∈ oneHoleAnnulus k ε
    · have hX0 : 0 < ‖X‖ := by
        have h := hX.1
        linarith [hε.1]
      have hXr : ‖X‖ < r_obs / 2 := by
        have h := hX.2
        linarith [hε.1, hε.2.trans_le hRo]
      have hsame : angCoeff ⟨k, a⟩ (oneHoleResidualIncrementColumn E g c δ) ‖X‖ =
          angCoeff ⟨k, a⟩ (fun x => columnMult S (rep x) (v x)) ‖X‖ := by
        unfold angCoeff
        apply integral_congr_ae
        filter_upwards with ω
        have hnorm : ‖‖X‖ • (ω : Phys)‖ = ‖X‖ := by
          rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere ω, mul_one]
        have hlocal : ‖‖X‖ • (ω : Phys)‖ < r_obs + ρ := by
          rw [hnorm]
          linarith [hη.radius_pos]
        rw [heq l hl (by omega) E g _ hlocal]
      have hsplit := angCoeff_columnMult_split k a rep v hX0
        (hrep.comp (continuous_subtype_val.const_smul ‖X‖))
        (b.integrable_comp (hsphere hXr))
      simp only [tested, testedTail, testedLower, oneHoleResidualGaugedSource]
      rw [hsame, hsplit, smul_add, smul_add]
      simp only [Finset.smul_sum, oneHoleLowerGaugedCoupling, oneHoleLowerCouplingRep,
        pointwiseTail, F_tail, rep, v, b, S, n]
    · have hf : test X = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hX ((oneHoleResidualAnnularTest_properties k hε.1).2.2 h)
      simp [tested, testedTail, testedLower, hf]
  refine ⟨hsum.1.congr hagree, ?_⟩
  change ‖∫ X, tested X‖ ≤ C
  rw [← integral_congr_ae hagree]
  exact hsum.2

end ThermalCrystals.Ground
