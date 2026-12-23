module

public import ThermalCrystals.Ground.OneHoleJetAnnularL2
public import ThermalCrystals.Ground.OneHoleJetIncrementSplitCoupling
public import ThermalCrystals.Ground.OneHoleJetRadialAE
public import ThermalCrystals.Ground.OneHoleJetTailMeasurability
public import ThermalCrystals.Ground.OneHoleTraceCount
public import ThermalCrystals.Ground.OneHoleFormTrace
public import ThermalCrystals.Ground.SobolevTraceEmbedding

/-! # Lifted shell mass of a lower-degree coupling -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator Transport SmoothMultiplier ColumnRegularity

/-- The angular coupling of the displacement-dependent increment with two harmonics. -/
def oneHoleLowerCouplingRep {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (k : ℕ) (a : Fin (2 * k + 1))
    (d : ℕ) (i : Fin (2 * d + 1)) (r : ℝ) : Rep (spectators M l) :=
  ∫ ω : sphere (0 : Phys) 1, (Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) •
    E.oneHoleIncrementRep η hη c (r • (ω : Phys)) ∂sphMeasure

/-- One lower-degree summand of the gauged angular increment. -/
def oneHoleLowerGaugedCoupling {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (k : ℕ) (a : Fin (2 * k + 1))
    (d : ℕ) (i : Fin (2 * d + 1)) (X : MixedSobolev.PartialWaveSpace k) :
    ColumnSpace (Λ.supercell l hl) (spectators M l) :=
  let S := Λ.supercell l hl
  let n := spectators M l
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  (Real.exp (twoHoleKappa Z k * ‖X‖) * (‖X‖ ^ k)⁻¹) •
    columnMult S (oneHoleLowerCouplingRep E c η hη k a d i ‖X‖)
      (angCoeff ⟨d, i⟩ (fun x => b (E.chartColumn c x)) ‖X‖)

/-- Chart fitting supplies integrability on almost every positive sphere within the chart ball. -/
theorem oneHole_ae_chartColumn_sphere_integrable {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) {R : ℝ} (hR : 0 ≤ R)
    (hFit : ChartFits (Λ.supercell l hl) R) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r < R →
      Integrable (fun ω : sphere (0 : Phys) 1 => E.chartColumn c (r • (ω : Phys))) sphMeasure := by
  have hm := E.chartColumn_stronglyMeasurable c
  have hlp := chartColumn_memLp_on_ball E c hR hFit
  have hint := (memLp_two_iff_lintegral hlp.aestronglyMeasurable).mp hlp
  exact ae_radius_of_ae_euclidean_norm (n := 3) (by decide)
    (ae_integrable_slice_of_ball hm hint)

private theorem continuous_oneHoleLowerCouplingRep {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (k : ℕ) (a : Fin (2 * k + 1)) (d : ℕ) (i : Fin (2 * d + 1)) :
    Continuous (oneHoleLowerCouplingRep E c η hη k a d i) := by
  let F (r : ℝ) (ω : sphere (0 : Phys) 1) :=
    (Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω) • E.oneHoleIncrementRep η hη c (r • (ω : Phys))
  have hω : Continuous (fun p : ℝ × sphere (0 : Phys) 1 => (p.2 : Phys)) :=
    continuous_subtype_val.comp continuous_snd
  have hF : Continuous (Function.uncurry F) :=
    (((continuous_Yk ⟨k, a⟩).comp hω).mul ((continuous_Yk ⟨d, i⟩).comp hω)).smul
      ((E.continuous_oneHoleIncrementRep η hη c).comp (continuous_fst.smul hω))
  change Continuous (fun r => ∫ ω, F r ω ∂sphMeasure)
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (f := F) (μ := sphMeasure)
      (s := Set.univ) hF isCompact_univ)

/-- The lifted lower-degree contribution is strongly measurable. -/
theorem stronglyMeasurable_oneHoleLowerGaugedCoupling {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (k : ℕ) (a : Fin (2 * k + 1)) (d : ℕ) (i : Fin (2 * d + 1)) :
    StronglyMeasurable (oneHoleLowerGaugedCoupling E c Z δ η hη k a d i) := by
  let S := Λ.supercell l hl
  let n := spectators M l
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  have hw : StronglyMeasurable (fun x => b (E.chartColumn c x)) :=
    b.continuous.comp_stronglyMeasurable (E.chartColumn_stronglyMeasurable c)
  have hc := (continuous_oneHoleLowerCouplingRep E c η hη k a d i).stronglyMeasurable
  have hv := stronglyMeasurable_angCoeff ⟨d, i⟩ hw
  have hm := (isBoundedBilinearMap_columnMult (S := S) (n := n)).continuous.comp_stronglyMeasurable
    (hc.prodMk hv)
  have hγ : Measurable (fun X : MixedSobolev.PartialWaveSpace k =>
      Real.exp (twoHoleKappa Z k * ‖X‖) * (‖X‖ ^ k)⁻¹) := by fun_prop
  have h := hγ.stronglyMeasurable.smul (hm.comp_measurable measurable_norm)
  exact h

private theorem cuspGauge_mul_pow_le {Z r : ℝ} (hZ : 0 ≤ Z) (hr : 0 < r)
    {d k : ℕ} (hdk : d ≤ k) :
    (Real.exp (twoHoleKappa Z k * r) * (r ^ k)⁻¹) * r ^ (k - d) ≤
      Real.exp (twoHoleKappa Z d * r) * (r ^ d)⁻¹ := by
  have hcast : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have hrate : twoHoleKappa Z k ≤ twoHoleKappa Z d := by
    unfold twoHoleKappa
    exact div_le_div_of_nonneg_left hZ (by positivity) (by linarith only [hcast])
  have hp : r ^ (k - d) * r ^ d = r ^ k := by rw [← pow_add, Nat.sub_add_cancel hdk]
  calc
    _ = Real.exp (twoHoleKappa Z k * r) * (r ^ d)⁻¹ := by
      rw [← hp]
      field_simp [hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate hr.le)) (by positivity)

private theorem shell_mass_le_of_ae_norm_sq_le (k : ℕ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 ≤ D) {H : Type*} [NormedAddCommGroup H] {u : MixedSobolev.PartialWaveSpace k → H}
    (h : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)),
      X ∈ oneHoleAnnulus k ε → ‖u X‖ ^ 2 ≤ D) :
    (∫⁻ X in oneHoleAnnulus k ε, ‖u X‖ₑ ^ 2) ≤
      ENNReal.ofReal (D * (volume : Measure (MixedSobolev.PartialWaveSpace k)).real (ball 0 1) *
        ε ^ (2 * k + 3)) := by
  let μ : Measure (MixedSobolev.PartialWaveSpace k) := volume
  have hsub : oneHoleAnnulus k ε ⊆ ball 0 ε := by
    intro X hX
    change (3 / 5 : ℝ) * ε ≤ ‖X‖ ∧ ‖X‖ ≤ (4 / 5 : ℝ) * ε at hX
    exact mem_ball_zero_iff.mpr (by linarith [hX.2])
  have hpoint : ∀ᵐ X ∂μ.restrict (oneHoleAnnulus k ε), ‖u X‖ₑ ^ 2 ≤ ENNReal.ofReal D := by
    rw [ae_restrict_iff' (measurableSet_oneHoleAnnulus k ε)]
    filter_upwards [h] with X hX hx
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hX hx)
  have hdim : Module.finrank ℝ (MixedSobolev.PartialWaveSpace k) = 2 * k + 3 := by simp
  have hunit : μ (ball 0 1) = ENNReal.ofReal (μ.real (ball 0 1)) :=
    (ENNReal.ofReal_toReal measure_ball_ne_top).symm
  have hball : μ (ball 0 ε) = ENNReal.ofReal (μ.real (ball 0 1)) *
      ENNReal.ofReal (ε ^ (2 * k + 3)) := by
    rw [Measure.addHaar_ball_of_pos _ _ hε, hdim, hunit]; ac_rfl
  calc
    _ ≤ ∫⁻ _ in oneHoleAnnulus k ε, ENNReal.ofReal D ∂μ := lintegral_mono_ae hpoint
    _ = ENNReal.ofReal D * μ (oneHoleAnnulus k ε) := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ ENNReal.ofReal D * μ (ball 0 ε) :=
      mul_le_mul_right (measure_mono hsub) _
    _ = _ := by
      change ENNReal.ofReal D * μ (ball 0 ε) =
        ENNReal.ofReal (D * μ.real (ball 0 1) * ε ^ (2 * k + 3))
      have hDV : 0 ≤ D * μ.real (ball 0 1) := mul_nonneg hD ENNReal.toReal_nonneg
      rw [hball, ENNReal.ofReal_mul (q := ε ^ (2 * k + 3)) hDV,
        ENNReal.ofReal_mul (q := μ.real (ball 0 1)) hD, mul_assoc]

/-- A supplied weighted lift of degree `d < k` bounds the corresponding gauged coupling
on the lifted annulus at degree `k`, uniformly in the cell, ground state and components. -/
theorem oneHole_lower_piece_shell {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ)
    (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) (d k : ℕ) (hdk : d < k)
    {r_lift C : ℝ} {L_lift : ℕ} (hr_lift : 0 < r_lift) (hC : 0 ≤ C)
    (hLift : ∀ (l : ℕ) (hl : 1 ≤ l), L_lift ≤ l → ∀
      (E : GroundCell M l hl) (i : Fin (2 * d + 1)),
      let S := Λ.supercell l hl
      let n := spectators M l
      let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
      let W := E.oneHoleWeightRep η hη c r_obs 1 0
      ∃ J : List (Fin (2 * d + 3)) → MixedSobolev.PartialWaveSpace d → ColumnSpace S n,
        IsHilbertSobolevJet (d + 2) J ∧ hilbertJetNormSq J (d + 2) ≤ C ∧
        ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)), X ∈ ball 0 r_lift →
          J [] X = columnMult S W (b (oneHoleLiftedProfile E c Z d i X))) :
    ∃ (R B : ℝ) (L₀ : ℕ), 0 < R ∧ 0 ≤ B ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
        (a : Fin (2 * k + 1)) (i : Fin (2 * d + 1)) (ε : ℝ), 0 < ε → ε < R →
        (∫⁻ X in oneHoleAnnulus k ε, ‖oneHoleLowerGaugedCoupling E c Z δ η hη k a d i X‖ₑ ^ 2) ≤
          ENNReal.ofReal (B ^ 2 * ε ^ (2 * k + 3)) := by
  obtain ⟨L_cpl, hCpl⟩ :=
    oneHoleIncrement_coupling_le M c hδ
      hc.separated η hη hr hfit hclear
  obtain ⟨K, hK, hCouple⟩ := hCpl d k hdk
  obtain ⟨A, hA, hEmbed⟩ := jet_embedding (2 * d + 3) (d + 2) (by omega)
  let D : ℝ := A * (C + C)
  have hD : 0 ≤ D := mul_nonneg hA (add_nonneg hC hC)
  let R : ℝ := min r_lift (r_obs / 2)
  have hR : 0 < R := lt_min hr_lift (by positivity)
  let V : ℝ := (volume : Measure (MixedSobolev.PartialWaveSpace k)).real (ball 0 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let B : ℝ := Real.sqrt ((K ^ 2 * D) * V)
  have hB : B ^ 2 = (K ^ 2 * D) * V :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg (sq_nonneg K) hD) hV)
  obtain ⟨L_chart, hChart⟩ := chartFits_supercell Λ R
  refine ⟨R, B, max L_lift (max L_cpl L_chart), hR, Real.sqrt_nonneg _, ?_⟩
  intro l hl hL E a i ε hε hεR
  have hlLift : L_lift ≤ l := (le_max_left _ _).trans hL
  have hlCpl : L_cpl ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hlChart : L_chart ≤ l := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  let S := Λ.supercell l hl
  let n := spectators M l
  let b := oneHoleSmoothMask S n (reducePosition S c) (δ / (l : ℝ))
  let W := E.oneHoleWeightRep η hη c r_obs 1 0
  let g := (green_local_regular E.cell.green_eq).some
  let γ (j : ℕ) (r : ℝ) := Real.exp (twoHoleKappa Z j * r) * (r ^ j)⁻¹
  let v (r : ℝ) := oneHoleRadialMoment E c d i r
  let w (r : ℝ) := columnMult S W (b (γ d r • v r))
  obtain ⟨J, hJ, hnorm, hrep⟩ := hLift l hl hlLift E i
  obtain ⟨-, hAE, hbd⟩ := hEmbed (ColumnSpace S n) J hJ
  have hbd' (X : MixedSobolev.PartialWaveSpace d) : ‖hilbertRep (J []) X‖ ^ 2 ≤ D := by
    have h := hbd 1 one_pos X
    simp only [one_pow, one_mul, div_one] at h
    have h₀ := (hardyJetIntegral_le_hilbertJetNormSq J (Nat.zero_le (d + 2))).trans hnorm
    have hd := (hardyJetIntegral_le_hilbertJetNormSq J (le_refl (d + 2))).trans hnorm
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add h₀ hd) hA)
  have hweighted : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace d)),
      ‖X‖ < r_lift → ‖w (‖X‖)‖ ^ 2 ≤ D := by
    filter_upwards [hrep, hAE] with X hX hJX hR'
    have heq : hilbertRep (J []) X = w ‖X‖ :=
      hJX.trans (hX (mem_ball_zero_iff.mpr hR'))
    rw [← heq]
    exact hbd' X
  have hRadial := ae_radius_of_ae_euclidean_norm (n := 2 * d + 3)
    (Q := fun r => r < r_lift → ‖w r‖ ^ 2 ≤ D) (by omega) hweighted
  have hSphere := oneHole_ae_chartColumn_sphere_integrable E c hR.le (hChart l hl hlChart)
  have hRadius : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r < R →
      ‖γ k r • columnMult S (oneHoleLowerCouplingRep E c η hη k a d i r)
        (angCoeff ⟨d, i⟩ (fun x => b (E.chartColumn c x)) r)‖ ^ 2 ≤ K ^ 2 * D := by
    filter_upwards [hRadial, hSphere, ae_restrict_mem measurableSet_Ioi] with r hwr hint hr0 hrr
    have hr0' : 0 < r := hr0
    have hγ (j : ℕ) : 0 ≤ γ j r := mul_nonneg (Real.exp_pos _).le (by positivity)
    have hmasked : angCoeff ⟨d, i⟩ (fun x => b (E.chartColumn c x)) r = b (v r) := by
      let f (ω : sphere (0 : Phys) 1) := Yk ⟨d, i⟩ ω • E.chartColumn c (r • (ω : Phys))
      have hf : Integrable f sphMeasure := integrable_Yk_smul ⟨d, i⟩ (hint hrr)
      change (∫ ω : sphere (0 : Phys) 1, Yk ⟨d, i⟩ ω •
          b (E.chartColumn c (r • (ω : Phys))) ∂sphMeasure) =
        b (∫ ω, f ω ∂sphMeasure)
      calc
        _ = ∫ ω, b (f ω) ∂sphMeasure := by
          refine integral_congr_ae (ae_of_all _ fun ω => ?_)
          exact (b.map_smul_of_tower (Yk ⟨d, i⟩ ω) (E.chartColumn c (r • (ω : Phys)))).symm
        _ = _ := b.integral_comp_comm hf
    have hraw : ‖columnMult S (oneHoleLowerCouplingRep E c η hη k a d i r) (b (v r))‖ ≤
        K * r ^ (k - d) * ‖columnMult S W (b (v r))‖ := by
      simpa only [b, oneHoleSmoothMask_eq_columnMult, oneHoleLowerCouplingRep] using
        hCouple l hl hlCpl E g a i hr0' (hrr.trans_le (min_le_right _ _)) (v r)
    have hw : ‖w r‖ = γ d r * ‖columnMult S W (b (v r))‖ := by
      dsimp only [w]
      rw [ContinuousLinearMap.map_smul_of_tower, columnMult_real_smul_col,
        norm_smul, Real.norm_of_nonneg (hγ d)]
    rw [hmasked]
    have hnorm' : ‖γ k r • columnMult S (oneHoleLowerCouplingRep E c η hη k a d i r) (b (v r))‖ ≤
        K * ‖w r‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hγ k), hw]
      calc
        _ ≤ γ k r * (K * r ^ (k - d) * ‖columnMult S W (b (v r))‖) :=
          mul_le_mul_of_nonneg_left hraw (hγ k)
        _ = K * (γ k r * r ^ (k - d)) * ‖columnMult S W (b (v r))‖ := by ring
        _ ≤ K * γ d r * ‖columnMult S W (b (v r))‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (cuspGauge_mul_pow_le hc.charge_nonneg hr0' hdk.le) hK)
            (norm_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ (K * ‖w r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm' 2
      _ = K ^ 2 * ‖w r‖ ^ 2 := mul_pow _ _ _
      _ ≤ K ^ 2 * D := mul_le_mul_of_nonneg_left (hwr (hrr.trans_le (min_le_left _ _))) (sq_nonneg _)
  have hLifted := ae_euclidean_norm_of_ae_radius (n := 2 * k + 3) (by omega) hRadius
  have hSquared : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)),
      X ∈ oneHoleAnnulus k ε → ‖oneHoleLowerGaugedCoupling E c Z δ η hη k a d i X‖ ^ 2 ≤
        K ^ 2 * D := by
    filter_upwards [hLifted] with X hX hShell
    change (3 / 5 : ℝ) * ε ≤ ‖X‖ ∧ ‖X‖ ≤ (4 / 5 : ℝ) * ε at hShell
    exact hX ((show ‖X‖ < ε by linarith [hShell.2]).trans hεR)
  rw [hB]
  exact shell_mass_le_of_ae_norm_sq_le k hε (mul_nonneg (sq_nonneg K) hD) hSquared

end ThermalCrystals.Ground
