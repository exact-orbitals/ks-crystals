import ThermalCrystals.Ground.OneHoleJetLiftStatements
import ThermalCrystals.Ground.OneHoleJetTailWeightedBase
import ThermalCrystals.Ground.OneHoleTraceMoments
import ThermalCrystals.Ground.LiftChartCutoff

/-! # Weighted mass of the actual quarter-width one-hole lift

After the target gate, the quarter-width cut disappears by two plateau
identities. The only moment used is at the target width, with the same
centre, observation radius and smear. The lifted polar factor is explicit.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity

/-- The target smooth mask absorbs the physical quarter-width mask. -/
theorem oneHole_lift_quarter_absorb (S : Lattice) (n : ℕ) (z : Cell)
    {w : ℝ} (hw : 0 < w) (v : ColumnSpace S n) :
    oneHoleSmoothMask S n z (4*w) (oneHoleSmoothMask S n z w v) =
      oneHoleSmoothMask S n z (4*w) v := by
  rw [show 4*w = 2*(2*w) by ring]
  have outer := oneHoleSmoothMask_padded S n z (show 0 < 2*w by positivity)
  rw [← outer (oneHoleSmoothMask S n z w v), oneHoleSmoothMask_padded S n z hw, outer]

/-- The chart moment at powers (p,q) pays the lifted mass at exactly those
powers. The lift and the supercell threshold are uniform in the harmonic index. -/
theorem oneHole_lift_weighted_mass {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {δ Z R r_obs : ℝ} (hZ : 0 ≤ Z) (hR : 0 < R)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (d p q : ℕ) {A : ℕ} (hp : p ≤ A) (mom : oneHoleChartMoments M c δ r_obs η A) :
    ∃ (B : ℝ) (L₀ : ℕ), 0 ≤ B ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2*d+1)),
        let S := Λ.supercell l hl
        let W := E.oneHoleWeightRep η hη c r_obs (p : ℝ) (q : ℝ)
        (∫⁻ X in ball (0 : PartialWaveSpace d) R,
          ‖columnMult S W (oneHoleMaskedLiftedProfile E c Z δ d a X)‖ₑ ^ 2) ≤ ENNReal.ofReal B := by
  obtain ⟨C, L₁, hC, bound⟩ := mom p q hp R
  obtain ⟨L₂, fit⟩ := chartFits_supercell Λ R
  let κ := oneHoleCuspRate Z d
  let B := (partialWaveArea d).toReal * Real.exp (κ * R) ^ 2 * C
  refine ⟨B, max L₁ L₂, by dsimp [B]; positivity, ?_⟩
  intro l hl hL E a S W
  let n := spectators M l
  let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
  let T := gateCLM S n W
  have sm : StronglyMeasurable (E.chartColumn c) :=
    E.chartColumn_stronglyMeasurable c
  have sq := chartColumn_memLp_on_ball E c hR.le (fit l hl ((le_max_right _ _).trans hL))
  have proj := gauged_harmonic_lift_weighted_mass_le sm (T.comp b)
    (oneHoleCuspRate_nonneg hZ d) sq d a
  change (∫⁻ X in ball (0 : PartialWaveSpace d) R,
      ‖T (oneHoleMaskedLiftedProfile E c Z δ d a X)‖ₑ ^ 2) ≤
    partialWaveArea d * ENNReal.ofReal (Real.exp (κ * R)) ^ 2 *
      ∫⁻ x in ball (0 : Phys) R, ‖T (b (E.chartColumn c x))‖ₑ ^ 2 at proj
  have hmass : (∫⁻ x in ball (0 : Phys) R, ‖T (b (E.chartColumn c x))‖ₑ ^ 2) ≤
      ENNReal.ofReal C := by
    refine le_trans (le_of_eq ?_) (bound l hl ((le_max_left _ _).trans hL) E)
    apply lintegral_congr
    intro x
    dsimp only [T]
    rw [gateCLM_apply, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm_columnMult_sq]
    apply lintegral_congr
    intro t
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    dsimp only [W]
    rw [E.oneHoleWeightRep_apply, Real.rpow_natCast, Real.rpow_natCast, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm p 2, mul_comm q 2]
  have h := proj.trans (mul_le_mul' le_rfl hmass)
  simp only [T, gateCLM_apply] at h
  refine h.trans_eq ?_
  symm
  dsimp only [B]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (partialWaveArea_ne_top d), ENNReal.ofReal_pow (Real.exp_pos _).le]

/-- Apply a target gate to any padded representative absorbed by the mask.
This covers both the target mass and the larger derivative budget. -/
theorem oneHole_lift_cut_mass_of_plateau {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z : ℝ) {δ raw R : ℝ}
    (plateau : ∀ v : ColumnSpace (Λ.supercell l hl) (spectators M l),
      let S := Λ.supercell l hl
      let z := cellPoint S c
      let n := spectators M l
      oneHoleSmoothMask S n z (δ / (l : ℝ)) (oneHoleSmoothMask S n z (raw / (l : ℝ)) v) =
        oneHoleSmoothMask S n z (δ / (l : ℝ)) v)
    (d : ℕ) (a : Fin (2*d+1)) (W : Rep (spectators M l))
    (v : Column (2*d+3) (ColumnSpace (Λ.supercell l hl) (spectators M l)))
    (read : ∀ᵐ X ∂volume, X ∈ ball 0 R → v X =
      oneHoleMaskedLiftedProfile E c Z raw d a X)
    (χ : Cutoff (2*d+3)) (inside : tsupport (⇑χ) ⊆ ball 0 R)
    {D B : ℝ} (hχ : ∀ X, |χ X| ≤ D) (hB : 0 ≤ B)
    (mass : (∫⁻ X in ball (0 : PartialWaveSpace d) R,
      ‖columnMult (Λ.supercell l hl) W (oneHoleMaskedLiftedProfile E c Z δ d a X)‖ₑ ^ 2) ≤
        ENNReal.ofReal B) :
    let S := Λ.supercell l hl
    let n := spectators M l
    let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
    let K := ((gateCLM S n W).comp b).restrictScalars ℝ
    ‖cutColumn χ (K.compLpL 2 volume v)‖ ^ 2 ≤ D ^ 2 * B := by
  intro S n b K
  have val : ∀ᵐ X ∂volume, X ∈ ball 0 R →
      K (v X) = columnMult S W (oneHoleMaskedLiftedProfile E c Z δ d a X) := by
    filter_upwards [read] with X h hx
    change gateCLM S n W (b (v X)) = _
    rw [gateCLM_apply, h hx]
    apply congrArg (columnMult S W)
    exact plateau (oneHoleLiftedProfile E c Z d a X)
  let f := cutColumn χ (K.compLpL 2 volume v)
  have intg : Integrable (fun X => ‖f X‖ ^ 2) volume :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have mass_eq : ‖f‖ ^ 2 = ∫ X, ‖f X‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ _ _ _ _ f, MeasureTheory.L2.inner_def,
      ← integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
    exact integral_congr_ae (.of_forall fun X => @inner_self_eq_norm_sq ℂ _ _ _ _ (f X))
  change ‖f‖ ^ 2 ≤ _
  rw [mass_eq, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg D) hB),
    ofReal_integral_eq_lintegral_ofReal intg (.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans ?_ (mul_le_mul' le_rfl mass)
  rw [← lintegral_indicator measurableSet_ball,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [cutColumn_ae χ (K.compLpL 2 volume v), K.coeFn_compLpL v, val] with X e t u
  change ENNReal.ofReal (‖cutColumn χ (K.compLpL 2 volume v) X‖ ^ 2) ≤ _
  rw [e, t]
  by_cases hx : X ∈ ball (0 : PartialWaveSpace d) R
  · rw [indicator_of_mem hx, u hx, norm_smul, Real.norm_eq_abs, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hχ X) 2)) le_rfl
  · have hz : χ X = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (inside h))
    simp [hz]

end ThermalCrystals.Ground
