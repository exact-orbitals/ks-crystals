module

public import ThermalCrystals.Ground.SupercellPointValueHolder
public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.SelectedChartFourier
public import ThermalCrystals.L2Norm

/-! # Regularity of the trace near a nucleus

The selected column of the trace, multiplied by the nuclear cutoff, has a uniformly bounded
norm of order `7 / 4` in the selected coordinate. The Fourier sum is split by the weighted mean
inequality. The first part is the bound for the second derivatives divided by the count, with
the residual, the count moments and the weighted kinetic energy of the trace. The second part
is a count moment.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Spectator Transport SmoothMultiplier ForceBalance LocalEnergy RadialCountCutoff
  FieldWeightedJets AnnularResidual

variable {S : Lattice} {n : ℕ} {P Q : WeightedDerivatives.Profile S} {A B : ℝ} {U : Set Cell}

/-- The powers of the counts, summed over the spectators in the support of a cutoff. -/
theorem sum_cutoff_count_le (hP : ProfileBound P A) (hP₀ : ∀ θ ∉ U, P.val θ = 0)
    (hQ : ∀ θ, |Q.val θ| ≤ 1) (hQ₀ : ∀ θ ∉ U, Q.val θ = 0) (p : ℕ) (q : SectorConfig n) :
    ∑ i, Q.val (q i).1 ^ 2 * otherCount P.val i q ^ p ≤ (1 + electronCount U q) ^ (p + 1) := by
  have h₀ := electronCount_nonneg U q
  have count : ∑ j, P.val (q j).1 ≤ electronCount U q := by
    rw [electronCount_eq_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : (q j).1 ∈ U
    · rw [indicator_of_mem hj]
      exact hP.le_one _
    · rw [indicator_of_notMem hj, hP₀ _ hj]
  calc _ ≤ ∑ i, U.indicator (fun _ => (1 : ℝ)) (q i).1 * (1 + electronCount U q) ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : (q i).1 ∈ U
        · have pos := (otherCount_pos hP i q).le
          rw [indicator_of_mem hi]
          refine mul_le_mul ((sq_le_one_iff_abs_le_one _).2 (hQ _)) (pow_le_pow_left₀ pos ?_ _)
            (by positivity) zero_le_one
          exact (otherCount_le hP i q).trans (by linarith)
        · rw [indicator_of_notMem hi, hQ₀ _ hi]
          simp
    _ = electronCount U q * (1 + electronCount U q) ^ p := by
        rw [← Finset.sum_mul, ← electronCount_eq_sum]
    _ ≤ _ := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The integral of an antisymmetric density with one cutoff and a power of the count,
multiplied by the number of spectators, is bounded by a moment of the count. -/
theorem selected_count_sum_le (hP : ProfileBound P A)
    (hP₀ : ∀ θ ∉ U, P.val θ = 0) (hQ : ∀ θ, |Q.val θ| ≤ 1) (hQ₀ : ∀ θ ∉ U, Q.val θ = 0) (p : ℕ)
    {w : SpaceSpinL2 S n} (hw : w ∈ FermionSpace S n) (s : Fin n)
    (T : Finset (SectorSpin n × SectorFreq n)) :
    ENNReal.ofReal (n * ∑ a ∈ T, ‖sectorCoeff S
        (mult S (tagCut s Q.val * sqrtRep (otherCount P.val s) ^ p) w) a.1 a.2‖ ^ 2) ≤
      ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) ^ (p + 1) * ‖w q‖ ^ 2)
        ∂fermionConfigMeasure S n := by
  let g (i : Fin n) : Rep n := tagCut i Q.val * sqrtRep (otherCount P.val i) ^ p
  have square (i : Fin n) (q : SectorConfig n) :
      g i q ^ 2 = Q.val (q i).1 ^ 2 * otherCount P.val i q ^ p := by
    change (Q.val (q i).1 * √(otherCount P.val i q) ^ p) ^ 2 = _
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (otherCount_pos hP i q).le]
  let Ψ (i : Fin n) (q : SectorConfig n) : ℝ≥0∞ := ENNReal.ofReal (g i q ^ 2 * ‖w q‖ ^ 2)
  have meas (i : Fin n) : AEMeasurable (Ψ i) (fermionConfigMeasure S n) :=
    (((g i).continuous.measurable.pow_const 2).aemeasurable.mul
      ((Lp.aestronglyMeasurable w).norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have total := card_mul_lintegral_eq_sum meas (fun i τ => by
    filter_upwards [norm_perm hw τ] with q hq
    change ENNReal.ofReal (g i (q ∘ τ) ^ 2 * _) = ENNReal.ofReal (g (τ i) q ^ 2 * _)
    rw [hq, square, square, otherCount_perm]
    rfl) s
  have mass : ENNReal.ofReal (‖mult S (g s) w‖ ^ 2) =
      ∫⁻ q, Ψ s q ∂fermionConfigMeasure S n := by
    rw [← lintegral_ofReal_norm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [mult_ae S (g s) w] with q hq
    rw [hq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc _ ≤ ENNReal.ofReal (n * ‖mult S (g s) w‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg)
        exact sum_le_hasSum T (fun _ _ => sq_nonneg _) (hasSum_norm_sectorCoeff_sq _ _)
    _ = ∫⁻ q, ∑ i, Ψ i q ∂fermionConfigMeasure S n := by
        rw [ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, mass, total]
    _ ≤ _ := by
        refine lintegral_mono fun q => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, ← Finset.sum_mul]
        simp only [square]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (sum_cutoff_count_le hP hP₀ hQ hQ₀ p q) (sq_nonneg _))

/-- The count of the other spectators does not depend on the first one. -/
theorem otherCount_tagJoin {m : ℕ} (hn : n = m + 1) (f : C(Cell, ℝ)) (t t' : Cell × Fin 2)
    (q : SectorConfig m) : otherCount f (tagIndex hn) (tagJoin hn (t, q)) =
      otherCount f (tagIndex hn) (tagJoin hn (t', q)) := by
  subst hn
  rw [otherCount_apply, otherCount_apply]
  refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Finset.ne_of_mem_erase hj)
  rw [tagJoin_apply, tagJoin_apply]
  rfl

/-- **Regularity near a nucleus, order `7 / 4`.** The Fourier coefficients of the selected column
of the trace, multiplied by the nuclear cutoff, are bounded in the norm of order `7 / 4`,
uniformly in the centre of the cutoff, the supercell and the ground ensemble. -/
theorem selected_fourier {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ r₀ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (hr₀ : 0 < r₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys) {m : ℕ}
        (hn : spectators M l = m + 1),
        let S := Λ.supercell l hl
        let g := UnitAddTorus.mFourierCoeff (fun θ => (nuclearChartCutoff S hr₀ y θ : ℂ) •
          holdOneMoreL2 S hn (oneHoleMaskedTrace E c Z δ k a) θ)
        (Summable fun i => supercellFourierWeight S i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2) ∧
          supercellSobolevNormSq S (7 / 4 : ℝ) g ≤ C := by
  obtain ⟨R, hR, L₁, modes⟩ :=
    selected_modes_sum_le M (oneHolePhysRadius_pos Λ hδ) (show 0 < 2 * r₀ by positivity)
  let a₀ := max R (2 * r₀)
  have ha : 0 < a₀ := hR.trans_le (le_max_left _ _)
  obtain ⟨A₀, hA₀, prof⟩ := profileBound_count
  obtain ⟨B₁, hB₁, jetP⟩ := countProfile_jetBound ha
  obtain ⟨B₂, -, jetQ⟩ := nuclearCutoffProfile_jetBound hr₀
  obtain ⟨C₁, hC₁, modes⟩ := modes (A := A₀ / a₀ ^ 2) (B := max B₁ B₂) (by positivity)
    (le_max_of_le_left hB₁)
  obtain ⟨C_R, L₂, hC_R, res⟩ := oneHole_trace_residual M c ρ_c Z δ hc hδ k
  obtain ⟨C₂, L₃, hC₂, count⟩ := oneHole_trace_count_moments
    M c ρ_c Z δ hc hδ k (2 * a₀) (by positivity) 4
  obtain ⟨C₃, hC₃, L₄, kin⟩ :=
    oneHole_patch_kinetic M c hc hδ k (show 0 < 2 * a₀ by positivity)
  obtain ⟨L₅, fit⟩ := chartFits_supercell Λ (8 * a₀)
  have hF : 0 ≤ C₁ * (C_R ^ 2 + (C₂ + C₃)) + C₂ := by positivity
  refine ⟨C₁ * (C_R ^ 2 + (C₂ + C₃)) + C₂, hF, max (max L₁ L₂) (max L₃ (max L₄ L₅)), ?_⟩
  intro l hl hL E a y m hn S g
  let z := oneHoleMaskedTrace E c Z δ k a
  have hfit : ChartFits S (8 * a₀) := fit l hl (by omega)
  have inj : 2 * a₀ < greenInjectivityRadius S := by
    have := greenInjectivityRadius_gt_of_chartFits hfit
    linarith
  have fitP : ChartFits S (2 * a₀) := chartFits_mono hfit (by linarith)
  have fitQ : ChartFits S (2 * r₀) :=
    chartFits_mono hfit (by linarith [le_max_right R (2 * r₀)])
  let P := countProfile_cartesian S y ha
  let Q := nuclearCutoffProfile S hr₀ y fitQ
  let U := torusBall S y (2 * a₀)
  let s := tagIndex hn
  have hU : MeasurableSet U := measurableSet_radialCoreBall S y (2 * a₀)
  have hP : ProfileBound P (A₀ / a₀ ^ 2) := prof S y ha inj
  have boundP : ProfileJetBound P U (max B₁ B₂) := (jetP S y fitP).mono subset_rfl (le_max_left _ _)
  have boundQ : ProfileJetBound Q U (max B₁ B₂) := (jetQ S y fitQ).mono
    (image_mono (closedBall_subset_closedBall (by linarith [le_max_right R (2 * r₀)])))
    (le_max_right _ _)
  have absQ (θ : Cell) : |Q.val θ| ≤ 1 := abs_nuclearChartCutoff_le_one S hr₀ y θ
  have offQ (θ : Cell) (hθ : θ ∉ torusBall S y (2 * r₀)) : Q.val θ = 0 :=
    nuclearChartCutoff_eq_zero_of_notMem S hr₀ y hθ
  have plateau (θ : Cell) (hθ : θ ∈ torusBall S y a₀) : P.val θ = 1 := by
    refine countProfile_plateau S y ha inj θ ?_
    change θ ∈ greenProjection S '' closedBall y (2 * (a₀ / 2))
    rwa [mul_div_cancel₀ a₀ two_ne_zero]
  have sqQ (θ : Cell) : Q.val θ ^ 2 ≤ P.val θ := by
    by_cases hθ : θ ∈ torusBall S y (2 * r₀)
    · rw [plateau θ (image_mono (closedBall_subset_closedBall (le_max_right _ _)) hθ)]
      exact (sq_le_one_iff_abs_le_one _).2 (absQ θ)
    · rw [offQ θ hθ, zero_pow two_ne_zero]
      exact hP.nonneg θ
  let h := invSqrtRep (otherCount P.val s) (otherCount_pos hP s)
  let W := supercellFourierWeight S
  let c' (v : ColumnSpace S (spectators M l)) (i : Fin 3 → ℤ) := S.vol *
    ‖UnitAddTorus.mFourierCoeff (fun x => (Q.val x : ℂ) • holdOneMoreL2 S hn v x) i‖ ^ 2
  have hW (i : Fin 3 → ℤ) : 1 ≤ W i := one_le_supercellFourierWeight S i
  have mean (i : Fin 3 → ℤ) : W i ^ (7 / 4 : ℝ) * c' z i ≤ W i ^ 2 * c' (columnMult S h z) i +
      1 * c' (columnMult S (sqrtRep (otherCount P.val s) ^ 7) z) i := by
    have := fourierCoeff_mean_le hn Q.val (otherCount_pos hP s)
      (fun t q => otherCount_tagJoin hn P.val t (0, 0) q) (fun q => hP.otherCount_ge_one s _) z i
      (zero_lt_one.trans_le (hW i))
    have := mul_le_mul_of_nonneg_left this (vol_pos S).le
    have h₁ : 0 ≤ W i ^ 2 * c' (columnMult S h z) i :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (vol_pos S).le (sq_nonneg _))
    have h₂ : 0 ≤ c' (columnMult S (sqrtRep (otherCount P.val s) ^ 7) z) i :=
      mul_nonneg (vol_pos S).le (sq_nonneg _)
    simp only [c'] at h₁ h₂ ⊢
    linarith
  obtain ⟨F, resid, massF⟩ := res l hl (by omega) E a
  have countSum : ∑' k' : ℕ, ∑ σ : Fin 2, ∫⁻ q, ENNReal.ofReal
      ((1 + electronCount U q) ^ 8 * ‖columnSlice z k' σ q‖ ^ 2)
        ∂fermionConfigMeasure S (spectators M l) ≤ ENNReal.ofReal C₂ := by
    refine le_trans (le_of_eq ?_) (lintegral_count_pow_le z hU 8 (count l hl (by omega) E a y))
    refine Eq.trans ?_ (lintegral_jetColumnLaw_eq_tsum z
      (((measurable_electronCount hU).const_add 1).pow_const 8).ennreal_ofReal).symm
    refine tsum_congr fun k' => Finset.sum_congr rfl fun σ _ => lintegral_congr fun q => ?_
    rw [mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
  have first (I : Finset (Fin 3 → ℤ)) :
      ENNReal.ofReal (∑ i ∈ I, W i ^ 2 * c' (columnMult S h z) i) ≤
        ENNReal.ofReal (C₁ * (C_R ^ 2 + (C₂ + C₃))) := by
    let D (k' : ℕ) (σ : Fin 2) (q : SectorConfig (spectators M l)) : ℝ :=
      ‖columnSlice F k' σ q‖ ^ 2 + ((1 + electronCount U q) ^ 3 * ‖columnSlice z k' σ q‖ ^ 2 +
        (1 + electronCount U q) * localKineticDensity U (columnSlice z k' σ) q)
    refine (weighted_fourier_sum_le hn Q.val (fun i => sq_nonneg (W i)) _
      (B := fun k' σ => ENNReal.ofReal C₁ * ∫⁻ q, ENNReal.ofReal (D k' σ q)
        ∂fermionConfigMeasure S (spectators M l)) (fun k' σ T => ?_) I).trans ?_
    · rw [columnSlice_columnMult, mult_mul]
      refine modes l hl (by omega) E c y hn hP boundP boundQ hU absQ sqQ
        (fun θ hθ => plateau θ (image_mono (closedBall_subset_closedBall (le_max_left _ _)) hθ))
        offQ (columnSlice z k' σ) (columnSlice F k' σ) (resid.opDomain.fermion k' σ)
        (resid.opDomain.memH2 k' σ) ?_ (resid.slice_residual k' σ) T
      have hole := ae_columnMeasure_iff.1 (hasHole_oneHoleMaskedTrace E c Z hδ k a) k' σ
      filter_upwards [hole, columnSlice_ae z k' σ] with q hq hs h'
      rw [hs]
      by_contra hne
      exact h' (hq hne)
    · have split (k' : ℕ) (σ : Fin 2) : ∫⁻ q, ENNReal.ofReal (D k' σ q)
          ∂fermionConfigMeasure S (spectators M l) ≤
          ENNReal.ofReal (1 * ‖columnSlice F k' σ‖ ^ 2) +
            (∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) ^ 8 * ‖columnSlice z k' σ q‖ ^ 2)
              ∂fermionConfigMeasure S (spectators M l) +
            ∫⁻ q, ENNReal.ofReal ((1 + electronCount U q) *
              localKineticDensity U (columnSlice z k' σ) q)
                ∂fermionConfigMeasure S (spectators M l)) := by
        let μ := fermionConfigMeasure S (spectators M l)
        have m₁ : AEMeasurable (fun q => ENNReal.ofReal (‖columnSlice F k' σ q‖ ^ 2)) μ :=
          ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const 2).ennreal_ofReal
        have m₂ : AEMeasurable (fun q => ENNReal.ofReal
            ((1 + electronCount U q) ^ 8 * ‖columnSlice z k' σ q‖ ^ 2)) μ :=
          ((((measurable_electronCount hU).const_add 1).pow_const 8).aemeasurable.mul
            ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const 2)).ennreal_ofReal
        rw [one_mul, ← lintegral_ofReal_norm_sq_Lp, ← lintegral_add_left' m₂,
          ← lintegral_add_left' m₁]
        refine lintegral_mono fun q => ?_
        have h₀ := electronCount_nonneg U q
        have h₁ := localKineticDensity_nonneg U (columnSlice z k' σ) q
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (add_le_add_right (add_le_add_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by norm_num))
            (sq_nonneg _)) _) _)
      simp only [← Finset.mul_sum, ENNReal.tsum_mul_left]
      rw [ENNReal.ofReal_mul hC₁]
      refine mul_le_mul_right ((tsum_le_tsum fun k' => Finset.sum_le_sum fun σ _ =>
        split k' σ).trans ?_) _
      simp only [Finset.sum_add_distrib, tsum_add]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hC₂ hC₃]
      refine add_le_add ?_ (add_le_add countSum (kin l hl (by omega) E a y))
      rw [← one_mul (C_R ^ 2)]
      exact tsum_ofReal_of_hasSum zero_le_one (fun _ _ => sq_nonneg _)
        (hasSum_norm_sq_columnSlice F) (pow_le_pow_left₀ (norm_nonneg _) massF 2)
  have second (I : Finset (Fin 3 → ℤ)) :
      ENNReal.ofReal (∑ i ∈ I, 1 * c' (columnMult S (sqrtRep (otherCount P.val s) ^ 7) z) i) ≤
        ENNReal.ofReal C₂ := by
    refine (weighted_fourier_sum_le hn Q.val (fun _ => zero_le_one) _ (fun k' σ T => ?_) I).trans
      countSum
    rw [columnSlice_columnMult, mult_mul]
    simp only [one_mul]
    exact selected_count_sum_le hP boundP.val_zero absQ boundQ.val_zero 7
      (resid.opDomain.fermion k' σ) s T
  have bound (I : Finset (Fin 3 → ℤ)) :
      ∑ i ∈ I, W i ^ (7 / 4 : ℝ) * c' z i ≤ C₁ * (C_R ^ 2 + (C₂ + C₃)) + C₂ := by
    refine (ENNReal.ofReal_le_ofReal_iff hF).1 ?_
    refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => mean i)).trans ?_
    rw [Finset.sum_add_distrib, ENNReal.ofReal_add (by positivity) hC₂]
    exact ENNReal.ofReal_add_le.trans (add_le_add (first I) (second I))
  have nonneg (i : Fin 3 → ℤ) : 0 ≤ W i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans (hW i)) _) (sq_nonneg _)
  have bound' (I : Finset (Fin 3 → ℤ)) : ∑ i ∈ I, W i ^ (7 / 4 : ℝ) * ‖g i‖ ^ 2 ≤
      (C₁ * (C_R ^ 2 + (C₂ + C₃)) + C₂) / S.vol := by
    rw [le_div_iff₀ (vol_pos S), Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le (bound I)
    change _ = W i ^ (7 / 4 : ℝ) * (S.vol * ‖g i‖ ^ 2)
    ring
  refine ⟨summable_of_sum_le nonneg bound', ?_⟩
  have total := (le_div_iff₀ (vol_pos S)).1 (Real.tsum_le_of_sum_le nonneg bound')
  rwa [mul_comm] at total

end ThermalCrystals.Ground
