module

public import ThermalCrystals.Ground.FieldCutoffDerivative
public import ThermalCrystals.Ground.FieldCutoffMoment
public import ThermalCrystals.Ground.AngularFormPair
public import ThermalCrystals.Ground.OneHoleJetTailWeightedMass

/-! # Gradient of the field cutoff -/

@[expose] public noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator SmoothMultiplier FieldWeightedJets SpectatorSymbol Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem square_integral_of_components_le
    (O : Set Phys) (hO : IsCompact O) (v w : Fin 3 → Phys → ℝ)
    (hv : ∀ d, Continuous (v d)) (hw : ∀ d, Continuous (w d)) :
    (∫ y in O, ∑ d, v d y * w d y) ^ 2 ≤
      (∫ y in O, ∑ d, (v d y)^2) * ∫ y in O, ∑ d, (w d y)^2 := by
  let V := fun y => Real.sqrt (∑ d, (v d y)^2)
  let W := fun y => Real.sqrt (∑ d, (w d y)^2)
  have hV₀ y : 0 ≤ ∑ d, (v d y)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW₀ y : 0 ≤ ∑ d, (w d y)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : Continuous V := (continuous_finsetSum _ fun d _ => (hv d).pow 2).sqrt
  have hW : Continuous W := (continuous_finsetSum _ fun d _ => (hw d).pow 2).sqrt
  have hwV : MemLp V 2 (volume.restrict O) :=
    (memLp_two_iff_integrable_sq (hV.continuousOn.integrableOn_compact hO).aestronglyMeasurable).2
      ((hV.pow 2).continuousOn.integrableOn_compact hO)
  have hwW : MemLp W 2 (volume.restrict O) :=
    (memLp_two_iff_integrable_sq (hW.continuousOn.integrableOn_compact hO).aestronglyMeasurable).2
      ((hW.pow 2).continuousOn.integrableOn_compact hO)
  have hBound y : ‖∑ d, v d y * w d y‖ ≤ V y * W y := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hV₀ y), Real.sq_sqrt (hW₀ y)]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hSum : Continuous (fun y => ∑ d, v d y * w d y) :=
    continuous_finsetSum _ fun d _ => (hv d).mul (hw d)
  have hCS := ColumnRegularity.angular_integral_cauchy hwV hwW
    (ae_of_all _ fun _ => Real.sqrt_nonneg _) (ae_of_all _ fun _ => Real.sqrt_nonneg _)
  have hInt := (norm_integral_le_integral_norm
    (μ := volume.restrict O) (fun y => ∑ d, v d y * w d y)).trans
      ((integral_mono (hSum.norm.continuousOn.integrableOn_compact hO)
        ((hV.mul hW).continuousOn.integrableOn_compact hO) hBound).trans hCS)
  have result := pow_le_pow_left₀ (norm_nonneg _) hInt 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at result
  simpa only [V, W, fun y => Real.sq_sqrt (hV₀ y), fun y => Real.sq_sqrt (hW₀ y)] using result

private theorem continuous_observation_section {X : Type*} [TopologicalSpace X]
    (g : X × Phys → ℝ) (hg : Continuous g) (x : X) :
    Continuous (fun y : Phys => g (x, y)) :=
  hg.comp (continuous_const.prodMk continuous_id)

private theorem continuous_negative_translated (g : Phys → ℝ) (hg : Continuous g)
    (c x : Phys) : Continuous (fun y : Phys => -g (c + y - x)) := by
  have hobs : Continuous (fun y : Phys => c + y - x) :=
    (continuous_const.add continuous_id).sub continuous_const
  exact (hg.comp hobs).neg

private theorem scalar_cutoff_deriv_sq_le (χ : ℝ → ℝ) {B T F L I : ℝ}
    (hT : 0 < T) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hχ' : ∀ r, |deriv χ r| ≤ B) (hOff : ∀ r, 2 ≤ r → χ r = 0)
    (hCS : I ^ 2 ≤ F * L) :
    (deriv χ (F / T) / T * (2 * I)) ^ 2 ≤ (8 * B ^ 2 / T) * L := by
  by_cases hSmall : F / T ≤ 2
  · have hFle : F ≤ 2 * T := (div_le_iff₀ hT).mp hSmall
    have hχSq : (deriv χ (F / T)) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hχ' _) 2
    have hRate : (deriv χ (F / T)) ^ 2 / T ^ 2 ≤ B ^ 2 / T ^ 2 :=
      div_le_div_of_nonneg_right hχSq (sq_nonneg T)
    have hField : F * L ≤ (2 * T) * L := mul_le_mul_of_nonneg_right hFle hL
    calc
      _ = 4 * ((deriv χ (F / T)) ^ 2 / T ^ 2) * I ^ 2 := by ring
      _ ≤ 4 * ((deriv χ (F / T)) ^ 2 / T ^ 2) * (F * L) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
      _ ≤ 4 * (B ^ 2 / T ^ 2) * ((2 * T) * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hRate (by norm_num)) hField
          (mul_nonneg hF hL) (by positivity)
      _ = _ := by field_simp [hT.ne']; ring
  · have hZero : deriv χ (F / T) = 0 := by
      have heq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds (F / T)] χ :=
        (eventually_gt_nhds (lt_of_not_ge hSmall)).mono fun r hr => (hOff r hr.le).symm
      exact ((hasDerivAt_const (F / T) (0 : ℝ)).congr_of_eventuallyEq heq.symm).deriv
    simp only [hZero, zero_div, zero_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    positivity

set_option maxHeartbeats 800000 in
/-- The squared gradient of the cutoff in one spectator position is at most a constant over `T`
times the integral of the squared Hessian kernel, since the field energy is at most `2 * T` where
the derivative of the cutoff does not vanish. -/
theorem fieldCutoff_partial_sq_le (E : GroundCell M l hl) (η : NeutralSmear)
    (a D : ℝ) (c : Phys) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) {T B : ℝ}
    (hT : 0 < T) (hχ' : ∀ r, |deriv χ r| ≤ B)
    (hOff : ∀ r, 2 ≤ r → χ r = 0) (q : SectorConfig n) (i : Fin n) (j : Fin 3) :
    let x : Fin n → Phys := fun k => chartPoint S c (q k).1;
    ((@SpectatorSymbol.first S n (fieldCutoffSymbol E η a D c χ T)
      (fieldCutoff_symbol_contDiff E η a D c χ hχ T)).d i j q) ^ 2 ≤
      (8 * B ^ 2 / T) * ∫ y in closedBall (0 : Phys) (2 * D + a),
        ∑ d : Fin 3, (partialDeriv j (partialDeriv d
          (smearChart S E.cell.green η [(1, 0)] 0)) (c + y - x i)) ^ 2 := by
  intro x
  let O : Set Phys := closedBall (0 : Phys) (2 * D + a)
  let F : ℝ := restoredFieldEnergy E η a D c q
  let v : Fin 3 → Phys → ℝ := fun d y => restoredFieldComponent E η c d x y
  let H : Fin 3 → Phys → ℝ := fun d =>
    partialDeriv j (partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0))
  let w : Fin 3 → Phys → ℝ := fun d y => -H d (c + y - x i)
  have hv (d : Fin 3) : Continuous (v d) := by
    let G : (Fin n → Phys) × Phys → ℝ := fun p => restoredFieldComponent E η c d p.1 p.2
    have hG : Continuous G := (restoredFieldComponent_smooth E η c d).continuous
    exact continuous_observation_section G hG x
  have hw (d : Fin 3) : Continuous (w d) := by
    have hH : Continuous (H d) :=
      (partialDeriv_contDiff j (partialDeriv_contDiff d
        (smearChart_contDiff S E.cell.green_eq η [(1, 0)] 0))).continuous
    exact continuous_negative_translated (H d) hH c (x i)
  have hEnergy : F = ∫ y in O, ∑ d, (v d y)^2 :=
    restoredFieldEnergy_eq_integral E η a D c x q
      (fun k => reducePosition_chartPoint S c (q k).1)
  let L : ℝ := ∫ y in O, ∑ d, (w d y)^2
  have hL : 0 ≤ L := setIntegral_nonneg measurableSet_closedBall
    (fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hF : 0 ≤ F := by
    rw [hEnergy]
    exact setIntegral_nonneg measurableSet_closedBall
      (fun y _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let I : ℝ := ∫ y in O, ∑ d, v d y * w d y
  have hCS : I ^ 2 ≤ F * L := by
    have h := square_integral_of_components_le O (isCompact_closedBall _ _) v w hv hw
    rw [← hEnergy] at h
    exact h
  let G : Phys → ℝ := fun y =>
    fderiv ℝ (fun u => restoredFieldIntegrand E η c (Function.update x i u) y)
      (x i) (EuclideanSpace.single j 1)
  have hInt : (∫ y in O, G y) = 2 * I := by
    calc
      _ = ∫ y in O, 2 * ∑ d, v d y * w d y := by
        refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
        exact restoredFieldIntegrand_partial E η c y x i j
      _ = _ := integral_const_mul _ _
  have hh := fieldCutoff_first_eq_integral E η a D c χ hχ T q i j
  change _ = (deriv χ (F / T) / T) * (∫ y in O, G y) at hh
  rw [hInt] at hh
  have hBound := scalar_cutoff_deriv_sq_le χ hT hF hL hχ' hOff hCS
  change _ ≤ (8 * B ^ 2 / T) * ∫ y in O, ∑ d, (H d (c + y - x i)) ^ 2
  rw [hh]
  simpa only [L, w, neg_sq] using hBound

/-- The sum over the electrons of the squared second derivatives of their smeared fields at `c + y`.
-/
private def restoredHessianWeight (E : GroundCell M l hl) (η : NeutralSmear)
    (c y : Phys) (q : SectorConfig n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin 3, ∑ d : Fin 3,
    (partialDeriv j (partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0))
      (c + y - chartPoint S c (q i).1)) ^ 2

private theorem restoredHessianWeight_measurable (E : GroundCell M l hl)
    (η : NeutralSmear) (c : Phys) :
    Measurable (fun p : Phys × SectorConfig n => restoredHessianWeight E η c p.1 p.2) := by
  unfold restoredHessianWeight
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun d _ => ?_
  let G : Phys → ℝ := partialDeriv j (partialDeriv d
    (smearChart S E.cell.green η [(1, 0)] 0))
  have hG : Measurable G := (partialDeriv_contDiff j (partialDeriv_contDiff d
    (smearChart_contDiff S E.cell.green_eq η [(1, 0)] 0))).continuous.measurable
  have hy : Measurable (fun p : Phys × SectorConfig n => c + p.1) :=
    measurable_const.add measurable_fst
  have hq : Measurable (fun p : Phys × SectorConfig n => (p.2 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)
  have hx : Measurable (fun p : Phys × SectorConfig n => chartPoint S c (p.2 i).1) :=
    (measurable_chartPoint S c).comp hq
  exact (hG.comp (hy.sub hx)).pow_const 2

private theorem restoredHessianWeight_eq (E : GroundCell M l hl) (η : NeutralSmear)
    (c y : Phys) (q : SectorConfig n) :
    restoredHessianWeight E η c y q =
      ∑ d : Fin 3, p4ElectronicDerivativeWeight S E.cell.green_eq η (c + y) d q := by
  classical
  let x (k : Fin n) := chartPoint S c (q k).1
  have hx (k : Fin n) : reducePosition S (x k) = (q k).1 := reducePosition_chartPoint S c (q k).1
  have hslot (i : Fin n) (j d : Fin 3) :
      ((first (evenMoment_electronic_component_smooth S E.cell.green_eq η (c + y) d n)).d i j q) =
        -partialDeriv j (partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0))
          (c + y - x i) := by
    rw [first_eq_index _ _ _ _ x hx]
    let B := -partialDeriv d (smearChart S E.cell.green η (clampedCharges M l hl) 0) (c + y) -
      partialDeriv d (smearChart S E.cell.green η [((-1 : ℝ), reducePosition S c)] 0) (c + y)
    have he : (fun v => restoredFieldComponent E η c d (Function.update x i v) y) =
        fun v => B + lift S (p4ElectronicComponent S E.cell.green η (c + y) d)
          (Function.update x i v) := by
      funext v
      rw [evenMoment_electronic_component_lift S E.cell.green_eq]
      rfl
    rw [← fderiv_const_add (c := B), ← he, restoredFieldComponent_partial]
  simp only [restoredHessianWeight, p4ElectronicDerivativeWeight, hslot, neg_sq]
  calc
    _ = ∑ i : Fin n, ∑ d : Fin 3, ∑ j : Fin 3,
      (partialDeriv j (partialDeriv d (smearChart S E.cell.green η [(1, 0)] 0))
        (c + y - chartPoint S c (q i).1)) ^ 2 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The squared norm of the column multiplied by the gradient of a function of the positions. -/
def cutoffGradientSq {L : Lattice} {m : ℕ} {b : Rep m}
    (db : FirstDerivatives L b) (z : ColumnSpace L m) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin 3, ‖columnMult L (db.d i j) z‖ ^ 2

/-- The squared gradient of the field cutoff, integrated against the trace, is bounded uniformly in
the scale and along the sequence. -/
theorem fieldCutoff_gradient_moment_le (M : NeutralMotif Λ) (c : Phys)
    {ρc Z δ : ℝ} (hc : OneHoleCentre M c ρc Z) (hδ : 0 < δ) (k : ℕ)
    (η : NeutralSmear) {s a : ℝ} (hη : GreenSmear a η.profile)
    (hsep : ∀ m : Fin 3 → ℤ, m ≠ 0 → 8 * s < ‖fromCoord Λ (fun i => (m i : ℝ))‖)
    (has : 2 * a ≤ s)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) {B : ℝ}
    (hχ' : ∀ r, |deriv χ r| ≤ B) (hOff : ∀ r, 2 ≤ r → χ r = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (d : Fin (2 * k + 1)) (D K : ℝ),
      1 ≤ D → a ≤ D → 0 < K →
      let z : ColumnSpace (Λ.supercell l hl) (spectators M l) :=
        oneHoleMaskedTrace E c Z δ k d
      let g : (Fin (spectators M l) → Cell) → ℝ :=
        fieldCutoffSymbol E η a D c χ (K * D ^ 3)
      let db := @SpectatorSymbol.first (Λ.supercell l hl) (spectators M l) g
        (fieldCutoff_symbol_contDiff E η a D c χ hχ (K * D ^ 3))
      cutoffGradientSq db z ≤ C / K := by
  classical
  choose A hA L hMoment using fun d : Fin 3 =>
    fieldCutoff_derivative_moment M c hc hδ k η hη hsep has d
  let V := (volume : Measure Phys).real (ball 0 1)
  let C := 8 * B ^ 2 * (3 : ℝ) ^ 3 * V * ∑ d, A d
  have hV : 0 ≤ V := measureReal_nonneg
  have hSumA : 0 ≤ ∑ d, A d := Finset.sum_nonneg fun d _ => hA d
  refine ⟨C, by dsimp [C]; positivity, Finset.univ.sup L, ?_⟩
  intro l hl hL E d D K hD haD hK z g db
  let S' : Lattice := Λ.supercell l hl
  let n' : ℕ := spectators M l
  let O := closedBall (0 : Phys) (2 * D + a)
  let μ := columnMeasure S' n'
  let Q : Phys → SectorConfig n' → ℝ := fun y q => restoredHessianWeight E η c y q
  let T := K * D ^ 3
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hT : 0 < T := mul_pos hK (pow_pos hD₀ _)
  let C₀ := 8 * B ^ 2 / T
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hQ₀ y q : 0 ≤ Q y q := by
    unfold Q restoredHessianWeight
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQm : Measurable (Function.uncurry Q) := restoredHessianWeight_measurable E η c
  have hSingle (y : Phys) : (∫⁻ p, ENNReal.ofReal (Q y p.2.2 * ‖z p‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (∑ j, A j) := by
    have hMeas (j : Fin 3) : Measurable fun p : ColumnIndex n' =>
        ENNReal.ofReal (p4ElectronicDerivativeWeight S' E.cell.green_eq η (c + y) j p.2.2 *
          ‖z p‖ ^ 2) := by
      have hDWeight : Continuous (p4ElectronicDerivativeWeight S' E.cell.green_eq η (c + y) j
          (N := n')) := by
        unfold p4ElectronicDerivativeWeight
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j' _ =>
          ((first (evenMoment_electronic_component_smooth S' E.cell.green_eq η (c + y) j n')).d i j').continuous.pow 2
      exact (((hDWeight.measurable.comp (measurable_snd.comp measurable_snd)).mul
        ((Lp.stronglyMeasurable z).measurable.norm.pow_const 2))).ennreal_ofReal
    have hConvert (p : ColumnIndex n') :
        ENNReal.ofReal (Q y p.2.2 * ‖z p‖ ^ 2) =
          ∑ j : Fin 3, ENNReal.ofReal
            (p4ElectronicDerivativeWeight S' E.cell.green_eq η (c + y) j p.2.2 * ‖z p‖ ^ 2) := by
      let W (j : Fin 3) : ℝ :=
        p4ElectronicDerivativeWeight S' E.cell.green_eq η (c + y) j p.2.2
      have hW (j : Fin 3) : 0 ≤ W j := by
        unfold W p4ElectronicDerivativeWeight
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hQ : Q y p.2.2 = ∑ j : Fin 3, W j := restoredHessianWeight_eq E η c y p.2.2
      change ENNReal.ofReal (Q y p.2.2 * ‖z p‖ ^ 2) =
        ∑ j : Fin 3, ENNReal.ofReal (W j * ‖z p‖ ^ 2)
      rw [hQ, Finset.sum_mul]
      exact ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hW j) (sq_nonneg _)
    calc
      _ = ∫⁻ p, (∑ j : Fin 3, ENNReal.ofReal
          (p4ElectronicDerivativeWeight S' E.cell.green_eq η (c + y) j p.2.2 *
            ‖z p‖ ^ 2)) ∂μ := lintegral_congr hConvert
      _ = ∑ j : Fin 3, ∫⁻ p, ENNReal.ofReal
          (p4ElectronicDerivativeWeight S' E.cell.green_eq η (c + y) j p.2.2 *
            ‖z p‖ ^ 2) ∂μ := lintegral_finsetSum _ (fun j _ => hMeas j)
      _ ≤ _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hA j)]
        exact Finset.sum_le_sum fun j _ =>
          hMoment j l hl ((Finset.le_sup (Finset.mem_univ j)).trans hL) E d (c + y)
  have hBound (q : SectorConfig n') : (∑ i, ∑ j, (db.d i j q)^2) ≤ C₀ * ∫ y in O, Q y q := by
    have hCont i j d : Continuous (fun y =>
        (partialDeriv j (partialDeriv d (smearChart S' E.cell.green η [(1, 0)] 0))
          (c + y - chartPoint S' c (q i).1))^2) :=
      (((partialDeriv_contDiff j (partialDeriv_contDiff d
        (smearChart_contDiff S' E.cell.green_eq η [(1, 0)] 0))).continuous).comp
          ((continuous_const.add continuous_id).sub continuous_const)).pow 2
    have hI i j d : IntegrableOn (fun y =>
        (partialDeriv j (partialDeriv d (smearChart S' E.cell.green η [(1, 0)] 0))
          (c + y - chartPoint S' c (q i).1))^2) O volume :=
      (hCont i j d).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hSum :
        (∫ y in O, Q y q) = ∑ i : Fin n', ∑ j : Fin 3, ∫ y in O, ∑ d : Fin 3,
          (partialDeriv j (partialDeriv d (smearChart S' E.cell.green η [(1, 0)] 0))
            (c + y - chartPoint S' c (q i).1))^2 := by
      unfold Q restoredHessianWeight
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun d _ => hI i j d)]
      exact Finset.sum_congr rfl fun i _ =>
        integral_finsetSum _ fun j _ => integrable_finsetSum _ fun d _ => hI i j d
    rw [hSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => fieldCutoff_partial_sq_le E η a D c χ hχ
      hT hχ' hOff q i j
  have hQInt (q : SectorConfig n') : IntegrableOn (fun y => Q y q) O volume := by
    unfold Q restoredHessianWeight
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun d _ => (((partialDeriv_contDiff j (partialDeriv_contDiff d
        (smearChart_contDiff S' E.cell.green_eq η [(1, 0)] 0))).continuous.comp
          ((continuous_const.add continuous_id).sub continuous_const)).pow 2)).continuousOn
  let H := fun p : ColumnIndex n' => fun y : Phys => ENNReal.ofReal (Q y p.2.2 * ‖z p‖ ^ 2)
  have hHm : Measurable (Function.uncurry H) :=
    ((hQm.comp (measurable_snd.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul
      (((Lp.stronglyMeasurable z).measurable.norm.pow_const 2).comp measurable_fst)).ennreal_ofReal
  have hVol : volume O ≤ ENNReal.ofReal ((3 * D) ^ 3 * V) := by
    have ha₀ := hη.radius_pos.le
    have hF : volume O ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
    rw [← ENNReal.ofReal_toReal hF]
    apply ENNReal.ofReal_le_ofReal
    change volume.real O ≤ _
    rw [show volume.real O = (2 * D + a) ^ 3 * V by
      simpa [O, V, Phys, finrank_euclideanSpace_fin] using
        (Measure.addHaar_real_closedBall volume (0 : Phys) (r := 2 * D + a) (by positivity))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith) 3) hV
  let J := fun (i : Fin n') (j : Fin 3) (p : ColumnIndex n') =>
    ENNReal.ofReal ((db.d i j p.2.2)^2 * ‖z p‖ ^ 2)
  have hJm i j : Measurable (J i j) :=
    ((((db.d i j).continuous.measurable.comp (measurable_snd.comp measurable_snd)).pow_const 2).mul
      ((Lp.stronglyMeasurable z).measurable.norm.pow_const 2)).ennreal_ofReal
  have hGradEq : ENNReal.ofReal (∑ i, ∑ j, ‖columnMult S' (db.d i j) z‖ ^ 2) =
      ∫⁻ p, ENNReal.ofReal ((∑ i, ∑ j, (db.d i j p.2.2)^2) * ‖z p‖ ^ 2) ∂μ := by
    have hGradSum :
        ENNReal.ofReal (∑ i, ∑ j, ‖columnMult S' (db.d i j) z‖ ^ 2) =
          ∑ i, ∑ j, ∫⁻ p, J i j p ∂μ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun j _ => ofReal_norm_columnMult_sq (db.d i j) z
    have hPointSum (p : ColumnIndex n') :
        ENNReal.ofReal ((∑ i, ∑ j, (db.d i j p.2.2)^2) * ‖z p‖ ^ 2) =
          ∑ i, ∑ j, J i j p := by
      let F (i : Fin n') (j : Fin 3) : ℝ := (db.d i j p.2.2) ^ 2
      let w : ℝ := ‖z p‖ ^ 2
      have hF i j : 0 ≤ F i j := sq_nonneg _
      have hw : 0 ≤ w := sq_nonneg _
      change ENNReal.ofReal ((∑ i, ∑ j, F i j) * w) =
        ∑ i, ∑ j, ENNReal.ofReal (F i j * w)
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
        (fun i _ => mul_nonneg (Finset.sum_nonneg fun j _ => hF i j) hw)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      exact ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hF i j) hw
    calc
      _ = ∑ i, ∑ j, ∫⁻ p, J i j p ∂μ := hGradSum
      _ = ∫⁻ p, (∑ i, ∑ j, J i j p) ∂μ := by
        rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hJm i j)]
        exact Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ (fun j _ => hJm i j)).symm
      _ = _ := lintegral_congr fun p => (hPointSum p).symm
  unfold cutoffGradientSq
  apply (ENNReal.ofReal_le_ofReal_iff (div_nonneg (by dsimp [C]; positivity) hK.le)).mp
  rw [hGradEq]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal C₀ * ∫⁻ y in O, H p y ∂volume ∂μ := by
      apply lintegral_mono
      intro p
      have hq := mul_le_mul_of_nonneg_right (hBound p.2.2) (sq_nonneg ‖z p‖)
      refine (ENNReal.ofReal_le_ofReal hq).trans_eq ?_
      rw [mul_assoc, ENNReal.ofReal_mul hC₀, ← integral_mul_const,
        ofReal_integral_eq_lintegral_ofReal ((hQInt p.2.2).mul_const _)
          (ae_of_all _ fun y => mul_nonneg (hQ₀ y p.2.2) (sq_nonneg _))]
    _ = ENNReal.ofReal C₀ * ∫⁻ y in O, ∫⁻ p, H p y ∂μ ∂volume := by
      rw [lintegral_const_mul'' _ (Measurable.lintegral_prod_right hHm).aemeasurable,
        lintegral_lintegral_swap hHm.aemeasurable]
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal ((3 * D) ^ 3 * V) *
        ENNReal.ofReal (∑ j, A j)) := by
      have hIntegrated :
          (∫⁻ y in O, ∫⁻ p, H p y ∂μ) ≤
            ENNReal.ofReal ((3 * D) ^ 3 * V) * ENNReal.ofReal (∑ j, A j) := by
        calc
          _ ≤ ∫⁻ _ in O, ENNReal.ofReal (∑ j, A j) := lintegral_mono hSingle
          _ = volume O * ENNReal.ofReal (∑ j, A j) := by
            rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
          _ ≤ _ := mul_le_mul' hVol le_rfl
      exact mul_le_mul' le_rfl hIntegrated
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC₀]
      congr 1
      dsimp [C₀, T, C]
      field_simp [hK.ne', hD₀.ne']

end ThermalCrystals.Ground.AveragedRotation
