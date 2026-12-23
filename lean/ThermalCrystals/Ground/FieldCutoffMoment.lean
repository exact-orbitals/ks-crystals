module

public import ThermalCrystals.Ground.OneHoleEvenMomentFieldDerivativeMoment
public import ThermalCrystals.Ground.OneHoleRegularity
public import ThermalCrystals.Ground.OneHoleTraceMoments

/-! # Moment of the differentiated field in the law of the trace -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator Transport LocalEnergy FieldWeightedJets


/-- The sum over the spectators of the squared smeared Hessian kernel at an observation point has a
bounded expectation in the law of the trace, uniformly in the observation point. -/
theorem fieldCutoff_derivative_moment {Λ : Lattice}
    (M : NeutralMotif Λ) (c : Phys) {ρc Z δ : ℝ}
    (hc : OneHoleCentre M c ρc Z) (hδ : 0 < δ) (k : ℕ)
    (η : NeutralSmear) {s b : ℝ} (hη : GreenSmear b η.profile)
    (hsep : ∀ m : Fin 3 → ℤ, m ≠ 0 → 8 * s < ‖fromCoord Λ (fun i => (m i : ℝ))‖)
    (hbs : 2 * b ≤ s) (d : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ,
      ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl)
        (a : Fin (2 * k + 1)) (y : Phys),
      let S := Λ.supercell l hl
      let n := spectators M l
      let z := oneHoleMaskedTrace E c Z δ k a
      (∫⁻ p, ENNReal.ofReal
          (p4ElectronicDerivativeWeight S E.cell.green_eq η y d p.2.2 * ‖z p‖ ^ 2)
        ∂columnMeasure S n) ≤ ENNReal.ofReal C := by
  obtain ⟨C₀, hC₀, hpoint⟩ := evenMoment_derivative_weight_bound Λ η hη hsep hbs d
  obtain ⟨w, hw₀, hwS, hw⟩ :=
    sum_inv_one_add_norm_pow_six_le_grid (r := 1) (by norm_num) hC₀
  obtain ⟨A, L₁, hA, hCount⟩ :=
    oneHole_trace_count_moments M c ρc Z δ hc hδ k
      1 (by norm_num) 1
  obtain ⟨L₂, hFit⟩ := chartFits_supercell Λ (4 * b)
  refine ⟨(∑' m, w m) * A, mul_nonneg (tsum_nonneg hw₀) hA, max L₁ L₂, ?_⟩
  intro l hl hL E a y S n z
  let μ := columnMeasure S n
  let qCount (m : Fin 3 → ℤ) (p : ColumnIndex n) :=
    electronCount (torusBall S (y + scaledGrid 1 m) 1) p.2.2
  let T (m : Fin 3 → ℤ) (p : ColumnIndex n) := (1 + qCount m p) ^ 2 * ‖z p‖ ^ 2
  have hsq : Integrable (fun p : ColumnIndex n => ‖z p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  have hCt (m : Fin 3 → ℤ) : Measurable (qCount m) :=
    (measurable_electronCount (measurableSet_radialCoreBall S _ 1)).comp
      (measurable_snd.comp measurable_snd)
  have hCt₀ m p : 0 ≤ qCount m p := electronCount_nonneg _ _
  have hCtN m p : qCount m p ≤ n := electronCount_le_card _ _
  have hT₀ m p : 0 ≤ T m p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hTI m : Integrable (T m) μ := by
    refine hsq.bdd_mul ((measurable_const.add (hCt m)).pow_const 2).aestronglyMeasurable
      (c := (1 + (n : ℝ)) ^ 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith [hCt₀ m p]) (by linarith [hCtN m p]) 2
  have hTBound m : (∫⁻ p, ENNReal.ofReal (T m p) ∂μ) ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hTI m) (ae_of_all _ (hT₀ m))]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.reduceMul] using
      hCount l hl ((le_max_left _ _).trans hL) E a (y + scaledGrid 1 m)
  have hPoint (p : ColumnIndex n) :
      ENNReal.ofReal (p4ElectronicDerivativeWeight S E.cell.green_eq η y d p.2.2 * ‖z p‖ ^ 2) ≤
        ∑' m, ENNReal.ofReal (w m) * ENNReal.ofReal (T m p) := by
    have hP := (hpoint l hl E.cell.green_eq (hFit l hl ((le_max_right _ _).trans hL)) y
      p.2.2).trans ((hw S y p.2.2).1.trans (hw S y p.2.2).2)
    let V := fun m => w m * (1 + qCount m p) ^ 2
    have hV (m) : 0 ≤ V m := mul_nonneg (hw₀ m) (sq_nonneg _)
    have hVS : Summable V :=
      Summable.of_nonneg_of_le hV
        (fun m => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [hCt₀ m p]) (by linarith [hCtN m p]) 2)
          (hw₀ m)) (hwS.mul_right ((1 + (n : ℝ)) ^ 2))
    calc
      _ ≤ ENNReal.ofReal ((∑' m, V m) * ‖z p‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hP (sq_nonneg _))
      _ = _ := by
        rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
          (fun m => mul_nonneg (hV m) (sq_nonneg _)) (hVS.mul_right _)]
        refine tsum_congr fun m => ?_
        rw [show V m * ‖z p‖ ^ 2 = w m * T m p by simp [V, T, mul_assoc],
          ENNReal.ofReal_mul (hw₀ m)]
  calc
    _ ≤ ∫⁻ p, ∑' m, ENNReal.ofReal (w m) * ENNReal.ofReal (T m p) ∂μ :=
      lintegral_mono hPoint
    _ = ∑' m, ENNReal.ofReal (w m) * ∫⁻ p, ENNReal.ofReal (T m p) ∂μ := by
      have hMeas (m : Fin 3 → ℤ) : AEMeasurable
          (fun p => ENNReal.ofReal (w m) * ENNReal.ofReal (T m p)) μ :=
        aemeasurable_const.mul (hTI m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      exact (lintegral_tsum hMeas).trans (tsum_congr fun m =>
        lintegral_const_mul'' _ (hTI m).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ ≤ ∑' m, ENNReal.ofReal (w m) * ENNReal.ofReal A :=
      tsum_le_tsum fun m => by gcongr; exact hTBound m
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw₀ hwS,
        ← ENNReal.ofReal_mul (tsum_nonneg hw₀)]

end ThermalCrystals.Ground.AveragedRotation
