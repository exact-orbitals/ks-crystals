module

public import ThermalCrystals.Ground.RetainedFirstTagLimit

/-! # Convergence of the first-tag source

The terms of the expansion of the first-tag source are bounded near the origin and converge to
their limits. With the split of the limits this gives all that the limit equation needs from the
source of the first tag (`firstTagLimit`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.RetainedSequence
open Interacting Transport GroundCell AxisBootstrap

/-- Continuous functions on the ball of radius `T` with one bound that converge at each point. -/
private def Converges {d : ℕ} (T : ℝ) (g : ℕ → Chart d → ℂ) (t : Chart d → ℂ) : Prop :=
  (∃ B : ℝ, ∀ᶠ n in atTop, ContinuousOn (g n) (ball 0 T) ∧ ∀ z ∈ ball (0 : Chart d) T,
    ‖g n z‖ ≤ B) ∧ ∀ z ∈ ball (0 : Chart d) T, Tendsto (fun n => g n z) atTop (𝓝 (t z))

private theorem Converges.add {d : ℕ} {T : ℝ} {g h : ℕ → Chart d → ℂ} {t s : Chart d → ℂ}
    (hg : Converges T g t) (hh : Converges T h s) :
    Converges T (fun n z => g n z + h n z) (fun z => t z + s z) := by
  obtain ⟨⟨B, b⟩, l⟩ := hg
  obtain ⟨⟨C, c⟩, m⟩ := hh
  refine ⟨⟨B + C, ?_⟩, fun z hz => (l z hz).add (m z hz)⟩
  filter_upwards [b, c] with n hn hn'
  exact ⟨hn.1.add hn'.1, fun z hz => (norm_add_le _ _).trans (add_le_add (hn.2 z hz) (hn'.2 z hz))⟩

private theorem Converges.sum {d : ℕ} {T : ℝ} {ι : Type*} (s : Finset ι)
    {g : ι → ℕ → Chart d → ℂ} {t : ι → Chart d → ℂ} (h : ∀ i ∈ s, Converges T (g i) (t i)) :
    Converges T (fun n z => ∑ i ∈ s, g i n z) (fun z => ∑ i ∈ s, t i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0, Eventually.of_forall fun n => ⟨continuousOn_const, fun z _ => norm_zero.le⟩⟩,
      fun z _ => tendsto_const_nhds⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}

theorem Word.smoothCoeff_contDiffOn (w : U.Word) (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ)
    (i : Fin (2 * e + 1)) :
    ContDiffOn ℝ 1 (w.smoothCoeff d a e i) (ball 0 ‖U.separation‖) := by
  unfold Word.smoothCoeff
  split_ifs
  · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (w.weight_contDiffOn d a e i).neg
  · exact contDiffOn_const

namespace RetainedChart

variable (P : U.RetainedChart)

private theorem wordCoeff_continuousOn : ∀ᶠ n in atTop, ∀ w : U.Word,
    ContinuousOn (P.wordCoeff n w) (ball 0 (‖U.separation‖ / 2)) := by
  obtain ⟨C, _, bound⟩ := P.greenLift_bounds
  filter_upwards [bound] with n hn w
  obtain ⟨b, k, ι⟩ := w
  cases b
  · exact continuousOn_const
  · have near {y : Phys} (hy : y ∈ ball (0 : Phys) (‖U.separation‖ / 2)) :
        U.separation + y ∈ ball U.separation (‖U.separation‖ / 2) := by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
    have shift : Continuous fun y : Phys => U.separation + y := continuous_const.add continuous_id
    have jet : ContinuousOn (fun y => iteratedFDeriv ℝ (k + 1) (P.greenLift n) (U.separation + y))
        (ball 0 (‖U.separation‖ / 2)) := fun y hy =>
      (ContinuousAt.comp (f := fun y : Phys => U.separation + y)
        ((hn _ (near hy)).1.iteratedFDeriv_right (m := 0)
          (by exact_mod_cast le_top)).continuousAt shift.continuousAt).continuousWithinAt
    have eval := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k + 1) => Phys) ℝ
      (unitVecs ι)).continuous.comp_continuousOn jet).const_smul ((-1 : ℝ) ^ ((k : ℕ) + 1))
    exact eval.congr fun y hy =>
      pairCoeff_eq (Nat.succ_ne_zero _) ((hn _ (near hy)).1.of_le (by simp)) ι

private theorem expansionTerm_converges (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) (w : U.Word)
    {e : ℕ} (he : e ≤ U.q + 2) (i : Fin (2 * e + 1)) {T : ℝ} (hT1 : T ≤ 1)
    (hTs : T ≤ ‖U.separation‖ / 2) :
    Converges T (fun n => P.expansionTerm n d a τ w e i) (P.limitTerm d a τ w e i) := by
  obtain ⟨D, hD, coeff⟩ := P.wordCoeff_bounded
  obtain ⟨A, hA, modes⟩ := P.modeValue_bound
  obtain ⟨B, hB, test⟩ := P.testColumn_bound (w.test τ)
  have near {z : Chart d} (hz : z ∈ ball (0 : Chart d) T) : ‖z.2‖ < ‖U.separation‖ / 2 :=
    (norm_snd_le z).trans_lt ((mem_ball_zero_iff.mp hz).trans_le hTs)
  have pull (n : ℕ) (z : Chart d) : inner ℂ (P.testColumn n (w.test τ)) (P.gauge e ‖z.1‖ z.2 •
      P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2)) =
      (P.gauge e ‖z.1‖ z.2 : ℂ) * inner ℂ (P.testColumn n (w.test τ))
        (P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2)) :=
    inner_ofReal_smul_right _ _ _
  refine ⟨⟨D * |harmonicMonomialCoupling d a w.directions e i| * (B * A), ?_⟩, fun z hz => ?_⟩
  · filter_upwards [coeff, P.wordCoeff_continuousOn] with n hn cont
    refine ⟨?_, fun z hz => ?_⟩
    · unfold expansionTerm
      simp only [pull]
      refine (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.mul
        ((cont w).comp continuous_snd.continuousOn fun z hz => mem_ball_zero_iff.mpr (near hz))).mul
          continuousOn_const).mul (continuous_fst.norm.pow _).continuousOn)).mul ?_
      exact (Complex.continuous_ofReal.comp (P.gauge_continuous d e)).continuousOn.mul
        (((innerSL ℂ (P.testColumn n (w.test τ))).continuous.comp
          ((P.modeValue_continuous n he i).comp (axis_continuous d e))).continuousOn)
    · have small : ‖z.1‖ ≤ 1 := (norm_fst_le z).trans ((mem_ball_zero_iff.mp hz).le.trans hT1)
      have fact : |(Nat.factorial w.order : ℝ)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _))
      rw [expansionTerm, pull, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.gauge_nonneg _ _ _),
        abs_of_nonneg (by positivity : 0 ≤ ‖z.1‖ ^ (w.order + e - d))]
      have pair : ‖(inner ℂ (P.testColumn n (w.test τ))
          (P.toModeChart.modeValue n e i (EuclideanSpace.single 0 ‖z.1‖, z.2)) : ℂ)‖ ≤ B * A :=
        (norm_inner_le_norm _ _).trans (mul_le_mul (test n) (modes n e he i _) (norm_nonneg _) hB)
      have first : |(Nat.factorial w.order : ℝ)⁻¹| * |P.wordCoeff n w z.2| ≤ D :=
        (mul_le_of_le_one_left (abs_nonneg _) fact).trans (hn w _ (near hz))
      have power : ‖z.1‖ ^ (w.order + e - d) ≤ 1 := pow_le_one₀ (norm_nonneg _) small
      have gauge := P.gauge_le_one e (norm_nonneg z.1) z.2
      calc _ ≤ D * |harmonicMonomialCoupling d a w.directions e i| * 1 * (1 * (B * A)) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right first (abs_nonneg _)) power
              (by positivity) (by positivity)) (mul_le_mul gauge pair (norm_nonneg _) zero_le_one)
              (mul_nonneg (P.gauge_nonneg _ _ _) (norm_nonneg _)) (by positivity)
        _ = _ := by ring
  · have value := (tendstoLocallyUniformlyOn_univ.mpr
      (P.value_tendsto e he i (w.test τ))).tendsto_at
        (mem_univ ((EuclideanSpace.single 0 ‖z.1‖ : MixedSobolev.PartialWaveSpace e), z.2))
    have weight := (((P.wordCoeff_tendsto w (near hz)).const_mul
      (Nat.factorial w.order : ℝ)⁻¹).mul_const (harmonicMonomialCoupling d a w.directions e i)).mul_const
        (‖z.1‖ ^ (w.order + e - d))
    have h := ((Complex.continuous_ofReal.tendsto _).comp weight).mul
      (value.const_mul (P.gauge e ‖z.1‖ z.2 : ℂ))
    rw [limitTerm, radialMode_eq, Complex.real_smul]
    exact h.congr fun n => congrArg (_ * ·) (pull n z).symm

private theorem firstTagSource_measurable (n : ℕ) {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1))
    (τ : TestIndex) {T : ℝ} (hT : T ≤ P.r) :
    AEStronglyMeasurable (P.firstTagSource n d a τ) (volume.restrict (ball 0 T)) := by
  have J := P.jets n d (by omega) a
  have source := (J.source_jet.memLp [] [] (Nat.zero_le _) (Nat.zero_le _)).aestronglyMeasurable
  have pair := ((innerSL ℂ (P.testColumn n τ)).continuous.comp_aestronglyMeasurable source).restrict
    (s := ball (0 : Chart d) T)
  refine ((P.gauge_continuous d d).aestronglyMeasurable.smul pair).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae J.source_eq] with z hz eq
  have small := (mem_ball_zero_iff.mp hz).trans_le hT
  have value := eq (mem_ball_zero_iff.mpr ((norm_fst_le z).trans_lt small))
    (mem_ball_zero_iff.mpr ((norm_snd_le z).trans_lt small))
  refine congrArg (fun v : ℂ => P.gauge d ‖z.1‖ z.2 • v) ?_
  refine (congrArg (inner ℂ (P.testColumn n τ)) value).trans ?_
  rw [← symbolMult_symm]
  exact congrArg (inner ℂ · _) (P.test_mask n τ)

private theorem limit_sum {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex)
    (z : Chart d) : ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1),
      (-P.limitTerm d a τ w e i z -
        w.smoothCoeff d a e i z.2 * P.radialMode e i (w.test τ) ‖z.1‖ z.2 -
          couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1))
            (P.leadingCoeff d a τ w e i) z) =
      -(∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1),
        P.limitTerm d a τ w e i z) -
      ∑ m : U.Word × Σ e : Fin (U.q + 1), Fin (2 * e + 1),
        m.1.smoothCoeff d a m.2.1 m.2.2 z.2 *
          P.radialMode m.2.1 m.2.2 (m.1.test τ) ‖z.1‖ z.2 -
      couplingSource d (twoHoleKappa (centreCharge M c) (U.q + 1)) (P.firstTagLeading d a τ) z := by
  have smooth : ∑ m : U.Word × Σ e : Fin (U.q + 1), Fin (2 * e + 1),
      m.1.smoothCoeff d a m.2.1 m.2.2 z.2 * P.radialMode m.2.1 m.2.2 (m.1.test τ) ‖z.1‖ z.2 =
      ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3), ∑ i : Fin (2 * e + 1),
        w.smoothCoeff d a e i z.2 * P.radialMode e i (w.test τ) ‖z.1‖ z.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    have high (e : ℕ) (he : U.q < e) : ∑ i : Fin (2 * e + 1),
        w.smoothCoeff d a e i z.2 * P.radialMode e i (w.test τ) ‖z.1‖ z.2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [Word.smoothCoeff, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, high _ (by omega), high _ (by omega),
      add_zero, add_zero, Fintype.sum_sigma]
    exact Fin.sum_univ_eq_sum_range (fun e => ∑ i : Fin (2 * e + 1),
      w.smoothCoeff d a e i z.2 * P.radialMode e i (w.test τ) ‖z.1‖ z.2) (U.q + 1)
  rw [smooth]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, couplingSource, firstTagLeading,
    Finset.smul_sum]

private theorem firstTagLeading_continuousOn (d : ℕ) (a : Fin (2 * d + 1)) (τ : TestIndex) :
    ContinuousOn (P.firstTagLeading d a τ) (ball 0 ‖U.separation‖) := by
  refine continuousOn_finsetSum _ fun w _ => continuousOn_finsetSum _ fun e he =>
    continuousOn_finsetSum _ fun i _ => ?_
  unfold leadingCoeff
  split_ifs
  · have trace : Continuous fun y : Phys => P.value e i (w.test τ) (0, y) :=
      (P.value_continuous e (Nat.le_of_lt_succ (Finset.mem_range.mp he)) i _).comp
        (continuous_const.prodMk continuous_id)
    have gauge : Continuous fun y : Phys => Real.exp (-(centreCharge M U.nucleus * ‖y‖)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_norm).neg
    exact (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
      (w.weight_contDiffOn d a e i).continuousOn)).mul (gauge.smul trace).continuousOn
  · exact continuousOn_const

/-- **The first-tag source in the limit.** The function `K` of the leading term may be given by any
expression that agrees with `firstTagLeading` near the origin. -/
theorem firstTagLimit {d : ℕ} (hd : d ≤ U.q) (a : Fin (2 * d + 1)) (τ : TestIndex) {K : Phys → ℂ}
    (hK : ∀ y, ‖y‖ < ‖U.separation‖ → K y = P.firstTagLeading d a τ y) :
    P.FirstTagLimit d a τ K := by
  obtain ⟨L, hL, hL1, expansion⟩ := P.firstTag_expansion
  obtain ⟨C, hC, error⟩ := expansion d hd a τ
  have sep : 0 < ‖U.separation‖ := norm_pos_iff.mpr U.separation_ne_zero
  let T := min (min L P.r) (‖U.separation‖ / 2)
  have hT : 0 < T := lt_min (lt_min hL P.r_pos) (half_pos sep)
  have hTL : T ≤ L := (min_le_left _ _).trans (min_le_left _ _)
  have hTr : T ≤ P.r := (min_le_left _ _).trans (min_le_right _ _)
  have hTs : T ≤ ‖U.separation‖ / 2 := min_le_right _ _
  have hTs' : T < ‖U.separation‖ := hTs.trans_lt (half_lt_self sep)
  let t := fun z : Chart d => ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3),
    ∑ i : Fin (2 * e + 1), P.limitTerm d a τ w e i z
  let g := fun n (z : Chart d) => ∑ w : U.Word, ∑ e ∈ Finset.range (U.q + 3),
    ∑ i : Fin (2 * e + 1), P.expansionTerm n d a τ w e i z
  let S := fun z : Chart d => ∑ m : U.Word × Σ e : Fin (U.q + 1), Fin (2 * e + 1),
    m.1.smoothCoeff d a m.2.1 m.2.2 z.2 * P.radialMode m.2.1 m.2.2 (m.1.test τ) ‖z.1‖ z.2
  let κ := twoHoleKappa (centreCharge M c) (U.q + 1)
  have lead {z : Chart d} (hz : z ∈ ball (0 : Chart d) T) :
      couplingSource d κ K z = couplingSource d κ (P.firstTagLeading d a τ) z :=
    congrArg (fun v => -((FactorizedCorner.degreeTwoCoeff (2 * d + 3) * ‖z.1‖ ^ 2 *
      Real.exp (-(κ * ‖z.1‖))) • v))
      (hK _ ((norm_snd_le z).trans_lt ((mem_ball_zero_iff.mp hz).trans hTs')))
  have small : SmallError T (fun z => -t z - S z - couplingSource d κ K z) := by
    refine (SmallError.sum Finset.univ fun w _ => SmallError.sum (Finset.range (U.q + 3))
      fun e he => SmallError.sum Finset.univ fun i _ => P.limitTerm_split hd a τ w
        (Nat.le_of_lt_succ (Finset.mem_range.mp he)) i hT (hTL.trans hL1) hTr hTs').congr hT
          fun z hz => ?_
    rw [lead hz]
    exact (P.limit_sum hd a τ z).symm
  have converges : Converges T g t := Converges.sum _ fun w _ => Converges.sum _ fun e he =>
    Converges.sum _ fun i _ => P.expansionTerm_converges d a τ w
      (Nat.le_of_lt_succ (Finset.mem_range.mp he)) i (hTL.trans hL1) hTs
  obtain ⟨⟨A, bounded⟩, limit⟩ := converges
  obtain ⟨contR, ⟨B, boundR⟩, oddR⟩ := small
  have smooth (m : U.Word × Σ e : Fin (U.q + 1), Fin (2 * e + 1)) :
      ContDiffOn ℝ 1 (m.1.smoothCoeff d a m.2.1 m.2.2) (ball 0 T) :=
    (m.1.smoothCoeff_contDiffOn d a m.2.1 m.2.2).mono (ball_subset_ball hTs'.le)
  have contK : ContinuousOn K (ball 0 T) :=
    ((P.firstTagLeading_continuousOn d a τ).congr fun y hy => hK y (mem_ball_zero_iff.mp hy)).mono
      (ball_subset_ball hTs'.le)
  refine ⟨T, hT, U.Word × Σ e : Fin (U.q + 1), Fin (2 * e + 1), inferInstance, fun m => m.2.1,
    fun m => m.2.2, fun m => m.1.test τ, fun m => m.1.smoothCoeff d a m.2.1 m.2.2,
    fun z => -t z - S z - couplingSource d κ K z, max (max A C) B, fun n z => -g n z,
    fun m => Nat.le_of_lt_succ m.2.1.2, smooth, contK, contR, fun z hz => ?_, oddR, ?_, ?_⟩
  · exact (boundR z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (radius_nonneg z) _))
  · filter_upwards [bounded, error] with n hn he
    refine ⟨P.firstTagSource_measurable n hd a τ hTr,
      (hn.1.aestronglyMeasurable measurableSet_ball).neg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae he] with z hz near
    have inside := (mem_ball_zero_iff.mp hz).trans_le hTL
    refine ⟨?_, ?_⟩
    · rw [norm_neg]
      exact (hn.2 z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [sub_neg_eq_add]
      refine (near ((norm_fst_le z).trans_lt inside) ((norm_snd_le z).trans_lt inside)).trans ?_
      exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
        (pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le z).trans (norm_le_radius z)) 5)
        (by positivity) (hC.trans ((le_max_right _ _).trans (le_max_left _ _)))
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have h := (limit z hz).neg
    have eq : -t z = S z + (-t z - S z - couplingSource d κ K z) + couplingSource d κ K z := by
      ring
    exact eq ▸ h

end RetainedChart
end ThermalCrystals.Ground.RetainedSequence
