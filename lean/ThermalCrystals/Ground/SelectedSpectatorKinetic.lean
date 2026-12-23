module

public import ThermalCrystals.Ground.SelectedSpectatorBound
public import ThermalCrystals.Ground.SelectedSpectatorWeight
public import ThermalCrystals.L2Norm
public import ThermalCrystals.WeightedTaggedHessianBound

/-! # The weighted kinetic energy of a masked trace on a patch

The equation of the trace is tested with the squared weights of the spectators. The form
bound for one selected spectator controls the kinetic energy of each weighted vector, and
the localization errors are local counts. The sum over the spectators bounds the kinetic
energy on a patch with one factor of the count.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier LocalEnergy RadialCountCutoff Transport

variable {S : Lattice} {n : ℕ} {P : WeightedDerivatives.Profile S} {A : ℝ}

/-- On the patch where the profile is one, the weighted vectors control the gradient with
one factor of the count. -/
theorem count_mul_gradient_le (hP : ProfileBound P A) {B : Set Cell}
    (hB : ∀ θ ∈ B, P.val θ = 1) (v : SpaceSpinL2 S n) (hv : sectorMemH2 S v) :
    ∀ᵐ q ∂fermionConfigMeasure S n, (1 + electronCount B q) *
        ∑ i, B.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S v i d q‖ ^ 2 ≤
      2 * ∑ i, ∑ d : Fin 3,
        ‖hardySectorGradient S (mult S (selectedWeight P i) v) i d q‖ ^ 2 := by
  have rule : ∀ᵐ q ∂fermionConfigMeasure S n, ∀ i : Fin n, ∀ d : Fin 3,
      hardySectorGradient S (mult S (selectedWeight P i) v) i d q =
        ((selectedWeightJet hP i).d i d q : ℂ) * v q +
          (selectedWeight P i q : ℂ) * hardySectorGradient S v i d q := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun d => ?_
    have e : hardySectorGradient S (mult S (selectedWeight P i) v) i d =
        mult S ((selectedWeightJet hP i).d i d) v +
          mult S (selectedWeight P i) (hardySectorGradient S v i d) :=
      (directional_product S (selectedWeightJet hP i) v hv i d).1
    have h : ⇑(hardySectorGradient S (mult S (selectedWeight P i) v) i d) =ᵐ[
        fermionConfigMeasure S n] ⇑(mult S ((selectedWeightJet hP i).d i d) v +
          mult S (selectedWeight P i) (hardySectorGradient S v i d)) := by rw [e]
    filter_upwards [h, Lp.coeFn_add (mult S ((selectedWeightJet hP i).d i d) v)
        (mult S (selectedWeight P i) (hardySectorGradient S v i d)),
      mult_ae S ((selectedWeightJet hP i).d i d) v,
      mult_ae S (selectedWeight P i) (hardySectorGradient S v i d)] with q h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.add_apply, h₃, h₄]
  filter_upwards [rule] with q hq
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : (q i).1 ∈ B
  · have one := hB _ hi
    have h1 := hP.otherCount_ge_one i q
    have count : 1 + electronCount B q ≤ 2 * otherCount P.val i q := by
      have : electronCount B q ≤ otherCount P.val i q := by
        rw [electronCount_eq_sum, otherCount_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i), indicator_of_mem hi]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
        by_cases hj : (q j).1 ∈ B
        · rw [indicator_of_mem hj, hB _ hj]
        · rw [indicator_of_notMem hj]
          exact hP.nonneg _
      linarith
    rw [indicator_of_mem hi, one_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [hq i d, selectedWeightJet_self, hP.d_eq_zero one, zero_mul, Complex.ofReal_zero,
      zero_mul, zero_add, selectedWeight_apply, one, one_mul, norm_mul, Complex.norm_real,
      mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right count (sq_nonneg _)
  · rw [indicator_of_notMem hi, zero_mul, mul_zero]
    positivity

private theorem sum_integral_le {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
    {f : ι → α → ℝ} {g : α → ℝ} (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ∑ i, f i x ≤ g x) : ∑ i, ∫ x, f i x ∂μ ≤ ∫ x, g x ∂μ := by
  rw [← integral_finsetSum _ fun i _ => hf i]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => hf i) hg h

/-- Summation over the spectators: a bound for each weighted vector gives the weighted
kinetic energy on the patch. -/
theorem patch_kinetic_of_selected (hP : ProfileBound P A) (hA : 0 ≤ A) {B U V : Set Cell}
    (hB : ∀ θ ∈ B, P.val θ = 1) (hU : MeasurableSet U) (hPU : ∀ θ, θ ∉ U → P.val θ = 0)
    (hV : MeasurableSet V) {h : Rep n}
    (h01 : ∀ q, 0 ≤ h q ∧ h q ≤ 1) {m C : ℝ} (hC : 0 ≤ C)
    (w F : SpaceSpinL2 S n) (hw : sectorMemH2 S (mult S h w))
    (key : ∀ i : Fin n, (1 / 4 : ℝ) *
        ∑ d : Fin 3, ‖hardySectorGradient S (mult S (selectedWeight P i * h) w) i d‖ ^ 2 ≤
      (∫ q, selectedWeight P i q ^ 2 * (‖w q‖ * ‖F q‖) ∂fermionConfigMeasure S n) +
        ((∑ j, ∑ d : Fin 3, ‖mult S ((selectedWeightJet hP i).d j d) w‖ ^ 2) +
          3 * m ^ 2 * ∫ q, selectedWeight P i q ^ 2 * ((1 + electronCount V q) * ‖w q‖ ^ 2)
            ∂fermionConfigMeasure S n) +
        C * ∫ q, (1 + electronCount U q) ^ 2 * ‖mult S (selectedWeight P i * h) w q‖ ^ 2
          ∂fermionConfigMeasure S n) :
    ∫⁻ q, ENNReal.ofReal ((1 + electronCount B q) *
        ∑ i, B.indicator (fun _ => (1 : ℝ)) (q i).1 *
          ∑ d : Fin 3, ‖hardySectorGradient S (mult S h w) i d q‖ ^ 2)
        ∂fermionConfigMeasure S n ≤
      ENNReal.ofReal (8 * (1 / 2 + 2 * A + 3 * m ^ 2 + C) *
          ∫ q, (1 + electronCount U q) ^ 4 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n) +
        ENNReal.ofReal (24 * m ^ 2 *
          ∫ q, (1 + electronCount V q) ^ 4 * ‖w q‖ ^ 2 ∂fermionConfigMeasure S n) +
        ENNReal.ofReal (4 * ‖F‖ ^ 2) := by
  classical
  let μ := fermionConfigMeasure S n
  let G (i : Fin n) := selectedWeight P i
  let X (q : SectorConfig n) := 1 + electronCount U q
  let Y (q : SectorConfig n) := 1 + electronCount V q
  let T (q : SectorConfig n) := 1 + ∑ j, P.val (q j).1
  have hX (q) : 1 ≤ X q := le_add_of_nonneg_right (electronCount_nonneg U q)
  have hY (q) : 1 ≤ Y q := le_add_of_nonneg_right (electronCount_nonneg V q)
  have hT (q) : 0 ≤ T q := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => hP.nonneg _)
  have hTX (q) : T q ≤ X q := by
    refine add_le_add le_rfl ?_
    rw [electronCount_eq_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : (q j).1 ∈ U
    · rw [indicator_of_mem hj]
      exact hP.le_one _
    · rw [indicator_of_notMem hj, hPU _ hj]
  have hTX2 (q) : T q ^ 2 ≤ X q ^ 2 := pow_le_pow_left₀ (hT q) (hTX q) 2
  have hX24 (q) : X q ^ 2 ≤ X q ^ 4 := pow_le_pow_right₀ (hX q) (by norm_num)
  have weights (q) : ∑ i, G i q ^ 2 ≤ X q ^ 2 := (sum_selectedWeight_sq_le hP q).trans (hTX2 q)
  have sq (v : SpaceSpinL2 S n) : Integrable (fun q => ‖v q‖ ^ 2) μ :=
    (Lp.memLp v).integrable_norm_pow (by norm_num)
  have iX : Integrable (fun q => X q ^ 4 * ‖w q‖ ^ 2) μ := integrable_count_pow _ hU 4 w
  have iY : Integrable (fun q => Y q ^ 4 * ‖w q‖ ^ 2) μ := integrable_count_pow _ hV 4 w
  have bounded (g : Rep n) {f : SectorConfig n → ℝ} (hf : Integrable f μ) :
      Integrable (fun q => g q ^ 2 * f q) μ := by
    refine hf.bdd_mul (c := ‖g‖ ^ 2) (g.continuous.pow 2).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (g.norm_coe_le_norm q) 2
  -- The four terms, summed over the spectators.
  have h₁ : ∑ i, ∫ q, G i q ^ 2 * (‖w q‖ * ‖F q‖) ∂μ ≤
      ∫ q, ((1 / 2 : ℝ) * (X q ^ 4 * ‖w q‖ ^ 2) + (1 / 2 : ℝ) * ‖F q‖ ^ 2) ∂μ := by
    refine sum_integral_le (fun i => bounded _ ((Lp.memLp w).norm.integrable_mul
      (Lp.memLp F).norm)) ((iX.const_mul _).add ((sq F).const_mul _)) (ae_of_all _ fun q => ?_)
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (weights q) (by positivity)).trans ?_
    nlinarith [sq_nonneg (X q ^ 2 * ‖w q‖ - ‖F q‖)]
  have h₂ : ∑ i, ∑ j, ∑ d : Fin 3, ‖mult S ((selectedWeightJet hP i).d j d) w‖ ^ 2 ≤
      ∫ q, 2 * A * (X q ^ 4 * ‖w q‖ ^ 2) ∂μ := by
    have e (i) : ∑ j, ∑ d : Fin 3, ‖mult S ((selectedWeightJet hP i).d j d) w‖ ^ 2 =
        ∫ q, (∑ j, ∑ d : Fin 3, (selectedWeightJet hP i).d j d q ^ 2) * ‖w q‖ ^ 2 ∂μ := by
      simp only [norm_sq_mult, Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun d _ =>
        integrable_symbol_sq _ w]
      exact Finset.sum_congr rfl fun j _ => (integral_finsetSum _ fun d _ =>
        integrable_symbol_sq _ w).symm
    simp only [e]
    refine sum_integral_le (fun i => ?_) (iX.const_mul _) (ae_of_all _ fun q => ?_)
    · simp only [Finset.sum_mul]
      exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun d _ =>
        integrable_symbol_sq _ w
    · rw [← Finset.sum_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((sum_selectedWeightJet_sq_le hP hA q).trans ?_)
        (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left ((hTX2 q).trans (hX24 q)) (by positivity)
  have h₃ : ∑ i, ∫ q, G i q ^ 2 * (Y q * ‖w q‖ ^ 2) ∂μ ≤
      ∫ q, (X q ^ 4 * ‖w q‖ ^ 2 + Y q ^ 4 * ‖w q‖ ^ 2) ∂μ := by
    refine sum_integral_le (fun i => bounded _ (by
      simpa only [pow_one] using integrable_count_pow _ hV 1 w)) (iX.add iY)
      (ae_of_all _ fun q => ?_)
    rw [← Finset.sum_mul, ← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hy : Y q ^ 2 ≤ Y q ^ 4 := pow_le_pow_right₀ (hY q) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right (weights q) (zero_le_one.trans (hY q))
    nlinarith [sq_nonneg (X q ^ 2 - Y q), sq_nonneg (X q ^ 2), sq_nonneg (Y q)]
  have h₄ : ∑ i, ∫ q, X q ^ 2 * ‖mult S (G i * h) w q‖ ^ 2 ∂μ ≤
      ∫ q, X q ^ 4 * ‖w q‖ ^ 2 ∂μ := by
    refine sum_integral_le (fun i => integrable_count_pow _ hU 2 _) iX ?_
    filter_upwards [ae_all_iff.2 fun i => mult_ae S (G i * h) w] with q hq
    have each (i) : X q ^ 2 * ‖mult S (G i * h) w q‖ ^ 2 ≤
        X q ^ 2 * ‖w q‖ ^ 2 * G i q ^ 2 := by
      rw [hq i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      change X q ^ 2 * ((G i q * h q) ^ 2 * ‖w q‖ ^ 2) ≤ _
      have hh : h q ^ 2 ≤ 1 := pow_le_one₀ (h01 q).1 (h01 q).2
      calc X q ^ 2 * ((G i q * h q) ^ 2 * ‖w q‖ ^ 2)
          = X q ^ 2 * ‖w q‖ ^ 2 * G i q ^ 2 * h q ^ 2 := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hh
    refine (Finset.sum_le_sum fun i _ => each i).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ X q ^ 2 * ‖w q‖ ^ 2 * X q ^ 2 :=
          mul_le_mul_of_nonneg_left (weights q) (by positivity)
      _ = _ := by ring
  have total := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  rw [integral_add (iX.const_mul _) ((sq F).const_mul _), integral_const_mul,
    integral_const_mul, integral_norm_sq_Lp] at h₁
  rw [integral_const_mul] at h₂
  rw [integral_add iX iY] at h₃
  have h₃' := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3 * m ^ 2 by positivity)
  have h₄' := mul_le_mul_of_nonneg_left h₄ hC
  -- The weighted vectors control the patch.
  have i₅ : Integrable (fun q => 2 * ∑ i, ∑ d : Fin 3,
      ‖hardySectorGradient S (mult S (G i) (mult S h w)) i d q‖ ^ 2) μ :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ => sq _).const_mul 2
  have e₅ : ∫ q, 2 * ∑ i, ∑ d : Fin 3,
      ‖hardySectorGradient S (mult S (G i) (mult S h w)) i d q‖ ^ 2 ∂μ =
        2 * ∑ i, ∑ d : Fin 3, ‖hardySectorGradient S (mult S (G i * h) w) i d‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ => sq _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun d _ => sq _]
    simp only [μ, integral_norm_sq_Lp, mult_mul]
  have nn : 0 ≤ ∫ q, X q ^ 4 * ‖w q‖ ^ 2 ∂μ := integral_nonneg fun q => by positivity
  have nnY : 0 ≤ ∫ q, Y q ^ 4 * ‖w q‖ ^ 2 ∂μ := integral_nonneg fun q => by
    have := hY q
    positivity
  refine (lintegral_mono_ae ((count_mul_gradient_le hP hB _ hw).mono fun q hq =>
    ENNReal.ofReal_le_ofReal hq)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal i₅ (ae_of_all _ fun q => by positivity), e₅,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  change _ ≤ 8 * (1 / 2 + 2 * A + 3 * m ^ 2 + C) * (∫ q, X q ^ 4 * ‖w q‖ ^ 2 ∂μ) +
    24 * m ^ 2 * (∫ q, Y q ^ 4 * ‖w q‖ ^ 2 ∂μ) + 4 * ‖F‖ ^ 2
  linarith

/-- A multiplier that is invariant under a permutation keeps the sign of the vector. -/
theorem fermionPerm_mult {g : Rep n} {τ : Equiv.Perm (Fin n)} (hg : ∀ q, g (q ∘ τ) = g q)
    {w : SpaceSpinL2 S n} (hw : w ∈ FermionSpace S n) :
    fermionPerm S τ (mult S g w) = ((Equiv.Perm.sign τ : ℤ) : ℂ) • mult S g w := by
  apply Lp.ext
  have e : ⇑(fermionPerm S τ w) =ᵐ[fermionConfigMeasure S n]
      ⇑(((Equiv.Perm.sign τ : ℤ) : ℂ) • w) := by rw [(mem_fermionSpace w).1 hw τ]
  filter_upwards [fermionPerm_apply_ae τ (mult S g w), fermionPerm_apply_ae τ w, e,
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) (mult S g w),
    Lp.coeFn_smul ((Equiv.Perm.sign τ : ℤ) : ℂ) w, mult_ae S g w,
    (perm_preserving S τ).quasiMeasurePreserving.ae (mult_ae S g w)] with q h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, h₇, hg, ← h₂, h₃, h₅, h₄, Pi.smul_apply, Pi.smul_apply, h₆, smul_eq_mul, smul_eq_mul]
  ring

/-- The squared gradient of the cutoff is at most a multiple of the count in its collar. -/
theorem IsCollarMask.sum_sq_le {c : Phys} {r_in r_out M₁ M₂ : ℝ} {h : Rep n}
    {D : Derivatives S h} (data : IsCollarMask S c r_in r_out M₁ M₂ h D)
    (q : SectorConfig n) :
    ∑ i, ∑ d : Fin 3, D.d i d q ^ 2 ≤
      3 * M₁ ^ 2 * (1 + electronCount (torusBall S c r_out) q) := by
  have each (i : Fin n) (d : Fin 3) : D.d i d q ^ 2 ≤
      M₁ ^ 2 * (torusBall S c r_out).indicator (fun _ => (1 : ℝ)) (q i).1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (data.d_le i d q) 2
    rw [sq_abs] at h
    refine h.trans_eq ?_
    by_cases hi : (q i).1 ∈ torusBall S c r_out
    · rw [indicator_of_mem hi, mul_one, mul_one]
    · rw [indicator_of_notMem hi, mul_zero, zero_pow two_ne_zero, mul_zero]
  calc _ ≤ ∑ i, ∑ _d : Fin 3,
        M₁ ^ 2 * (torusBall S c r_out).indicator (fun _ => (1 : ℝ)) (q i).1 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => each i d
    _ = 3 * M₁ ^ 2 * electronCount (torusBall S c r_out) q := by
        rw [electronCount_eq_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem tsum_ofReal_of_hasSum {f : ℕ → Fin 2 → ℝ} {s B K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ k σ, 0 ≤ f k σ) (h : HasSum (fun k => ∑ σ, f k σ) s) (hs : s ≤ B) :
    ∑' k, ∑ σ, ENNReal.ofReal (K * f k σ) ≤ ENNReal.ofReal (K * B) := by
  have e (k) : ∑ σ, ENNReal.ofReal (K * f k σ) = ENNReal.ofReal (K * ∑ σ, f k σ) := by
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun σ _ => mul_nonneg hK (hf k σ)]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg hK (Finset.sum_nonneg fun σ _ => hf k σ))
    (h.mul_left K).summable, (h.mul_left K).tsum_eq]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs hK)

private theorem integrable_column_count {U : Set Cell} (hU : MeasurableSet U)
    (u : ColumnSpace S n) :
    Integrable (fun w : ColumnIndex n => (1 + electronCount U w.2.2) ^ 4 * ‖u w‖ ^ 2)
      (columnMeasure S n) := by
  refine ((Lp.memLp u).integrable_norm_pow (by norm_num)).bdd_mul (c := (1 + (n : ℝ)) ^ 4)
    ((((measurable_electronCount hU).comp
      (measurable_snd.comp measurable_snd)).const_add 1).pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  have h0 := electronCount_nonneg U w.2.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (by linarith [electronCount_le_card U w.2.2]) 4

/-- The fourth moment of a count, summed over the slices of a column. -/
theorem tsum_count_moment_le {U : Set Cell} (hU : MeasurableSet U) {C K : ℝ} (hK : 0 ≤ K)
    (u : ColumnSpace S n)
    (hu : ∫ w, (1 + electronCount U w.2.2) ^ 4 * ‖u w‖ ^ 2 ∂columnMeasure S n ≤ C) :
    ∑' k : ℕ, ∑ σ : Fin 2, ENNReal.ofReal (K * ∫ q, (1 + electronCount U q) ^ 4 *
        ‖columnSlice u k σ q‖ ^ 2 ∂fermionConfigMeasure S n) ≤ ENNReal.ofReal (K * C) := by
  refine tsum_ofReal_of_hasSum hK (fun k σ => integral_nonneg fun q => ?_)
    ((hasSum_integral_columnSlices (integrable_column_count hU u)).congr_fun fun k => ?_) hu
  · have := electronCount_nonneg U q
    positivity
  · refine Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
    filter_upwards [columnSlice_ae u k σ] with q hq
    rw [hq]

/-- **Weighted kinetic energy on a patch.** Let `u` solve the one-hole equation with source `F`
outside a ball about `c`, and let `h` be a symmetric cutoff that vanishes when an electron is in
the ball of radius `r_a`. With bounds for the mass of `F` and for the fourth moment of the counts
of `u` on larger balls, the kinetic energy of `h u` on every patch is bounded with one factor of
the count. -/
theorem selected_patch_kinetic_le {Λ : Lattice} (M : NeutralMotif Λ) {a r_a r_in M₁ M₂ : ℝ}
    (ha : 0 < a) (hr_a : 0 < r_a) :
    ∃ R : ℝ, 0 < R ∧ ∀ (C_F C_n : ℝ), 0 ≤ C_n →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (c y₀ : Phys) {r_eq : ℝ}, r_eq < r_a →
        ∀ (h : Rep (spectators M l)) (D : Derivatives (Λ.supercell l hl) h),
          IsCollarMask (Λ.supercell l hl) c r_a r_in M₁ M₂ h D →
          ∀ u F : ColumnSpace (Λ.supercell l hl) (spectators M l),
            SpectatorFormDomain E (reducePosition (Λ.supercell l hl) c) u →
            LocalHoleWeakEquation E c r_eq u F → ‖F‖ ≤ C_F →
            (∀ y : Phys, ∫ w, (1 + electronCount (torusBall (Λ.supercell l hl) y R) w.2.2) ^ 4 *
                ‖u w‖ ^ 2 ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤ C_n) →
            ∑' k : ℕ, ∑ σ : Fin 2, ∫⁻ q, ENNReal.ofReal
                ((1 + electronCount (torusBall (Λ.supercell l hl) y₀ a) q) *
                  ∑ i : Fin (spectators M l),
                    (torusBall (Λ.supercell l hl) y₀ a).indicator (fun _ => (1 : ℝ)) (q i).1 *
                    ∑ d : Fin 3, ‖hardySectorGradient (Λ.supercell l hl)
                      (mult (Λ.supercell l hl) h (columnSlice u k σ)) i d q‖ ^ 2)
                ∂fermionConfigMeasure (Λ.supercell l hl) (spectators M l) ≤
              ENNReal.ofReal C := by
  classical
  obtain ⟨δ, r_η, η, hη, hδ, hsep, hrδ, hra⟩ := exists_smear_radius Λ ha
  obtain ⟨A₀, hA₀, prof⟩ := profileBound_count
  obtain ⟨C, hC, R₁, hR₁, L₁, bound⟩ := selected_kinetic_le M hr_a (show 0 < 2 * a by positivity)
  obtain ⟨L₂, fit⟩ := chartFits_supercell Λ (8 * a)
  let R := max (max R₁ (2 * a)) r_in
  have hR : 0 < R := hR₁.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  let A := A₀ / a ^ 2
  have hA : 0 ≤ A := by positivity
  let K₁ := 8 * (1 / 2 + 2 * A + 3 * M₁ ^ 2 + C)
  let K₂ := 24 * M₁ ^ 2
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨R, hR, fun C_F C_n hC_n => ⟨K₁ * C_n + K₂ * C_n + 4 * C_F ^ 2, by positivity,
    max L₁ L₂, ?_⟩⟩
  intro l hl large E c y₀ r_eq hr_eq h D data u F dom weak hF count
  let S := Λ.supercell l hl
  let n := spectators M l
  have hfit := fit l hl ((le_max_right _ _).trans large)
  have inj : 2 * a < greenInjectivityRadius S := by
    have := greenInjectivityRadius_gt_of_chartFits hfit
    linarith
  let P := countProfile_cartesian S y₀ ha
  have hP : ProfileBound P A := prof S y₀ ha inj
  let U := torusBall S y₀ R
  have slice (k : ℕ) (σ : Fin 2) :
      ∫⁻ q, ENNReal.ofReal ((1 + electronCount (torusBall S y₀ a) q) *
          ∑ i : Fin n, (torusBall S y₀ a).indicator (fun _ => (1 : ℝ)) (q i).1 *
            ∑ d : Fin 3, ‖hardySectorGradient S (mult S h (columnSlice u k σ)) i d q‖ ^ 2)
          ∂fermionConfigMeasure S n ≤
        ENNReal.ofReal (K₁ * ∫ q, (1 + electronCount U q) ^ 4 * ‖columnSlice u k σ q‖ ^ 2
            ∂fermionConfigMeasure S n) +
          ENNReal.ofReal (K₂ * ∫ q, (1 + electronCount (torusBall S c r_in) q) ^ 4 *
            ‖columnSlice u k σ q‖ ^ 2 ∂fermionConfigMeasure S n) +
          ENNReal.ofReal (4 * ‖columnSlice F k σ‖ ^ 2) := by
    let w := columnSlice u k σ
    let μ := fermionConfigMeasure S n
    let V := jetHoleCoulomb M l hl E.cell.green (reducePosition S c)
    have subU : torusBall S y₀ (2 * a) ⊆ U :=
      image_mono (closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _)))
    have off (θ : Cell) (hθ : θ ∉ torusBall S y₀ (2 * a)) : P.val θ = 0 := by
      have h' := (countProfile_le_window S y₀ ha inj θ).2
      rw [indicator_of_notMem (show θ ∉ countWindow S y₀ a from hθ)] at h'
      exact le_antisymm h' (hP.nonneg θ)
    have plateau (θ : Cell) (hθ : θ ∈ torusBall S y₀ a) : P.val θ = 1 := by
      refine countProfile_plateau S y₀ ha inj θ ?_
      change θ ∈ greenProjection S '' closedBall y₀ (2 * (a / 2))
      rwa [mul_div_cancel₀ a two_ne_zero]
    obtain ⟨hw, -⟩ := slice_memH2_of_localHoleWeakEquation hη hδ hsep hrδ ha hra.le E hfit hr_eq dom
      weak h D data.zero_of_inside k σ
    refine patch_kinetic_of_selected hP hA plateau (measurableSet_radialCoreBall S y₀ R)
      (fun θ hθ => off θ fun h' => hθ (subU h')) (measurableSet_radialCoreBall S c r_in)
      data.mem_Icc hC w (columnSlice F k σ) hw fun i => ?_
    let ψ := selectedWeight P i * h
    have supp (q : SectorConfig n) (hq : electronCount (torusBall S c r_a) q ≠ 0) :
        ψ q = 0 := by
      change selectedWeight P i q * h q = 0
      rw [data.zero_of_inside q hq, mul_zero]
    obtain ⟨hv, int, form⟩ := slice_memH2_of_localHoleWeakEquation hη hδ hsep hrδ ha hra.le E
      hfit hr_eq dom weak ψ (productJet (selectedWeightJet hP i) D) supp k σ
    let v := mult S ψ w
    have low : (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S v i d‖ ^ 2 ≤
        (inner ℂ v (sectorKinOp S v hv)).re + (∫ q, V q * ‖v q‖ ^ 2 ∂μ) -
          E.groundEnergy * ‖v‖ ^ 2 +
          C * ∫ q, (1 + electronCount (torusBall S y₀ R₁) q) ^ 2 * ‖v q‖ ^ 2 ∂μ := by
      refine bound l hl ((le_max_left _ _).trans large) E c y₀ i v hv (fun τ hτ => ?_) ?_ ?_
      · refine fermionPerm_mult (fun q => ?_) (dom.fermion k σ)
        change selectedWeight P i (q ∘ τ) * h (q ∘ τ) = _
        rw [selectedWeight_perm i τ hτ, data.symm]
        rfl
      · filter_upwards [mult_ae S ψ w] with q hq h'
        rw [hq, supp q h', Complex.ofReal_zero, zero_mul]
      · filter_upwards [mult_ae S ψ w] with q hq h'
        rw [hq]
        change ((selectedWeight P i q * h q : ℝ) : ℂ) * w q = 0
        rw [selectedWeight_apply, off _ h', zero_mul, zero_mul, Complex.ofReal_zero, zero_mul]
    have energy : ∫ q, (V q - E.groundEnergy) * ‖v q‖ ^ 2 ∂μ =
        (∫ q, V q * ‖v q‖ ^ 2 ∂μ) - E.groundEnergy * ‖v‖ ^ 2 := by
      have i₁ : Integrable (fun q => E.groundEnergy * ‖v q‖ ^ 2) μ :=
        (integrable_norm_sq_Lp v).const_mul _
      have i₂ : Integrable (fun q => V q * ‖v q‖ ^ 2) μ :=
        (int.add i₁).congr (ae_of_all _ fun q => by simp only [Pi.add_apply]; ring)
      simp only [sub_mul]
      rw [integral_sub i₂ i₁, integral_const_mul, integral_norm_sq_Lp]
    have form' : (sectorKin S v v).re + (∫ q, (V q - E.groundEnergy) * ‖v q‖ ^ 2 ∂μ) =
        (inner ℂ v (mult S ψ (columnSlice F k σ))).re + (1 / 2 : ℝ) * ∑ j, ∑ d : Fin 3,
          ‖mult S ((productJet (selectedWeightJet hP i) D).d j d) w‖ ^ 2 := form
    rw [re_sectorKin_eq v hv, energy] at form'
    have h₁ := source_pairing_le (selectedWeight P i) h data.mem_Icc w (columnSlice F k σ)
    have h₂ := localization_error_le (selectedWeightJet hP i) D data.mem_Icc data.sum_sq_le w
    have h₃ : ∫ q, (1 + electronCount (torusBall S y₀ R₁) q) ^ 2 * ‖v q‖ ^ 2 ∂μ ≤
        ∫ q, (1 + electronCount U q) ^ 2 * ‖v q‖ ^ 2 ∂μ := by
      refine integral_mono (integrable_count_pow _ (measurableSet_radialCoreBall S y₀ R₁) 2 v)
        (integrable_count_pow _ (measurableSet_radialCoreBall S y₀ R) 2 v) fun q => ?_
      have h0 := electronCount_nonneg (torusBall S y₀ R₁) q
      have mono : electronCount (torusBall S y₀ R₁) q ≤ electronCount U q := by
        rw [electronCount_eq_sum, electronCount_eq_sum]
        exact Finset.sum_le_sum fun j _ => indicator_le_indicator_of_subset
          (image_mono (closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _))))
          (fun _ => zero_le_one) _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (sq_nonneg _)
    have h₃' := mul_le_mul_of_nonneg_left h₃ hC
    change (inner ℂ v (mult S ψ (columnSlice F k σ))).re ≤ _ at h₁
    change (1 / 4 : ℝ) * ∑ d : Fin 3, ‖hardySectorGradient S v i d‖ ^ 2 ≤ _
    linarith
  have count' : ∫ w, (1 + electronCount (torusBall S c r_in) w.2.2) ^ 4 * ‖u w‖ ^ 2
      ∂columnMeasure S n ≤ C_n := by
    refine (integral_mono (integrable_column_count (measurableSet_radialCoreBall S c r_in) u)
      (integrable_column_count (measurableSet_radialCoreBall S c R) u) fun w => ?_).trans (count c)
    have h0 := electronCount_nonneg (torusBall S c r_in) w.2.2
    have h1 := electronCount_mono
      (image_mono (closedBall_subset_closedBall (le_max_right _ _)) :
        torusBall S c r_in ⊆ torusBall S c R) w.2.2
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one h0) (add_le_add le_rfl h1) 4) (sq_nonneg _)
  calc _ ≤ ∑' k : ℕ, ∑ σ : Fin 2,
        (ENNReal.ofReal (K₁ * ∫ q, (1 + electronCount U q) ^ 4 * ‖columnSlice u k σ q‖ ^ 2
            ∂fermionConfigMeasure S n) +
          ENNReal.ofReal (K₂ * ∫ q, (1 + electronCount (torusBall S c r_in) q) ^ 4 *
            ‖columnSlice u k σ q‖ ^ 2 ∂fermionConfigMeasure S n) +
          ENNReal.ofReal (4 * ‖columnSlice F k σ‖ ^ 2)) :=
        tsum_le_tsum fun k => Finset.sum_le_sum fun σ _ => slice k σ
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, tsum_add]
      refine (add_le_add (add_le_add
        (tsum_count_moment_le (measurableSet_radialCoreBall S y₀ R) hK₁ u (count y₀))
        (tsum_count_moment_le (measurableSet_radialCoreBall S c r_in) hK₂ u count'))
        (tsum_ofReal_of_hasSum (by norm_num) (fun _ _ => sq_nonneg _)
          (hasSum_norm_sq_columnSlice F)
          (pow_le_pow_left₀ (norm_nonneg _) hF 2))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]

end ThermalCrystals.Ground.FieldWeightedJets
