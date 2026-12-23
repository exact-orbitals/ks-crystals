module

public import ThermalCrystals.Ground.TwoHoleTailFieldWeight
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Jensen's inequality on the two observation patches bounds the even moments of the field
amplitude by moments of the field components. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff

namespace ThermalCrystals.Ground
open Interacting ColumnRegularity SpectatorSymbol

private theorem pow_sum_three_bound (m : ℕ) (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i)^m ≤ (3 : ℝ)^m * ∑ i, (a i)^m := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  have hs : (∑ i, a i) ≤ 3 * a j := by
    calc
      _ ≤ ∑ _i : Fin 3, a j := Finset.sum_le_sum fun i hi => hj i hi
      _ = _ := by simp
  calc
    _ ≤ (3 * a j)^m := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha i) hs _
    _ = (3 : ℝ)^m * (a j)^m := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => pow_nonneg (ha i) m) (Finset.mem_univ j)) (by positivity)

/-- Jensen's inequality on a compact positive-volume observation patch. -/
private theorem patch_integral_pow (m : ℕ) (hm : 1 ≤ m)
    {B : Set Phys} (hB : IsCompact B) (hB0 : volume B ≠ 0)
    (f : Phys → ℝ) (hf : Continuous f) (f0 : ∀ t, 0 ≤ f t) :
    (∫ t in B, f t)^m ≤
      ((volume B).toReal^m * (volume B).toReal⁻¹) * (∫ t in B, (f t)^m) := by
  have ht : volume B ≠ ⊤ := hB.measure_lt_top.ne
  have v0 : (volume B).toReal ≠ 0 := (ENNReal.toReal_pos hB0 ht).ne'
  have hv : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : IntegrableOn ((fun x : ℝ => x ^ (m : ℝ)) ∘ f) B volume := by
    change Integrable (fun t : Phys => (f t) ^ (m : ℝ)) (volume.restrict B)
    simp only [Real.rpow_natCast]
    exact (hf.pow m).continuousOn.integrableOn_compact hB
  have jj := (convexOn_rpow hv).map_set_average_le
    ((continuousOn_id.rpow_const fun _ hx => Or.inr (by positivity : 0 ≤ (m : ℝ))))
    isClosed_Ici hB0 ht (.of_forall f0) (hf.continuousOn.integrableOn_compact hB) hpow
  have jr : (((volume B).toReal)⁻¹ * (∫ t in B, f t))^m ≤
      ((volume B).toReal)⁻¹ * (∫ t in B, (f t)^m) := by
    simpa only [average_eq, measureReal_restrict_apply_univ, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
      Real.rpow_natCast, Function.comp_apply] using jj
  calc
    _ = (volume B).toReal^m * (((volume B).toReal)⁻¹ * (∫ t in B, f t))^m := by
      rw [← mul_pow, ← mul_assoc, mul_inv_cancel₀ v0, one_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left jr (by positivity)

/-- The coefficient of the order-`2m` field moment bound. -/
def patchMomentCoeff (m : ℕ) (B : Set Phys) : ℝ≥0∞ :=
  (3 : ℝ≥0∞)^m * ENNReal.ofReal ((volume B).toReal^m * (volume B).toReal⁻¹)

private theorem patch_even_le (m : ℕ) (hm : 1 ≤ m)
    {B : Set Phys} (hB : IsCompact B) (hB0 : volume B ≠ 0)
    (h : Fin 3 → Phys → ℝ) (hc : ∀ k, Continuous (h k)) :
    ENNReal.ofReal ((∫ t in B, ∑ k, (h k t)^2)^m) ≤
      patchMomentCoeff m B * ∑ k, ∫⁻ t in B, ENNReal.ofReal (fieldBracket (h k t))^(2*m) := by
  let s : Phys → ℝ := fun t => ∑ k, (h k t)^2
  have sc : Continuous s := by
    have := hc
    dsimp [s]
    fun_prop
  have s0 (t : Phys) : 0 ≤ s t := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have pf : (∫ t in B, s t)^m ≤
      ((volume B).toReal^m * (volume B).toReal⁻¹) * (∫ t in B, (s t)^m) :=
    patch_integral_pow m hm hB hB0 s sc s0
  have int : IntegrableOn (fun t => (s t)^m) B volume :=
    (sc.pow m).continuousOn.integrableOn_compact hB
  have meas (k : Fin 3) : Measurable fun t => ENNReal.ofReal (fieldBracket (h k t))^(2*m) :=
    ((((hc k).pow 2).const_add 1).sqrt.measurable.ennreal_ofReal).pow_const _
  have pt (t : Phys) : ENNReal.ofReal ((s t)^m) ≤
      (3 : ℝ≥0∞)^m * ∑ k, ENNReal.ofReal (fieldBracket (h k t))^(2*m) := by
    calc
      _ ≤ ENNReal.ofReal ((3 : ℝ)^m * ∑ k : Fin 3, ((h k t)^2)^m) :=
        ENNReal.ofReal_le_ofReal (pow_sum_three_bound m (fun k => (h k t)^2) fun k => sq_nonneg _)
      _ = (3 : ℝ≥0∞)^m * ∑ k : Fin 3, ENNReal.ofReal (((h k t)^2)^m) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        norm_num
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro k _
        have eq : (fieldBracket (h k t))^(2*m) = (1 + (h k t)^2)^m := by
          rw [pow_mul, fieldBracket, Real.sq_sqrt (by positivity)]
        calc
          _ ≤ ENNReal.ofReal ((1 + (h k t)^2)^m) :=
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sq_nonneg _) (by linarith) m)
          _ = _ := by
            rw [← eq]
            exact ENNReal.ofReal_pow (show 0 ≤ fieldBracket (h k t) from Real.sqrt_nonneg _) (2*m)
  calc
    _ ≤ ENNReal.ofReal (((volume B).toReal^m * (volume B).toReal⁻¹) * ∫ t in B, (s t)^m) :=
      ENNReal.ofReal_le_ofReal pf
    _ = ENNReal.ofReal ((volume B).toReal^m * (volume B).toReal⁻¹) *
        (∫⁻ t in B, ENNReal.ofReal ((s t)^m)) := by
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal int (.of_forall fun t => pow_nonneg (s0 t) m)]
    _ ≤ ENNReal.ofReal ((volume B).toReal^m * (volume B).toReal⁻¹) *
        (∫⁻ t in B, (3 : ℝ≥0∞)^m * ∑ k, ENNReal.ofReal (fieldBracket (h k t))^(2*m)) := by
      gcongr
      exact pt _
    _ = _ := by
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => meas k),
        lintegral_finsetSum _ fun k _ => meas k, patchMomentCoeff]
      ring

private theorem amplitude_even_le (m : ℕ) (hm : 1 ≤ m)
    {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V)
    (hO0 : volume O ≠ 0) (hV0 : volume V ≠ 0)
    (f g : Fin 3 → Phys → ℝ) (hf : ∀ k, Continuous (f k)) (hg : ∀ k, Continuous (g k)) :
    ENNReal.ofReal (Real.sqrt (1 + ((∫ t in O, ∑ k, (f k t)^2) + ∫ t in V, ∑ k, (g k t)^2)))^(2*m) ≤
      (3 : ℝ≥0∞)^m +
      ((3 : ℝ≥0∞)^m * patchMomentCoeff m O) * (∑ k, ∫⁻ t in O, ENNReal.ofReal (fieldBracket (f k t))^(2*m)) +
      ((3 : ℝ≥0∞)^m * patchMomentCoeff m V) * (∑ k, ∫⁻ t in V, ENNReal.ofReal (fieldBracket (g k t))^(2*m)) := by
  set X := ∫ t in O, ∑ k, (f k t)^2
  set Y := ∫ t in V, ∑ k, (g k t)^2
  have X0 : 0 ≤ X := integral_nonneg fun t => Finset.sum_nonneg fun k _ => sq_nonneg _
  have Y0 : 0 ≤ Y := integral_nonneg fun t => Finset.sum_nonneg fun k _ => sq_nonneg _
  have a0 (i : Fin 3) : 0 ≤ (![1, X, Y] : Fin 3 → ℝ) i := by fin_cases i <;> simp [X0, Y0]
  have ae : (1 + (X+Y))^m ≤ (3:ℝ)^m * (1 + (X^m+Y^m)) := by
    simpa [Fin.sum_univ_succ] using pow_sum_three_bound m ![1, X, Y] a0
  rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _) (2*m), pow_mul, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ENNReal.ofReal ((3:ℝ)^m * (1 + (X^m+Y^m))) := ENNReal.ofReal_le_ofReal ae
    _ = (3:ℝ≥0∞)^m + (3:ℝ≥0∞)^m * ENNReal.ofReal (X^m) +
        (3:ℝ≥0∞)^m * ENNReal.ofReal (Y^m) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3),
        ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      norm_num; ring
    _ ≤ (3:ℝ≥0∞)^m + (3:ℝ≥0∞)^m *
        (patchMomentCoeff m O * ∑ k, ∫⁻ t in O, ENNReal.ofReal (fieldBracket (f k t))^(2*m)) +
        (3:ℝ≥0∞)^m *
        (patchMomentCoeff m V * ∑ k, ∫⁻ t in V, ENNReal.ofReal (fieldBracket (g k t))^(2*m)) := by
      gcongr
      · exact patch_even_le m hm hO hO0 f hf
      · exact patch_even_le m hm hV hV0 g hg
    _ = _ := by ring

private theorem evenMoment_patch_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {B : Set Phys} (hB : MeasurableSet B) (G : Ω × Phys → ℝ≥0∞) (hG : Measurable G)
    (C : ℝ≥0∞) (bound : ∀ t ∈ B, ∫⁻ w, G (w, t) ∂μ ≤ C) :
    ∫⁻ w, (∫⁻ t in B, G (w, t)) ∂μ ≤ C * volume B := by
  rw [lintegral_lintegral_swap (f := fun w t => G (w, t)) hG.aemeasurable]
  calc ∫⁻ t in B, (∫⁻ w, G (w, t) ∂μ) ≤ ∫⁻ _ in B, C :=
        lintegral_mono_ae ((ae_restrict_mem hB).mono fun t ht => bound t ht)
    _ = C * volume B := by rw [setLIntegral_const]

/-- The two-patch field amplitude has an even moment bound in terms of the field component moments.
-/
theorem amplitude_even_moment_le (m : ℕ) (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    {O V : Set Phys} (hO : IsCompact O) (hV : IsCompact V)
    (hO0 : volume O ≠ 0) (hV0 : volume V ≠ 0)
    (f g : Fin 3 → Phys → Ω → ℝ)
    (fc : ∀ k w, Continuous fun t => f k t w) (gc : ∀ k w, Continuous fun t => g k t w)
    (s : Ω → ℝ≥0∞) (ms : Measurable s)
    (fm' : ∀ k, Measurable (Function.uncurry (f k)))
    (gm' : ∀ k, Measurable (Function.uncurry (g k)))
    (C₀ C₄ : ℝ≥0∞) (h₀ : ∫⁻ w, s w ∂μ ≤ C₀)
    (hf : ∀ k, ∀ t ∈ O, ∫⁻ w, ENNReal.ofReal (fieldBracket (f k t w)) ^ (2*m) * s w ∂μ ≤ C₄)
    (hg : ∀ k, ∀ t ∈ V, ∫⁻ w, ENNReal.ofReal (fieldBracket (g k t w)) ^ (2*m) * s w ∂μ ≤ C₄) :
    ∫⁻ w, ENNReal.ofReal (Real.sqrt (1 + ((∫ t in O, ∑ k, (f k t w) ^ 2) +
        ∫ t in V, ∑ k, (g k t w) ^ 2))) ^ (2*m) * s w ∂μ ≤
      (3:ℝ≥0∞)^m * C₀ + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * (3 * (C₄ * volume O)) + ((3:ℝ≥0∞)^m * patchMomentCoeff m V) * (3 * (C₄ * volume V)) := by
  have fm : ∀ k, Measurable fun p : Ω × Phys => f k p.2 p.1 := fun k => (fm' k).comp measurable_swap
  have gm : ∀ k, Measurable fun p : Ω × Phys => g k p.2 p.1 := fun k => (gm' k).comp measurable_swap
  let br := fun (h : Fin 3 → Phys → Ω → ℝ) k (p : Ω × Phys) =>
    ENNReal.ofReal (fieldBracket (h k p.2 p.1)) ^ (2*m)
  have bm : ∀ {h : Fin 3 → Phys → Ω → ℝ}, (∀ k, Measurable fun p : Ω × Phys => h k p.2 p.1) →
      ∀ k, Measurable (br h k) := fun hm k =>
    ((((hm k).pow_const 2).const_add 1).sqrt.ennreal_ofReal).pow_const (2*m)
  have bt : ∀ {h : Fin 3 → Phys → Ω → ℝ}, (∀ k w, Continuous fun t => h k t w) →
      ∀ k w, Measurable fun t => br h k (w, t) := fun hc k w =>
    ((((hc k w).pow 2).const_add 1).sqrt.measurable.ennreal_ofReal).pow_const (2*m)
  -- the patch terms
  let P := fun (h : Fin 3 → Phys → Ω → ℝ) (B : Set Phys) k w => (∫⁻ t in B, br h k (w, t)) * s w
  have Pm : ∀ {h : Fin 3 → Phys → Ω → ℝ}, (∀ k, Measurable fun p : Ω × Phys => h k p.2 p.1) →
      ∀ B k, Measurable (P h B k) := fun hm B k =>
    ((bm hm k).lintegral_prod_right' (ν := volume.restrict B)).mul ms
  have Pb : ∀ {h : Fin 3 → Phys → Ω → ℝ} {B : Set Phys}, MeasurableSet B →
      (∀ k, Measurable fun p : Ω × Phys => h k p.2 p.1) → (∀ k w, Continuous fun t => h k t w) →
      (∀ k, ∀ t ∈ B, ∫⁻ w, ENNReal.ofReal (fieldBracket (h k t w)) ^ (2*m) * s w ∂μ ≤ C₄) →
      ∀ k, ∫⁻ w, P h B k w ∂μ ≤ C₄ * volume B := by
    intro h B hB hm hc hb k
    have e (w : Ω) : P h B k w = ∫⁻ t in B, br h k (w, t) * s w := by
      rw [lintegral_mul_const _ (bt hc k w)]
    simp_rw [e]
    exact evenMoment_patch_lintegral_le μ hB (fun p => br h k p * s p.1) ((bm hm k).mul (ms.comp measurable_fst))
      C₄ (hb k)
  have pt (w : Ω) : ENNReal.ofReal (Real.sqrt (1 + ((∫ t in O, ∑ k, (f k t w) ^ 2) +
        ∫ t in V, ∑ k, (g k t w) ^ 2))) ^ (2*m) * s w ≤
      (3:ℝ≥0∞)^m * s w + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * (∑ k, P f O k w) + ((3:ℝ≥0∞)^m * patchMomentCoeff m V) * (∑ k, P g V k w) := by
    have a := amplitude_even_le m hm hO hV hO0 hV0 (fun k t => f k t w) (fun k t => g k t w) (fun k => fc k w)
      (fun k => gc k w)
    calc _ ≤ ((3:ℝ≥0∞)^m + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * (∑ k, ∫⁻ t in O, br f k (w, t)) +
          ((3:ℝ≥0∞)^m * patchMomentCoeff m V) * ∑ k, ∫⁻ t in V, br g k (w, t)) * s w := by gcongr
      _ = _ := by simp only [P, add_mul, Finset.sum_mul, mul_assoc]
  calc _ ≤ ∫⁻ w, ((3:ℝ≥0∞)^m * s w + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * (∑ k, P f O k w) + ((3:ℝ≥0∞)^m * patchMomentCoeff m V) * (∑ k, P g V k w)) ∂μ :=
        lintegral_mono pt
    _ = (3:ℝ≥0∞)^m * ∫⁻ w, s w ∂μ + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * (∑ k, ∫⁻ w, P f O k w ∂μ) +
          ((3:ℝ≥0∞)^m * patchMomentCoeff m V) * (∑ k, ∫⁻ w, P g V k w ∂μ) := by
        have mO : Measurable fun w => ∑ k, P f O k w := Finset.measurable_sum _ fun k _ => Pm fm O k
        rw [lintegral_add_left (show Measurable fun w => (3:ℝ≥0∞)^m * s w + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * ∑ k, P f O k w from
            (ms.const_mul ((3:ℝ≥0∞)^m)).add (mO.const_mul _)),
          lintegral_add_left (show Measurable fun w => (3:ℝ≥0∞)^m * s w from ms.const_mul ((3:ℝ≥0∞)^m)), lintegral_const_mul _ ms,
          lintegral_const_mul _ mO, lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => Pm gm V k),
          lintegral_finsetSum _ fun k _ => Pm fm O k, lintegral_finsetSum _ fun k _ => Pm gm V k]
    _ ≤ (3:ℝ≥0∞)^m * C₀ + ((3:ℝ≥0∞)^m * patchMomentCoeff m O) * (∑ _k : Fin 3, C₄ * volume O) +
          ((3:ℝ≥0∞)^m * patchMomentCoeff m V) * (∑ _k : Fin 3, C₄ * volume V) := by
        gcongr with k _ k _
        · exact Pb hO.measurableSet fm fc hf k
        · exact Pb hV.measurableSet gm gc hg k
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end ThermalCrystals.Ground
