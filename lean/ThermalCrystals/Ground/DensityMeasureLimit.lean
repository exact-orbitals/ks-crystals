import ThermalCrystals.H2Cont
import ThermalCrystals.WeakCompact
import ThermalCrystals.Laplacian

/-!
# Ground crystals: identifying physical density-measure limits at one spacing

* `ground_density_measure_subseq`: a uniform `H²` bound on continuous nonnegative cell
  densities of mass `q` gives a strictly monotone subsequence whose physical density measures
  converge weakly against every `f : C(Cell, ℝ)` to a finite Borel measure `ν` on `Cell`.
* `ground_limit_mass_h2_floor`: if a sequence of continuous nonnegative densities with mass `q`
  and uniform `H²` bound has weakly convergent physical density measures to a finite Borel
  measure `ν`, and eventually stays above `m` pointwise, then the whole sequence converges
  uniformly on `Cell` to a continuous `H²` representative `n` realizing `ν`, preserving mass
  `q` and the pointwise floor `m`.
-/

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals.Ground

open ThermalCrystals

/-- The Haar probability measure `μcell` has full support on `Cell`. -/
lemma isOpenPosMeasure_μcell : Measure.IsOpenPosMeasure μcell := by
  unfold μcell
  infer_instance

/-- The physical Borel measure on `Cell` associated to a cell density `n` at lattice `A`:
`A.vol * max (n θ) 0` against `μcell`. -/
def physDensityMeasure (A : Lattice) (n : Cell → ℝ) : Measure Cell :=
  μcell.withDensity fun x => ENNReal.ofReal (A.vol * n x)

lemma isFiniteMeasure_physDensityMeasure (A : Lattice) {n : Cell → ℝ} (hn : Continuous n) :
    IsFiniteMeasure (physDensityMeasure A n) := by
  refine ⟨?_⟩
  unfold physDensityMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set Cell)).bddAbove_image
    (continuous_const.mul hn).continuousOn
  have hle : ∀ x : Cell, ENNReal.ofReal (A.vol * n x) ≤ ENNReal.ofReal B := fun x =>
    ENNReal.ofReal_le_ofReal (hB ⟨x, Set.mem_univ x, rfl⟩)
  calc
    ∫⁻ x : Cell, ENNReal.ofReal (A.vol * n x) ∂μcell
      ≤ ∫⁻ _ : Cell, ENNReal.ofReal B ∂μcell := lintegral_mono hle
    _ = ENNReal.ofReal B * μcell Set.univ := lintegral_const (ENNReal.ofReal B)
    _ = ENNReal.ofReal B := by rw [measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma integral_physDensityMeasure (A : Lattice) {n : Cell → ℝ} (hn : Continuous n)
    (hnn : ∀ x, 0 ≤ n x) (f : C(Cell, ℝ)) :
    ∫ x, f x ∂(physDensityMeasure A n) = A.vol * (∫ x, f x * n x ∂μcell) := by
  unfold physDensityMeasure
  have hmeas : Measurable fun x : Cell => ENNReal.ofReal (A.vol * n x) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul hn)).measurable
  have hlt : ∀ᵐ x ∂μcell, ENNReal.ofReal (A.vol * n x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have h_eq : (fun x => (ENNReal.ofReal (A.vol * n x)).toReal • f x) =
      fun x => A.vol * (f x * n x) := by
    funext x
    have hnn' : 0 ≤ A.vol * n x := mul_nonneg (vol_pos A).le (hnn x)
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnn']
    ring
  rw [h_eq, integral_const_mul]

set_option maxHeartbeats 400000 in
private lemma summable_prod_int_weight_neg_two_thirds' :
    Summable fun n : Fin 3 → ℤ =>
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := by
  let f : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ (-(2 / 3) : ℝ)
  have hf : Summable f := summable_int_weight_neg_two_thirds
  have hfn : ∀ k, 0 ≤ f k := fun _ => Real.rpow_nonneg (by positivity) _
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 := hf.mul_of_nonneg hf hfn hfn
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * (f p.2.1 * f p.2.2) :=
    hf.mul_of_nonneg h23 hfn (fun p => mul_nonneg (hfn _) (hfn _))
  have hsum : Summable fun n : Fin 3 → ℤ => f (n 0) * (f (n 1) * (f (n 2))) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      f p.1 * (f p.2.1 * f p.2.2))).mpr h123
  refine hsum.congr fun n => ?_
  dsimp only [f]
  rw [Fin.prod_univ_three, mul_assoc]

private lemma summable_inv_weight_sq :
    Summable fun n : Fin 3 → ℤ => ((1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2)⁻¹ := by
  let S : (Fin 3 → ℤ) → ℝ := fun n => ∑ i, ((n i : ℝ)) ^ 2
  have hprod : ∀ n : Fin 3 → ℤ,
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ (1 + S n) ^ 3 := fun n => by
    calc
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ≤ ∏ _i : Fin 3, (1 + S n) := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          have hi : (n i : ℝ) ^ 2 ≤ S n :=
            Finset.single_le_sum (fun j _ => sq_nonneg (n j : ℝ)) (Finset.mem_univ i)
          linarith
      _ = (1 + S n) ^ 3 := by simp
  have hpow : ∀ n : Fin 3 → ℤ, (1 + S n) ^ (-2 : ℝ) ≤
      ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-(2 / 3) : ℝ) := fun n => by
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    have heq : (1 + S n) ^ (-2 : ℝ) = ((1 + S n) ^ 3) ^ (-(2 / 3) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      norm_num
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hprod n) (by norm_num)
  have h := Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _)
    hpow summable_prod_int_weight_neg_two_thirds'
  refine h.congr fun n => ?_
  dsimp only [S] at *
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num

private lemma integral_sq_le_of_eLpNorm_le {f : Cell → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfae : AEStronglyMeasurable f μcell) (hbd : eLpNorm f 2 μcell ≤ ENNReal.ofReal C) :
    ∫ θ, ‖(f θ : ℂ)‖ ^ 2 ∂μcell ≤ C ^ 2 := by
  have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hp0 : ENNReal.ofReal 2 ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  have hpT : ENNReal.ofReal 2 ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : (eLpNorm f (ENNReal.ofReal 2) μcell).toReal =
      (∫ θ, ‖f θ‖ ^ (2 : ℝ) ∂μcell) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpT hfae,
      ENNReal.toReal_ofReal (by norm_num), ← ENNReal.toReal_rpow]
    congr 1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ => by positivity)
      (hfae.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun θ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hbd' : eLpNorm f (ENNReal.ofReal 2) μcell ≤ ENNReal.ofReal C := by
    simpa [← h2eq] using hbd
  have htoReal : (eLpNorm f (ENNReal.ofReal 2) μcell).toReal ≤ C := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbd'
    rwa [ENNReal.toReal_ofReal hC] at h1
  have hsq : ((∫ θ, ‖f θ‖ ^ (2 : ℝ) ∂μcell) ^ (1 / (2 : ℝ))) ^ 2 ≤ C ^ 2 := by
    rw [← heq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
  have hpow : ((∫ θ, ‖f θ‖ ^ (2 : ℝ) ∂μcell) ^ (1 / (2 : ℝ))) ^ 2 =
      ∫ θ, ‖f θ‖ ^ (2 : ℝ) ∂μcell := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  rw [hpow] at hsq
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun θ => ?_))) hsq
  simp

private lemma weighted_h2_coeff_bound (A : Lattice) {ρ g : Cell → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hρ : MemLp ρ 2 μcell) (hρ_ae : AEStronglyMeasurable ρ μcell)
    (hρ_bd : eLpNorm ρ 2 μcell ≤ ENNReal.ofReal C)
    (hlap : IsLaplacian A ρ g) (hg_bd : eLpNorm g 2 μcell ≤ ENNReal.ofReal C) :
    Summable (fun n : Fin 3 → ℤ =>
      (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) ∧
      ∑' n : Fin 3 → ℤ,
        (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 ≤
          (169 + 4 / (kinCoercConst A) ^ 2) * (2 * C ^ 2) := by
  let c : (Fin 3 → ℤ) → ℂ := coeff (fun θ => (ρ θ : ℂ))
  let q : (Fin 3 → ℤ) → ℂ := coeff (fun θ => (g θ : ℂ))
  let S : (Fin 3 → ℤ) → ℝ := fun n => ∑ i, ((n i : ℝ)) ^ 2
  let w : (Fin 3 → ℤ) → ℝ := fun n => 1 + S n
  have hg : MemLp g 2 μcell := hg_bd.trans_lt ENNReal.ofReal_lt_top
  have hρC : MemLp (fun θ => (ρ θ : ℂ)) 2 μcell := hρ.ofReal
  have hgC : MemLp (fun θ => (g θ : ℂ)) 2 μcell := hg.ofReal
  have hρP := parseval hρC
  have hgP := parseval hgC
  have ha : 0 < kinCoercConst A := kinCoercConst_pos A
  have hκ : (0 : Fin 3 → ℝ) ∈ BZ := fun i _ => by simp
  have hq : ∀ n, ‖q n‖ ^ 2 = 4 * (A.kin 0 n) ^ 2 * ‖c n‖ ^ 2 := fun n => by
    rw [show q n = (A.lapSymbol n : ℂ) * c n from hlap.2.2 n, norm_mul]
    have hn : ‖(A.lapSymbol n : ℂ)‖ = |A.lapSymbol n| := by simp
    rw [hn, mul_pow, sq_abs]
    unfold Lattice.lapSymbol
    ring
  have hbound : ∀ n, w n ^ 2 * ‖c n‖ ^ 2 ≤
      (169 + 4 / (kinCoercConst A) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := fun n => by
    have hS0 : 0 ≤ S n := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hk0 : 0 ≤ A.kin 0 n := by unfold Lattice.kin; positivity
    have hcoerc := kin_ge_of_mem_BZ A hκ n
    change kinCoercConst A * S n - 6 * kinCoercConst A ≤ A.kin 0 n at hcoerc
    by_cases hS : S n ≤ 12
    · have hw_le : w n ^ 2 ≤ 169 := by dsimp only [w]; nlinarith
      calc
        w n ^ 2 * ‖c n‖ ^ 2 ≤ 169 * ‖c n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw_le (sq_nonneg _)
        _ ≤ 169 * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by nlinarith [sq_nonneg ‖q n‖]
        _ ≤ (169 + 4 / (kinCoercConst A) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          gcongr
          have : 0 ≤ 4 / (kinCoercConst A) ^ 2 := by positivity
          linarith
    · have hS12 : 12 < S n := lt_of_not_ge hS
      have hSa : 12 * kinCoercConst A < S n * kinCoercConst A :=
        mul_lt_mul_of_pos_right hS12 ha
      have hka : kinCoercConst A * S n / 2 ≤ A.kin 0 n := by nlinarith
      have hsq : (kinCoercConst A * S n / 2) ^ 2 ≤ (A.kin 0 n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hka 2
      have hq_lower : (kinCoercConst A) ^ 2 * S n ^ 2 * ‖c n‖ ^ 2 ≤ ‖q n‖ ^ 2 := by
        rw [hq n]
        nlinarith [mul_nonneg (sq_nonneg ‖c n‖) (sq_nonneg (kinCoercConst A * S n / 2))]
      have hwS : w n ^ 2 ≤ 4 * S n ^ 2 := by dsimp only [w]; nlinarith
      calc
        w n ^ 2 * ‖c n‖ ^ 2 ≤ (4 * S n ^ 2) * ‖c n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hwS (sq_nonneg _)
        _ ≤ (4 / (kinCoercConst A) ^ 2) * ‖q n‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos ha)]
          nlinarith
        _ ≤ (4 / (kinCoercConst A) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          gcongr
          nlinarith [sq_nonneg ‖c n‖]
        _ ≤ (169 + 4 / (kinCoercConst A) ^ 2) * (‖q n‖ ^ 2 + ‖c n‖ ^ 2) := by
          gcongr
          have : 0 ≤ (169 : ℝ) := by norm_num
          linarith
  have hH2 : Summable fun n => w n ^ 2 * ‖c n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound
      ((hgP.summable.add hρP.summable).mul_left (169 + 4 / (kinCoercConst A) ^ 2))
  refine ⟨hH2, ?_⟩
  have htsum_le := Summable.tsum_le_tsum hbound hH2
    ((hgP.summable.add hρP.summable).mul_left (169 + 4 / (kinCoercConst A) ^ 2))
  rw [tsum_mul_left, hgP.summable.tsum_add hρP.summable, hgP.tsum_eq, hρP.tsum_eq] at htsum_le
  have hρ_int := integral_sq_le_of_eLpNorm_le hC hρ_ae hρ_bd
  have hg_int := integral_sq_le_of_eLpNorm_le hC hlap.2.1.aestronglyMeasurable hg_bd
  have hK : 0 ≤ 169 + 4 / (kinCoercConst A) ^ 2 := by positivity
  exact htsum_le.trans (mul_le_mul_of_nonneg_left (by linarith) hK)

private lemma tendsto_tsum_norm_sub_of_weighted_sq (a : ℕ → (Fin 3 → ℤ) → ℂ)
    (b : (Fin 3 → ℤ) → ℂ) (M : ℝ)
    (ha_summ : ∀ j, Summable fun n : Fin 3 → ℤ =>
      (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖a j n‖ ^ 2)
    (ha : ∀ j, ∑' n : Fin 3 → ℤ,
      (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖a j n‖ ^ 2 ≤ M)
    (hb_summ : Summable fun n : Fin 3 → ℤ =>
      (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖b n‖ ^ 2)
    (hb : ∑' n : Fin 3 → ℤ,
      (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖b n‖ ^ 2 ≤ M)
    (hconv : ∀ n, Tendsto (fun j => a j n) atTop (𝓝 (b n))) :
    Tendsto (fun j => ∑' n, ‖a j n - b n‖) atTop (𝓝 0) := by
  let w : (Fin 3 → ℤ) → ℝ := fun n => 1 + ∑ i, ((n i : ℝ)) ^ 2
  have hw1 : ∀ n, 1 ≤ w n := fun n => by
    dsimp [w]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (n i : ℝ)]
  have hM : 0 ≤ M := le_trans (tsum_nonneg fun _ => by positivity) hb
  have ha_abs : ∀ j, Summable fun n => ‖a j n‖ := fun j => summable_abs_coeff (ha_summ j)
  have hb_abs : Summable fun n => ‖b n‖ := summable_abs_coeff hb_summ
  have hdiff_abs : ∀ j, Summable fun n => ‖a j n - b n‖ := fun j =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_sub_le (a j n) (b n)) ((ha_abs j).add hb_abs)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let t : ℝ := ε / (4 * M + 4)
  have ht : 0 < t := by positivity
  have hinv := summable_inv_weight_sq
  have hhas : HasSum (fun n : Fin 3 → ℤ => (w n ^ 2)⁻¹)
      (∑' n : Fin 3 → ℤ, (w n ^ 2)⁻¹) := hinv.hasSum
  have hδ : 0 < t * ε / 4 := by positivity
  obtain ⟨S, hS⟩ := ((hhas.eventually (Ioi_mem_nhds
    (sub_lt_self (∑' n : Fin 3 → ℤ, (w n ^ 2)⁻¹) hδ))) :
      ∀ᶠ s : Finset (Fin 3 → ℤ) in atTop, _).exists
  have hfin : Tendsto (fun j => ∑ n ∈ S, ‖a j n - b n‖) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun j => ∑ n ∈ S, ‖a j n - b n‖) atTop
        (𝓝 (∑ n ∈ S, ‖b n - b n‖)) :=
      tendsto_finsetSum S fun n _ => ((hconv n).sub tendsto_const_nhds).norm
    simpa using ht0
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hNj := hN j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hNj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  have hpt : ∀ (z : ℂ) (n : Fin 3 → ℤ),
      ‖z‖ ≤ (t / 2) * (w n ^ 2 * ‖z‖ ^ 2) + (1 / (2 * t)) * (w n ^ 2)⁻¹ := fun z n => by
    have hwn_pos : 0 < w n := lt_of_lt_of_le zero_lt_one (hw1 n)
    have hden : 0 < 2 * t * w n ^ 2 := by positivity
    rw [← mul_le_mul_iff_left₀ hden]
    have hsq : 0 ≤ (t * w n ^ 2 * ‖z‖ - 1) ^ 2 := sq_nonneg _
    have hid : 2 * t * w n ^ 2 *
        ((t / 2) * (w n ^ 2 * ‖z‖ ^ 2) + (1 / (2 * t)) * (w n ^ 2)⁻¹) -
        2 * t * w n ^ 2 * ‖z‖ = (t * w n ^ 2 * ‖z‖ - 1) ^ 2 := by
      have hwne : w n ^ 2 ≠ 0 := pow_ne_zero 2 hwn_pos.ne'
      field_simp [ht.ne', hwne]
      ring
    linarith
  let tailInv : (Fin 3 → ℤ) → ℝ := fun n => if n ∈ S then 0 else (w n ^ 2)⁻¹
  have htail_summ : Summable tailInv :=
    Summable.of_nonneg_of_le (fun n => by dsimp [tailInv]; split_ifs <;> positivity)
      (fun n => by dsimp [tailInv]; split_ifs <;> [positivity; exact le_rfl]) hinv
  have hiteS_summ : Summable fun n => if n ∈ S then ‖a j n - b n‖ else 0 :=
    summable_of_ne_finset_zero (s := S) fun n hn => by simp [hn]
  have hmaj_summ : Summable fun n =>
      (if n ∈ S then ‖a j n - b n‖ else 0) +
        ((t / 2) * (w n ^ 2 * ‖a j n‖ ^ 2 + w n ^ 2 * ‖b n‖ ^ 2) +
          (1 / t) * tailInv n) :=
    hiteS_summ.add ((((ha_summ j).add hb_summ).mul_left (t / 2)).add (htail_summ.mul_left (1 / t)))
  have hbound : ∀ n, ‖a j n - b n‖ ≤
      (if n ∈ S then ‖a j n - b n‖ else 0) +
        ((t / 2) * (w n ^ 2 * ‖a j n‖ ^ 2 + w n ^ 2 * ‖b n‖ ^ 2) +
          (1 / t) * tailInv n) := fun n => by
    by_cases hn : n ∈ S
    · simp only [hn, ite_true, tailInv, mul_zero, add_zero]
      have hpos : 0 ≤ (t / 2) * (w n ^ 2 * ‖a j n‖ ^ 2 + w n ^ 2 * ‖b n‖ ^ 2) := by positivity
      linarith
    · simp only [hn, ite_false, zero_add, tailInv]
      have h1 := norm_sub_le (a j n) (b n)
      have h2 := hpt (a j n) n
      have h3 := hpt (b n) n
      have hinv_add : (1 / (2 * t)) * (w n ^ 2)⁻¹ + (1 / (2 * t)) * (w n ^ 2)⁻¹ =
          (1 / t) * (w n ^ 2)⁻¹ := by ring
      linarith
  have hle := Summable.tsum_le_tsum hbound (hdiff_abs j) hmaj_summ
  rw [hiteS_summ.tsum_add ((((ha_summ j).add hb_summ).mul_left (t / 2)).add
    (htail_summ.mul_left (1 / t)))] at hle
  rw [((((ha_summ j).add hb_summ).mul_left (t / 2)).tsum_add
    (htail_summ.mul_left (1 / t)))] at hle
  have hite_eq : ∑' n, (if n ∈ S then ‖a j n - b n‖ else 0) = ∑ n ∈ S, ‖a j n - b n‖ := by
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  have hsplit_inv : ∑' n, (w n ^ 2)⁻¹ = (∑ n ∈ S, (w n ^ 2)⁻¹) + ∑' n, tailInv n := by
    let headInv : (Fin 3 → ℤ) → ℝ := fun n => if n ∈ S then (w n ^ 2)⁻¹ else 0
    have hhead_summ : Summable headInv :=
      summable_of_ne_finset_zero (s := S) fun n hn => by simp [headInv, hn]
    have hadd : (fun n => (w n ^ 2)⁻¹) = fun n => headInv n + tailInv n := by
      funext n
      dsimp [headInv, tailInv]
      split_ifs <;> ring
    conv_lhs => rw [hadd, hhead_summ.tsum_add htail_summ]
    congr 1
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [headInv, hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [headInv, hn]
  have htail_lt : ∑' n, tailInv n < t * ε / 4 := by linarith [hS]
  have hterm1 : (t / 2) * ∑' n, (w n ^ 2 * ‖a j n‖ ^ 2 + w n ^ 2 * ‖b n‖ ^ 2) < ε / 4 := by
    rw [((ha_summ j).tsum_add hb_summ)]
    have hsum_le : (∑' n, w n ^ 2 * ‖a j n‖ ^ 2) + (∑' n, w n ^ 2 * ‖b n‖ ^ 2) ≤ 2 * M := by
      linarith [ha j, hb]
    have hmul : (t / 2) * ((∑' n, w n ^ 2 * ‖a j n‖ ^ 2) + (∑' n, w n ^ 2 * ‖b n‖ ^ 2)) ≤
        (t / 2) * (2 * M) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    have htM : (t / 2) * (2 * M) = t * M := by ring
    have hlt_eps : t * M < ε / 4 := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hterm2 : (1 / t) * ∑' n, tailInv n < ε / 4 := by
    have hmul : (1 / t) * ∑' n, tailInv n < (1 / t) * (t * ε / 4) :=
      mul_lt_mul_of_pos_left htail_lt (by positivity)
    have heq : (1 / t) * (t * ε / 4) = ε / 4 := by
      field_simp [ht.ne']
    linarith
  rw [tsum_mul_left, tsum_mul_left] at hle
  linarith

private lemma h2_uniform_fourier_subseq (A : Lattice) (v : ℕ → Cell → ℝ)
    (hv_cont : ∀ j, Continuous (v j))
    (hv_h2 : ∃ C : ℝ, ∀ j, eLpNorm (v j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (v j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (n : Cell → ℝ),
      StrictMono φ ∧ Continuous n ∧ TendstoUniformly (v ∘ φ) n atTop ∧
      ∀ k, Tendsto (fun j => coeff (fun θ => (v (φ j) θ : ℂ)) k) atTop
        (𝓝 (coeff (fun θ => (n θ : ℂ)) k)) := by
  obtain ⟨C, hC_bd⟩ := hv_h2
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hC₀_eq : ENNReal.ofReal C₀ = ENNReal.ofReal C := by
    by_cases hC0 : 0 ≤ C
    · simp [C₀, hC0]
    · simp [C₀, max_eq_right (le_of_not_ge hC0), ENNReal.ofReal_of_nonpos (le_of_not_ge hC0)]
  let M : ℝ := (169 + 4 / (kinCoercConst A) ^ 2) * (2 * C₀ ^ 2)
  have hmem_v : ∀ j, MemLp (v j) 2 μcell := fun j =>
    ((hv_cont j).memLp_top_of_hasCompactSupport (.of_compactSpace _) μcell).mono_exponent le_top
  have hv_w2 : ∀ j,
      Summable (fun n : Fin 3 → ℤ =>
        (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖coeff (fun θ => (v j θ : ℂ)) n‖ ^ 2) ∧
      ∑' n : Fin 3 → ℤ,
        (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 * ‖coeff (fun θ => (v j θ : ℂ)) n‖ ^ 2 ≤ M := by
    intro j
    obtain ⟨hbd1, g, hlap, hbd2⟩ := hC_bd j
    rw [← hC₀_eq] at hbd1 hbd2
    exact weighted_h2_coeff_bound A hC₀ (hmem_v j) (hv_cont j).aestronglyMeasurable hbd1 hlap hbd2
  have hv_h1 : ∀ j, MemH1 (fun θ => (v j θ : ℂ)) := fun j => by
    refine ⟨(hmem_v j).ofReal, ?_⟩
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hv_w2 j).1
    have hw1 : (1 : ℝ) ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (n i : ℝ)]
    have hle : 1 + ∑ i, ((n i : ℝ)) ^ 2 ≤ (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hv_h1_bd : ∀ j, ∑' n : Fin 3 → ℤ,
      (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff (fun θ => (v j θ : ℂ)) n‖ ^ 2 ≤ M := fun j => by
    refine (Summable.tsum_le_tsum (fun n => ?_) (hv_h1 j).2 (hv_w2 j).1).trans (hv_w2 j).2
    have hw1 : (1 : ℝ) ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (n i : ℝ)]
    have hle : 1 + ∑ i, ((n i : ℝ)) ^ 2 ≤ (1 + ∑ i, ((n i : ℝ)) ^ 2) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  obtain ⟨φ, hφ, G, _, _, _, hconv⟩ :=
    rellich_coeff (fun j θ => (v j θ : ℂ)) M hv_h1 hv_h1_bd
  let b : (Fin 3 → ℤ) → ℂ := coeff G
  let w : (Fin 3 → ℤ) → ℝ := fun n => 1 + ∑ i, ((n i : ℝ)) ^ 2
  have hfin_b : ∀ s : Finset (Fin 3 → ℤ), ∑ n ∈ s, w n ^ 2 * ‖b n‖ ^ 2 ≤ M := fun s => by
    have ht : Tendsto (fun j => ∑ n ∈ s, w n ^ 2 * ‖coeff (fun θ => (v (φ j) θ : ℂ)) n‖ ^ 2)
        atTop (𝓝 (∑ n ∈ s, w n ^ 2 * ‖b n‖ ^ 2)) :=
      tendsto_finsetSum s fun n _ => (((hconv n).norm).pow 2).const_mul _
    refine le_of_tendsto' ht fun j => le_trans ?_ (hv_w2 (φ j)).2
    exact (hv_w2 (φ j)).1.sum_le_tsum s fun n _ => by positivity
  have hb_summ : Summable fun n => w n ^ 2 * ‖b n‖ ^ 2 :=
    summable_of_sum_le (fun _ => by positivity) hfin_b
  have hb_le : ∑' n, w n ^ 2 * ‖b n‖ ^ 2 ≤ M :=
    Real.tsum_le_of_sum_le (fun _ => by positivity) hfin_b
  have hb_abs : Summable fun n => ‖b n‖ := summable_abs_coeff hb_summ
  obtain ⟨hF_cont, hF_coeff⟩ := continuous_fourierSeries hb_abs
  let F : Cell → ℂ := fun θ => ∑' n, b n * UnitAddTorus.mFourier n θ
  let n_lim : Cell → ℝ := fun θ => (F θ).re
  have hn_cont : Continuous n_lim := Complex.continuous_re.comp hF_cont
  have hcoeff_eq : ∀ j θ,
      (v (φ j) θ : ℂ) = ∑' n, coeff (fun x => (v (φ j) x : ℂ)) n * UnitAddTorus.mFourier n θ := by
    intro j
    have hj_abs : Summable fun n => ‖coeff (fun x => (v (φ j) x : ℂ)) n‖ :=
      summable_abs_coeff (hv_w2 (φ j)).1
    obtain ⟨hFj_cont, hFj_coeff⟩ := continuous_fourierSeries hj_abs
    let Fj : Cell → ℂ := fun θ =>
      ∑' n, coeff (fun x => (v (φ j) x : ℂ)) n * UnitAddTorus.mFourier n θ
    have hvC_mem : MemLp (fun x => (v (φ j) x : ℂ)) 2 μcell := (hmem_v (φ j)).ofReal
    have hFj_mem : MemLp Fj 2 μcell :=
      (hFj_cont.memLp_top_of_hasCompactSupport (.of_compactSpace _) μcell).mono_exponent le_top
    have hae : (fun x => (v (φ j) x : ℂ)) =ᵐ[μcell] Fj := by
      have hRG : cellToLp hvC_mem = cellToLp hFj_mem := by
        apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
        ext k
        rw [← coeff_eq_repr hvC_mem k, ← coeff_eq_repr hFj_mem k]
        exact (hFj_coeff k).symm
      have hRGae : (cellToLp hvC_mem : Cell → ℂ) =ᵐ[μcell] (cellToLp hFj_mem : Cell → ℂ) := by
        rw [hRG]
      exact hvC_mem.coeFn_toLp.symm.trans (hRGae.trans hFj_mem.coeFn_toLp)
    have : Measure.IsOpenPosMeasure μcell := isOpenPosMeasure_μcell
    have h_eq := Continuous.ae_eq_iff_eq μcell (Complex.continuous_ofReal.comp (hv_cont (φ j)))
      hFj_cont
    exact congrFun (h_eq.mp hae)
  have htsum_tend : Tendsto (fun j => ∑' n, ‖coeff (fun θ => (v (φ j) θ : ℂ)) n - b n‖)
      atTop (𝓝 0) :=
    tendsto_tsum_norm_sub_of_weighted_sq (fun j n => coeff (fun θ => (v (φ j) θ : ℂ)) n) b M
      (fun j => (hv_w2 (φ j)).1) (fun j => (hv_w2 (φ j)).2) hb_summ hb_le hconv
  have hunif_C : TendstoUniformly (fun j θ => (v (φ j) θ : ℂ)) F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp htsum_tend ε hε)] with j hj θ
    rw [dist_comm, Complex.dist_eq, hcoeff_eq j θ]
    have hs1 : Summable fun n => coeff (fun x => (v (φ j) x : ℂ)) n * UnitAddTorus.mFourier n θ :=
      Summable.of_norm (by
        simpa [norm_mul, norm_mFourier_apply] using summable_abs_coeff (hv_w2 (φ j)).1)
    have hs2 : Summable fun n => b n * UnitAddTorus.mFourier n θ :=
      Summable.of_norm (by simpa [norm_mul, norm_mFourier_apply] using hb_abs)
    rw [← hs1.tsum_sub hs2]
    have hdiff_n : Summable fun n =>
        ‖coeff (fun x => (v (φ j) x : ℂ)) n * UnitAddTorus.mFourier n θ -
          b n * UnitAddTorus.mFourier n θ‖ := by
      have h' : Summable fun n => ‖coeff (fun x => (v (φ j) x : ℂ)) n - b n‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n => norm_sub_le _ _) ((summable_abs_coeff (hv_w2 (φ j)).1).add hb_abs)
      refine h'.congr fun n => ?_
      rw [← sub_mul, norm_mul, norm_mFourier_apply, mul_one]
    have h1 : ‖∑' n, (coeff (fun x => (v (φ j) x : ℂ)) n * UnitAddTorus.mFourier n θ -
        b n * UnitAddTorus.mFourier n θ)‖ ≤
        ∑' n, ‖coeff (fun x => (v (φ j) x : ℂ)) n - b n‖ := by
      refine (norm_tsum_le_tsum_norm hdiff_n).trans_eq (tsum_congr fun n => ?_)
      rw [← sub_mul, norm_mul, norm_mFourier_apply, mul_one]
    have hj' : ∑' n, ‖coeff (fun x => (v (φ j) x : ℂ)) n - b n‖ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)] using hj
    exact lt_of_le_of_lt h1 hj'
  have hunif : TendstoUniformly (v ∘ φ) n_lim atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif_C ⊢
    intro ε hε
    filter_upwards [hunif_C ε hε] with j hj θ
    rw [Function.comp_apply, Real.dist_eq, abs_sub_comm]
    have hre : |v (φ j) θ - (F θ).re| = |((v (φ j) θ : ℂ) - F θ).re| := by simp
    have hle := Complex.abs_re_le_norm ((v (φ j) θ : ℂ) - F θ)
    have hdist : dist (F θ) (v (φ j) θ : ℂ) = ‖(v (φ j) θ : ℂ) - F θ‖ := by
      rw [dist_comm, Complex.dist_eq]
    rw [hre]
    exact lt_of_le_of_lt hle (hdist ▸ hj θ)
  have hF_real : ∀ θ, F θ = (n_lim θ : ℂ) := fun θ => by
    have hpt : Tendsto (fun j => (v (φ j) θ : ℂ)) atTop (𝓝 (F θ)) := hunif_C.tendsto_at θ
    have him : Tendsto (fun j => ((v (φ j) θ : ℂ)).im) atTop (𝓝 (F θ).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hpt
    have him0 : (F θ).im = 0 := tendsto_nhds_unique him (by simp)
    exact Complex.ext rfl him0
  have hn_coeff : ∀ k, coeff (fun θ => (n_lim θ : ℂ)) k = b k := fun k => by
    have hfun : (fun θ => (n_lim θ : ℂ)) = F := funext fun θ => (hF_real θ).symm
    rw [hfun]
    exact hF_coeff k
  refine ⟨φ, n_lim, hφ, hn_cont, hunif, fun k => ?_⟩
  rw [hn_coeff k]
  exact hconv k

private lemma coeff_ofReal_eq_re_add_im (k : Fin 3 → ℤ) {u : Cell → ℝ} (hu : Integrable u μcell) :
    coeff (fun θ => (u θ : ℂ)) k =
      ((∫ θ, u θ * (UnitAddTorus.mFourier (-k) θ).re ∂μcell : ℝ) : ℂ) +
        Complex.I * ((∫ θ, u θ * (UnitAddTorus.mFourier (-k) θ).im ∂μcell : ℝ) : ℂ) := by
  let cRe : Cell → ℝ := fun θ => (UnitAddTorus.mFourier (-k) θ).re
  let cIm : Cell → ℝ := fun θ => (UnitAddTorus.mFourier (-k) θ).im
  have hcRe_cont : Continuous cRe :=
    Complex.continuous_re.comp (UnitAddTorus.mFourier (-k)).continuous
  have hcIm_cont : Continuous cIm :=
    Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous
  have h1 : Integrable (fun θ => u θ * cRe θ) μcell := by
    simpa [mul_comm] using
      hu.bdd_mul hcRe_cont.aestronglyMeasurable (Eventually.of_forall fun θ => by
        have hle := Complex.abs_re_le_norm (UnitAddTorus.mFourier (-k) θ)
        rw [norm_mFourier_apply] at hle
        exact hle)
  have h2 : Integrable (fun θ => u θ * cIm θ) μcell := by
    simpa [mul_comm] using
      hu.bdd_mul hcIm_cont.aestronglyMeasurable (Eventually.of_forall fun θ => by
        have hle := Complex.abs_im_le_norm (UnitAddTorus.mFourier (-k) θ)
        rw [norm_mFourier_apply] at hle
        exact hle)
  have h1C : Integrable (fun θ => ((u θ * cRe θ : ℝ) : ℂ)) μcell :=
    Complex.ofRealCLM.integrable_comp h1
  have h2C : Integrable (fun θ => Complex.I * ((u θ * cIm θ : ℝ) : ℂ)) μcell :=
    (Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I
  unfold coeff
  have hid : (fun θ => UnitAddTorus.mFourier (-k) θ * (u θ : ℂ)) =
      fun θ => ((u θ * cRe θ : ℝ) : ℂ) + Complex.I * ((u θ * cIm θ : ℝ) : ℂ) := by
    funext θ
    apply Complex.ext
    · simp [cRe, cIm]; ring
    · simp [cRe, cIm]; ring
  rw [hid, integral_add h1C h2C, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal]

private lemma isLaplacian_of_weak_subseq (A : Lattice) (w_seq lap_seq : ℕ → Cell → ℝ)
    (n_lim : Cell → ℝ) (hn_cont : Continuous n_lim)
    (hcoeff_conv : ∀ k, Tendsto (fun j => coeff (fun θ => (w_seq j θ : ℂ)) k) atTop
      (𝓝 (coeff (fun θ => (n_lim θ : ℂ)) k)))
    (C₀ : ℝ) (hlap : ∀ j, IsLaplacian A (w_seq j) (lap_seq j) ∧
      eLpNorm (lap_seq j) 2 μcell ≤ ENNReal.ofReal C₀) :
    InW2p A 2 n_lim := by
  have h2eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hlap_mem : ∀ j, MemLp (lap_seq j) (ENNReal.ofReal 2) μcell := fun j => by
    rw [h2eq]
    exact (hlap j).2.trans_lt ENNReal.ofReal_lt_top
  have hlap_bd : ∀ j, eLpNorm (lap_seq j) (ENNReal.ofReal 2) μcell ≤ ENNReal.ofReal C₀ := fun j => by
    rw [h2eq]
    exact (hlap j).2
  obtain ⟨ψ, g_lim, hψ, hg_mem, _, hweak_g⟩ :=
    weak_subseq (by norm_num : (1 : ℝ) < 2) hlap_mem hlap_bd
  have hg_mem2 : MemLp g_lim 2 μcell := by simpa [h2eq] using hg_mem
  have hconj2 : ENNReal.ofReal (2 / (2 - 1)) = (2 : ℝ≥0∞) := by norm_num
  have hlap_lim : IsLaplacian A n_lim g_lim := by
    refine ⟨hn_cont.integrable_of_hasCompactSupport (.of_compactSpace _),
      hg_mem2.integrable one_le_two, fun k => ?_⟩
    let cRe : Cell → ℝ := fun θ => (UnitAddTorus.mFourier (-k) θ).re
    let cIm : Cell → ℝ := fun θ => (UnitAddTorus.mFourier (-k) θ).im
    have hcRe_mem : MemLp cRe (ENNReal.ofReal (2 / (2 - 1))) μcell := by
      rw [hconj2]
      exact ((Complex.continuous_re.comp (UnitAddTorus.mFourier (-k)).continuous).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) μcell).mono_exponent le_top
    have hcIm_mem : MemLp cIm (ENNReal.ofReal (2 / (2 - 1))) μcell := by
      rw [hconj2]
      exact ((Complex.continuous_im.comp (UnitAddTorus.mFourier (-k)).continuous).memLp_top_of_hasCompactSupport
        (.of_compactSpace _) μcell).mono_exponent le_top
    have htRe := hweak_g cRe hcRe_mem
    have htIm := hweak_g cIm hcIm_mem
    have hcoeff_g_tend : Tendsto (fun j => coeff (fun θ => (lap_seq (ψ j) θ : ℂ)) k) atTop
        (𝓝 (coeff (fun θ => (g_lim θ : ℂ)) k)) := by
      rw [coeff_ofReal_eq_re_add_im k (hg_mem2.integrable one_le_two)]
      have heq_j : (fun j => coeff (fun θ => (lap_seq (ψ j) θ : ℂ)) k) =
          fun j => ((∫ θ, lap_seq (ψ j) θ * cRe θ ∂μcell : ℝ) : ℂ) +
            Complex.I * ((∫ θ, lap_seq (ψ j) θ * cIm θ ∂μcell : ℝ) : ℂ) := by
        funext j; exact coeff_ofReal_eq_re_add_im k (hlap (ψ j)).1.2.1
      rw [heq_j]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp htRe).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp htIm).const_mul Complex.I)
    have hcoeff_lap_tend : Tendsto (fun j => coeff (fun θ => (lap_seq (ψ j) θ : ℂ)) k) atTop
        (𝓝 ((A.lapSymbol k : ℂ) * coeff (fun θ => (n_lim θ : ℂ)) k)) := by
      have heq_j : (fun j => coeff (fun θ => (lap_seq (ψ j) θ : ℂ)) k) =
          fun j => (A.lapSymbol k : ℂ) * coeff (fun θ => (w_seq (ψ j) θ : ℂ)) k := by
        funext j; exact (hlap (ψ j)).1.2.2 k
      rw [heq_j]
      exact ((hcoeff_conv k).comp hψ.tendsto_atTop).const_mul (A.lapSymbol k : ℂ)
    exact tendsto_nhds_unique hcoeff_g_tend hcoeff_lap_tend
  exact ⟨(hn_cont.memLp_top_of_hasCompactSupport (.of_compactSpace _) μcell).mono_exponent le_top,
    g_lim, hlap_lim, hg_mem2⟩

/-- Any sequence of continuous cell functions with a uniform `H²` bound has a subsequence
converging uniformly on `Cell` to a continuous `H²` function. -/
theorem h2_uniform_subseq (A : Lattice) (v : ℕ → Cell → ℝ)
    (hv_cont : ∀ j, Continuous (v j))
    (hv_h2 : ∃ C : ℝ, ∀ j, eLpNorm (v j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (v j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (n : Cell → ℝ),
      StrictMono φ ∧ Continuous n ∧ InW2p A 2 n ∧ TendstoUniformly (v ∘ φ) n atTop := by
  obtain ⟨φ, n_lim, hφ, hn_cont, hunif, hconv⟩ := h2_uniform_fourier_subseq A v hv_cont hv_h2
  obtain ⟨C, hC_bd⟩ := hv_h2
  let lapSeq : ℕ → Cell → ℝ := fun j => (hC_bd (φ j)).2.choose
  have hlap_seq : ∀ j, IsLaplacian A (v (φ j)) (lapSeq j) ∧
      eLpNorm (lapSeq j) 2 μcell ≤ ENNReal.ofReal C := fun j =>
    (hC_bd (φ j)).2.choose_spec
  have hw2 : InW2p A 2 n_lim :=
    isLaplacian_of_weak_subseq A (v ∘ φ) lapSeq n_lim hn_cont hconv C hlap_seq
  exact ⟨φ, n_lim, hφ, hn_cont, hw2, hunif⟩

private lemma tendsto_phys_test_of_tendstoUniformly (A : Lattice)
    {v : ℕ → Cell → ℝ} {n : Cell → ℝ}
    (hv : ∀ j, Continuous (v j)) (hn : Continuous n)
    (hunif : TendstoUniformly v n atTop) (f : C(Cell, ℝ)) :
    Tendsto (fun j => A.vol * (∫ x, f x * v j x ∂μcell)) atTop
      (𝓝 (A.vol * (∫ x, f x * n x ∂μcell))) := by
  refine Tendsto.const_mul A.vol ?_
  have hbound_n : ∃ Bn : ℝ, ∀ x : Cell, |n x| ≤ Bn := by
    obtain ⟨Bn, hBn⟩ := (isCompact_univ : IsCompact (Set.univ : Set Cell)).bddAbove_image
      hn.abs.continuousOn
    exact ⟨Bn, fun x => hBn ⟨x, Set.mem_univ x, rfl⟩⟩
  have hbound_f : ∃ Bf : ℝ, ∀ x : Cell, |f x| ≤ Bf := by
    obtain ⟨Bf, hBf⟩ := (isCompact_univ : IsCompact (Set.univ : Set Cell)).bddAbove_image
      f.continuous.abs.continuousOn
    exact ⟨Bf, fun x => hBf ⟨x, Set.mem_univ x, rfl⟩⟩
  obtain ⟨Bn, hBn⟩ := hbound_n
  obtain ⟨Bf, hBf⟩ := hbound_f
  have h1 : ∀ᶠ j in atTop, ∀ x : Cell, |v j x - n x| ≤ 1 := by
    filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) 1 zero_lt_one] with j hj x
    have hjx := hj x
    rw [Real.dist_eq, abs_sub_comm] at hjx
    exact hjx.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  let tail : ℕ → Cell → ℝ := fun k x => v (k + N) x
  have h_shift : Tendsto (fun k => ∫ x, f x * tail k x ∂μcell) atTop
      (𝓝 (∫ x, f x * n x ∂μcell)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Bf * (Bn + 1))
      (fun k => (f.continuous.mul (hv (k + N))).aestronglyMeasurable)
      (integrable_const _) (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have hv_le : |tail k x| ≤ Bn + 1 := by
        have hdiff := hN (k + N) (Nat.le_add_left N k) x
        have htri : |tail k x| ≤ |tail k x - n x| + |n x| := by
          simpa [sub_eq_add_neg] using abs_add_le (tail k x - n x) (n x)
        linarith [hBn x]
      exact mul_le_mul (hBf x) hv_le (abs_nonneg _) (le_trans (abs_nonneg _) (hBf x))
    · refine Eventually.of_forall fun x => ?_
      have hpt : Tendsto (fun k => tail k x) atTop (𝓝 (n x)) :=
        (hunif.tendsto_at x).comp (tendsto_add_atTop_nat N)
      exact tendsto_const_nhds.mul hpt
  rw [← tendsto_add_atTop_iff_nat N]
  exact h_shift

/-- A uniform `H²` bound on continuous nonnegative cell densities of mass `q` gives a strictly
monotone subsequence whose physical density measures converge weakly against every `f : C(Cell, ℝ)`
to a finite Borel measure `ν` on `Cell`. -/
theorem ground_density_measure_subseq (A : Lattice) (q : ℝ) (u : ℕ → Cell → ℝ)
    (hu_cont : ∀ j, Continuous (u j))
    (hu_nonneg : ∀ j x, 0 ≤ u j x)
    (hu_mass : ∀ j, A.vol * (∫ x, u j x ∂μcell) = q)
    (hu_h2 : ∃ C : ℝ, ∀ j, eLpNorm (u j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (u j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (ν : Measure Cell),
      StrictMono φ ∧ IsFiniteMeasure ν ∧
      ∀ f : C(Cell, ℝ),
        Tendsto (fun j => A.vol * (∫ x, f x * u (φ j) x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have _ := hu_mass
  obtain ⟨φ, n, hφ, hn_cont, _, hunif⟩ := h2_uniform_subseq A u hu_cont hu_h2
  have hn_nonneg : ∀ x, 0 ≤ n x := fun x =>
    ge_of_tendsto (hunif.tendsto_at x) (Eventually.of_forall fun j => hu_nonneg (φ j) x)
  refine ⟨φ, physDensityMeasure A n, hφ, isFiniteMeasure_physDensityMeasure A hn_cont, fun f => ?_⟩
  rw [integral_physDensityMeasure A hn_cont hn_nonneg f]
  exact tendsto_phys_test_of_tendstoUniformly A (fun j => hu_cont (φ j)) hn_cont hunif f

private lemma extract_strictMono_of_frequently {P : ℕ → Prop} (h : ∀ N, ∃ j ≥ N, P j) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, P (ψ k) := by
  let ψ : ℕ → ℕ := Nat.rec (h 0).choose (fun _ prev => (h (prev + 1)).choose)
  have hψ : StrictMono ψ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (h (ψ k + 1)).choose_spec.1
  refine ⟨ψ, hψ, fun k => ?_⟩
  cases k with
  | zero => exact (h 0).choose_spec.2
  | succ k => exact (h (ψ k + 1)).choose_spec.2

/-- Identifying a weakly convergent sequence of `H²`-bounded continuous nonnegative densities with a
continuous `H²` representative realizing the limiting measure `ν`, preserving mass `q` and any
eventual common pointwise lower bound `m`, and establishing uniform convergence of the full sequence. -/
theorem ground_limit_mass_h2_floor (A : Lattice) (q : ℝ) (ν : Measure Cell) [IsFiniteMeasure ν]
    (u : ℕ → Cell → ℝ)
    (hu_cont : ∀ j, Continuous (u j))
    (hu_nonneg : ∀ j x, 0 ≤ u j x)
    (hu_mass : ∀ j, A.vol * (∫ x, u j x ∂μcell) = q)
    (hu_h2 : ∃ C : ℝ, ∀ j, eLpNorm (u j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (u j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C)
    (hweak : ∀ f : C(Cell, ℝ),
      Tendsto (fun j => A.vol * (∫ x, f x * u j x ∂μcell)) atTop (𝓝 (∫ x, f x ∂ν)))
    (m : ℝ) (hm : ∀ᶠ j in atTop, ∀ x, m ≤ u j x) :
    ∃ n : Cell → ℝ,
      Continuous n ∧ InW2p A 2 n ∧ (∀ x, m ≤ n x) ∧
      A.vol * (∫ x, n x ∂μcell) = q ∧
      (∀ f : C(Cell, ℝ), A.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν) ∧
      TendstoUniformly u n atTop := by
  have _ := hu_nonneg
  obtain ⟨φ, n, hφ, hn_cont, hn_w2, hunif_sub⟩ := h2_uniform_subseq A u hu_cont hu_h2
  have hm_sub : ∀ᶠ j in atTop, ∀ x, m ≤ u (φ j) x := hφ.tendsto_atTop.eventually hm
  have hm_n : ∀ x, m ≤ n x := fun x => by
    have hpt : Tendsto (fun j => u (φ j) x) atTop (𝓝 (n x)) := hunif_sub.tendsto_at x
    have hmj : ∀ᶠ j in atTop, m ≤ u (φ j) x := hm_sub.mono fun _ h => h x
    exact ge_of_tendsto hpt hmj
  have htest_n : ∀ f : C(Cell, ℝ), A.vol * (∫ x, f x * n x ∂μcell) = ∫ x, f x ∂ν := fun f => by
    have ht1 := tendsto_phys_test_of_tendstoUniformly A (fun j => hu_cont (φ j)) hn_cont hunif_sub f
    have ht2 := (hweak f).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique ht1 ht2
  have hmass_n : A.vol * (∫ x, n x ∂μcell) = q := by
    have h1 := tendsto_phys_test_of_tendstoUniformly A (fun j => hu_cont (φ j)) hn_cont hunif_sub 1
    have h1' : Tendsto (fun j => A.vol * (∫ x, u (φ j) x ∂μcell)) atTop
        (𝓝 (A.vol * (∫ x, n x ∂μcell))) := by
      simpa using h1
    have hconst : Tendsto (fun j => A.vol * (∫ x, u (φ j) x ∂μcell)) atTop (𝓝 q) := by
      simp_rw [hu_mass]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h1' hconst
  have hunif_full : TendstoUniformly u n atTop := by
    by_contra hnot
    rw [Metric.tendstoUniformly_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∀ N : ℕ, ∃ j ≥ N, ∃ x : Cell, ε ≤ dist (n x) (u j x) := by
      intro N
      by_contra hnone
      push Not at hnone
      exact hfreq (eventually_atTop.mpr ⟨N, fun j hj => by push Not; exact hnone j hj⟩)
    obtain ⟨ψ, hψ, hbad⟩ := extract_strictMono_of_frequently hfreq'
    obtain ⟨τ, n', hτ, hn'_cont, _, hunif_sub'⟩ :=
      h2_uniform_subseq A (u ∘ ψ) (fun k => hu_cont (ψ k))
        (by
          obtain ⟨C, hC⟩ := hu_h2
          exact ⟨C, fun k => hC (ψ k)⟩)
    have hφ' : StrictMono (ψ ∘ τ) := hψ.comp hτ
    have htest_n' : ∀ f : C(Cell, ℝ), A.vol * (∫ x, f x * n' x ∂μcell) = ∫ x, f x ∂ν := fun f => by
      have ht1 := tendsto_phys_test_of_tendstoUniformly A (fun k => hu_cont (ψ (τ k)))
        hn'_cont hunif_sub' f
      have ht2 := (hweak f).comp hφ'.tendsto_atTop
      exact tendsto_nhds_unique ht1 ht2
    let diff : C(Cell, ℝ) := ⟨fun x => n' x - n x, hn'_cont.sub hn_cont⟩
    have hdiff_int : ∫ x, (n' x - n x) ^ 2 ∂μcell = 0 := by
      have h1 : A.vol * (∫ x, diff x * n' x ∂μcell) = A.vol * (∫ x, diff x * n x ∂μcell) :=
        (htest_n' diff).trans (htest_n diff).symm
      have h2 : ∫ x, diff x * n' x ∂μcell = ∫ x, diff x * n x ∂μcell :=
        mul_left_cancel₀ (vol_pos A).ne' h1
      have hi1 : Integrable (fun x => diff x * n' x) μcell :=
        (diff.continuous.mul hn'_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi2 : Integrable (fun x => diff x * n x) μcell :=
        (diff.continuous.mul hn_cont).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsub : (∫ x, diff x * n' x - diff x * n x ∂μcell) = 0 := by
        rw [integral_sub hi1 hi2, h2, sub_self]
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [diff]
      ring
    have hae0 : (fun x : Cell => (n' x - n x) ^ 2) =ᵐ[μcell] 0 := by
      refine (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ?_).mp hdiff_int
      exact ((hn'_cont.sub hn_cont).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have : Measure.IsOpenPosMeasure μcell := isOpenPosMeasure_μcell
    have h_eq0 := (Continuous.ae_eq_iff_eq μcell ((hn'_cont.sub hn_cont).pow 2) continuous_const).mp hae0
    have hn_eq : n' = n := by
      funext x
      have hx := congrFun h_eq0 x
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [hn_eq] at hunif_sub'
    obtain ⟨k, hk⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp hunif_sub') ε hε)
    obtain ⟨x, hx⟩ := hbad (τ k)
    exact (not_le_of_gt (hk k le_rfl x)) hx
  exact ⟨n, hn_cont, hn_w2, hm_n, hmass_n, htest_n, hunif_full⟩

end ThermalCrystals.Ground
