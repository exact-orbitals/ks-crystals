module

public import ThermalCrystals.H2Cont
public import ThermalCrystals.WeakCompact
public import ThermalCrystals.Laplacian

/-!
# Limits of densities on the cell

* `physDensityMeasure A n`: the measure on the cell with density `n` with respect to the volume.
* `h2_uniform_subseq`: a sequence of continuous functions that is bounded in `H²` has a uniformly
  convergent subsequence.
-/

open MeasureTheory Filter Topology Real Complex
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals.Ground

open ThermalCrystals

/-- The measure on the cell of the lattice `A` with density `n`. The volume is `A.vol` times the
probability measure `μcell`. -/
def physDensityMeasure (A : Lattice) (n : Cell → ℝ) : Measure Cell :=
  μcell.withDensity fun x => ENNReal.ofReal (A.vol * n x)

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
  have hinv := summable_weight_inv_sq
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

/-- A sequence of continuous functions on the cell that is bounded in `H²` has a uniformly
convergent subsequence. -/
theorem h2_uniform_subseq (A : Lattice) (v : ℕ → Cell → ℝ)
    (hv_cont : ∀ j, Continuous (v j))
    (hv_h2 : ∃ C : ℝ, ∀ j, eLpNorm (v j) 2 μcell ≤ ENNReal.ofReal C ∧
      ∃ g, IsLaplacian A (v j) g ∧ eLpNorm g 2 μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (n : Cell → ℝ),
      StrictMono φ ∧ Continuous n ∧ TendstoUniformly (v ∘ φ) n atTop := by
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
  obtain ⟨hF_cont, -⟩ := continuous_fourierSeries hb_abs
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
  exact ⟨φ, n_lim, hφ, hn_cont, hunif⟩

/-- Uniform convergence of continuous densities implies convergence of the integrals against every
continuous function. -/
theorem tendsto_phys_test_of_tendstoUniformly (A : Lattice)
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

end ThermalCrystals.Ground
