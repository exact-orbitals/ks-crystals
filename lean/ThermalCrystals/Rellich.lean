import ThermalCrystals.ProbeFree

/-!
# Thermal crystals: Rellich compactness on the cell (Fourier form)

* `parseval`: for `f ∈ L²(μcell)`, `Σ ‖coeff f n‖² = ∫ ‖f‖²` (through `mFourierBasis`;
  `coeff f n` is the `n`-th coordinate of the `L²` class, `coeff_eq_repr`).
* `rellich`: a sequence bounded in the Fourier `H¹` norm `Σ (1 + |n|²)|f̂(n)|² ≤ C` has a
  subsequence converging in `L²(μcell)` to some `g ∈ H¹` with the same bound.
* `rellich_coeff`: the same, together with coefficientwise convergence.

Proof: the coefficients lie in the compact box `∏ₙ closedBall 0 √C` (metrizable, `ℤ³`
countable), giving a coefficientwise convergent subsequence; Fatou on finite partial sums bounds
the limit; `g` is `mFourierBasis.repr.symm` of the limit; the tail outside `[-K, K]³` is at most
`4C/(K+1)` (`tendsto_tsum_sq_sub_of_weighted`).
-/

open MeasureTheory Filter Topology Complex
open scoped ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

/-- The `L²(μcell)` class of an `L²` cell function. -/
def cellToLp {f : Cell → ℂ} (hf : MemLp f 2 μcell) : Lp ℂ 2 μcell := hf.toLp f

lemma mFourierCoeff_eq_coeff (F : Lp ℂ 2 μcell) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n = coeff (F : Cell → ℂ) n := by
  unfold UnitAddTorus.mFourierCoeff coeff
  change ∫ θ, UnitAddTorus.mFourier (-n) θ • (F : Cell → ℂ) θ ∂μcell = _
  rfl

lemma coeff_coeFn_eq_repr (G : Lp ℂ 2 μcell) (n : Fin 3 → ℤ) :
    coeff (G : Cell → ℂ) n = (UnitAddTorus.mFourierBasis (d := Fin 3)).repr G n := by
  have hbr := UnitAddTorus.mFourierBasis_repr (d := Fin 3) G n
  rw [hbr]
  exact (mFourierCoeff_eq_coeff G n).symm

lemma coeff_congr_ae {f g : Cell → ℂ} (h : f =ᵐ[μcell] g) (n : Fin 3 → ℤ) :
    coeff f n = coeff g n := by
  unfold coeff
  refine integral_congr_ae ?_
  filter_upwards [h] with θ hθ
  rw [hθ]

lemma coeff_eq_repr {f : Cell → ℂ} (hf : MemLp f 2 μcell) (n : Fin 3 → ℤ) :
    coeff f n = (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (cellToLp hf) n := by
  rw [← coeff_coeFn_eq_repr]
  exact coeff_congr_ae hf.coeFn_toLp.symm n

/-- **Parseval** on the cell. -/
theorem parseval {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (fun n => ‖coeff f n‖ ^ 2) (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin 3) (cellToLp hf)
  have h2 : ∫ θ, ‖f θ‖ ^ 2 ∂μcell = ∫ θ, ‖(cellToLp hf : Cell → ℂ) θ‖ ^ 2 ∂μcell := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with θ hθ
    rw [cellToLp, hθ]
  rw [h2]
  have h3 : (fun n => ‖coeff f n‖ ^ 2) =
      fun n => ‖UnitAddTorus.mFourierCoeff (cellToLp hf : Cell → ℂ) n‖ ^ 2 := by
    funext n
    rw [coeff_eq_repr hf, mFourierCoeff_eq_coeff, coeff_coeFn_eq_repr]
  rw [h3]
  exact h

lemma weight_ge_of_not_mem (K : ℕ) (n : Fin 3 → ℤ)
    (hn : n ∉ Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(K : ℤ)) K)) :
    (K : ℝ) + 1 ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by
  rw [Fintype.mem_piFinset] at hn
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  rw [Finset.mem_Icc] at hi
  have hK : (K : ℝ) + 1 ≤ |(n i : ℝ)| := by
    have : (K : ℤ) + 1 ≤ |n i| := by
      rcases abs_cases (n i) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have hsq : ((K : ℝ) + 1) ^ 2 ≤ ((n i : ℝ)) ^ 2 := by
    rw [← sq_abs (n i : ℝ)]
    exact pow_le_pow_left₀ (by positivity) hK 2
  have hsum : ((n i : ℝ)) ^ 2 ≤ ∑ j, ((n j : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun j => ((n j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith

/-- Tail estimate: a coefficientwise convergent sequence bounded in the weighted `ℓ²` norm
converges in `ℓ²`. -/
lemma tendsto_tsum_sq_sub_of_weighted (a : ℕ → (Fin 3 → ℤ) → ℂ) (b : (Fin 3 → ℤ) → ℂ) (C : ℝ)
    (ha_summ : ∀ j, Summable fun n : Fin 3 → ℤ => (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖a j n‖ ^ 2)
    (ha : ∀ j, ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖a j n‖ ^ 2 ≤ C)
    (hb_summ : Summable fun n : Fin 3 → ℤ => (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖b n‖ ^ 2)
    (hb : ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖b n‖ ^ 2 ≤ C)
    (hconv : ∀ n, Tendsto (fun j => a j n) atTop (𝓝 (b n))) :
    Tendsto (fun j => ∑' n, ‖a j n - b n‖ ^ 2) atTop (𝓝 0) := by
  set w : (Fin 3 → ℤ) → ℝ := fun n => 1 + ∑ i, ((n i : ℝ)) ^ 2 with hw
  have hw1 : ∀ n, 1 ≤ w n := fun n => by
    simp only [hw]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg ((n i : ℝ)))]
  have hC : 0 ≤ C := le_trans (tsum_nonneg fun n => by positivity) hb
  have hpt : ∀ x y : ℂ, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    have := norm_sub_le x y
    have h0 := norm_nonneg (x - y)
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have hdiff_summ : ∀ j, Summable fun n => ‖a j n - b n‖ ^ 2 := fun j => by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (((ha_summ j).mul_left 2).add (hb_summ.mul_left 2))
    have h1 := hpt (a j n) (b n)
    have h2 : ‖a j n‖ ^ 2 ≤ w n * ‖a j n‖ ^ 2 := le_mul_of_one_le_left (by positivity) (hw1 n)
    have h3 : ‖b n‖ ^ 2 ≤ w n * ‖b n‖ ^ 2 := le_mul_of_one_le_left (by positivity) (hw1 n)
    simp only [hw] at h2 h3 ⊢
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (8 * C / ε)
  set S := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-(K : ℤ)) K) with hS
  have hfin : Tendsto (fun j => ∑ n ∈ S, ‖a j n - b n‖ ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun j => ∑ n ∈ S, ‖a j n - b n‖ ^ 2) atTop
        (𝓝 (∑ n ∈ S, ‖b n - b n‖ ^ 2)) :=
      tendsto_finsetSum S fun n _ =>
        (((hconv n).sub tendsto_const_nhds).norm).pow 2
    simpa using this
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have hNj := hN j hj
  rw [Real.dist_eq, sub_zero] at hNj ⊢
  have hfs_nn : 0 ≤ ∑ n ∈ S, ‖a j n - b n‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  rw [abs_of_nonneg hfs_nn] at hNj
  rw [abs_of_nonneg (tsum_nonneg fun _ => by positivity)]
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  set c : ℝ := 2 / ((K : ℝ) + 1) with hc
  have hbound : ∀ n, ‖a j n - b n‖ ^ 2 ≤ (if n ∈ S then ‖a j n - b n‖ ^ 2 else 0) +
      c * (w n * ‖a j n‖ ^ 2 + w n * ‖b n‖ ^ 2) := fun n => by
    by_cases hn : n ∈ S
    · simp only [hn, ite_true]
      have : 0 ≤ c * (w n * ‖a j n‖ ^ 2 + w n * ‖b n‖ ^ 2) := by
        have := hw1 n; positivity
      linarith
    · simp only [hn, ite_false, zero_add]
      have hwn := weight_ge_of_not_mem K n hn
      have h1 := hpt (a j n) (b n)
      have : 2 * ‖a j n‖ ^ 2 + 2 * ‖b n‖ ^ 2 ≤ c * (w n * ‖a j n‖ ^ 2 + w n * ‖b n‖ ^ 2) := by
        rw [hc, div_mul_eq_mul_div, le_div_iff₀ hK1]
        have ha0 : 0 ≤ ‖a j n‖ ^ 2 := by positivity
        have hb0 : 0 ≤ ‖b n‖ ^ 2 := by positivity
        simp only [hw]
        nlinarith
      linarith
  have hsumS : Summable fun n => (if n ∈ S then ‖a j n - b n‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := S) fun n hn => by simp [hn]
  have hR : Summable fun n => c * (w n * ‖a j n‖ ^ 2 + w n * ‖b n‖ ^ 2) :=
    ((ha_summ j).add hb_summ).mul_left c
  have hle := Summable.tsum_le_tsum hbound (hdiff_summ j) (hsumS.add hR)
  have hite : ∑' n, (if n ∈ S then ‖a j n - b n‖ ^ 2 else 0) = ∑ n ∈ S, ‖a j n - b n‖ ^ 2 := by
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  rw [hsumS.tsum_add hR, tsum_mul_left, ((ha_summ j)).tsum_add hb_summ, hite] at hle
  have hcC : c * (∑' n, w n * ‖a j n‖ ^ 2 + ∑' n, w n * ‖b n‖ ^ 2) ≤ c * (2 * C) := by
    have hc0 : 0 ≤ c := by positivity
    have haj := ha j
    exact mul_le_mul_of_nonneg_left (by simp only [hw] at *; linarith) hc0
  have hc2 : c * (2 * C) < ε / 2 := by
    rw [hc, div_mul_eq_mul_div, div_lt_iff₀ hK1]
    have : 8 * C < ε * K := by rw [div_lt_iff₀ hε] at hK; linarith
    nlinarith
  linarith


lemma norm_sq_coeff_le {f : Cell → ℂ} {C : ℝ} (hf : MemH1 f)
    (hC : ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2 ≤ C) (n : Fin 3 → ℤ) :
    ‖coeff f n‖ ^ 2 ≤ C := by
  have h1 : (1 : ℝ) ≤ 1 + ∑ i, ((n i : ℝ)) ^ 2 := by
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ((n i : ℝ)))]
  have h2 := hf.2.le_tsum n (fun m _ => by
    have : (0 : ℝ) ≤ 1 + ∑ i, ((m i : ℝ)) ^ 2 := by
      linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ((m i : ℝ)))]
    positivity)
  have h3 : ‖coeff f n‖ ^ 2 ≤ (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2 :=
    le_mul_of_one_le_left (by positivity) h1
  linarith

/-- **Rellich compactness on the cell**, Fourier form, with coefficientwise convergence. -/
theorem rellich_coeff (f : ℕ → Cell → ℂ) (C : ℝ) (hf : ∀ j, MemH1 (f j))
    (hC : ∀ j, ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff (f j) n‖ ^ 2 ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Cell → ℂ, MemH1 g ∧
      ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff g n‖ ^ 2 ≤ C ∧
      Tendsto (fun j => eLpNorm (fun θ => f (φ j) θ - g θ) 2 μcell) atTop (𝓝 0) ∧
      ∀ n, Tendsto (fun j => coeff (f (φ j)) n) atTop (𝓝 (coeff g n)) := by
  set w : (Fin 3 → ℤ) → ℝ := fun n => 1 + ∑ i, ((n i : ℝ)) ^ 2 with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [hw]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg ((n i : ℝ)))]
  have hw1 : ∀ n, 1 ≤ w n := fun n => by
    simp only [hw]; linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      sq_nonneg ((n i : ℝ)))]
  -- compactness of the coefficient box
  let x : ℕ → (Fin 3 → ℤ) → ℂ := fun j n => coeff (f j) n
  let s : Set ((Fin 3 → ℤ) → ℂ) := Set.univ.pi fun _ => Metric.closedBall 0 (Real.sqrt C)
  have hs : IsCompact s := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hxs : ∀ j, x j ∈ s := fun j => by
    intro n _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Real.le_sqrt_of_sq_le (norm_sq_coeff_le (hf j) (hC j) n)
  obtain ⟨b, -, φ, hφ, hlim⟩ := hs.tendsto_subseq hxs
  have hconv : ∀ n, Tendsto (fun j => coeff (f (φ j)) n) atTop (𝓝 (b n)) :=
    tendsto_pi_nhds.mp hlim
  -- Fatou for the weighted sum
  have hfin : ∀ u : Finset (Fin 3 → ℤ), ∑ n ∈ u, w n * ‖b n‖ ^ 2 ≤ C := fun u => by
    have ht : Tendsto (fun j => ∑ n ∈ u, w n * ‖coeff (f (φ j)) n‖ ^ 2) atTop
        (𝓝 (∑ n ∈ u, w n * ‖b n‖ ^ 2)) :=
      tendsto_finsetSum u fun n _ => (((hconv n).norm).pow 2).const_mul _
    refine le_of_tendsto' ht fun j => le_trans ?_ (hC (φ j))
    exact (hf (φ j)).2.sum_le_tsum u (fun n _ => mul_nonneg (hw0 n) (by positivity))
  have hb_nn : 0 ≤ fun n => w n * ‖b n‖ ^ 2 := fun n => mul_nonneg (hw0 n) (by positivity)
  have hb_summ : Summable fun n => w n * ‖b n‖ ^ 2 := summable_of_sum_le hb_nn hfin
  have hb_le : ∑' n, w n * ‖b n‖ ^ 2 ≤ C := Real.tsum_le_of_sum_le hb_nn hfin
  have hb2 : Summable fun n => ‖b n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => le_mul_of_one_le_left (by positivity) (hw1 n)) hb_summ
  have hbℓ : Memℓp b 2 := by
    refine memℓp_gen ?_
    have : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    simp_rw [this, Real.rpow_natCast]
    exact hb2
  let B : lp (fun _ : Fin 3 → ℤ => ℂ) 2 := ⟨b, hbℓ⟩
  let G : Lp ℂ 2 μcell := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm B
  have hGb : ∀ n, coeff (G : Cell → ℂ) n = b n := fun n => by
    rw [coeff_coeFn_eq_repr]
    change ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm B) : _ → ℂ) n = b n
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hGH1 : MemH1 (G : Cell → ℂ) := by
    refine ⟨Lp.memLp G, ?_⟩
    simp_rw [hGb]; exact hb_summ
  refine ⟨φ, hφ, G, hGH1, ?_, ?_, ?_⟩
  · simp_rw [hGb]; exact hb_le
  · -- `L²` convergence
    have hsq := tendsto_tsum_sq_sub_of_weighted (fun j n => coeff (f (φ j)) n) b C
      (fun j => (hf (φ j)).2) (fun j => hC (φ j)) hb_summ hb_le hconv
    let F : ℕ → Lp ℂ 2 μcell := fun j => cellToLp (hf (φ j)).1
    have hnorm : ∀ j, ‖F j - G‖ = Real.sqrt (∑' n, ‖coeff (f (φ j)) n - b n‖ ^ 2) := fun j => by
      have hiso : ‖F j - G‖ = ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr (F j - G)‖ :=
        (LinearIsometryEquiv.norm_map _ _).symm
      rw [hiso]
      set v := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (F j - G)
      have hv : ∀ n, (v : _ → ℂ) n = coeff (f (φ j)) n - b n := fun n => by
        have h' : (v : _ → ℂ) n = ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (F j) : _ → ℂ) n
            - ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G : _ → ℂ) n := by
          have hm : v = (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (F j)
              - (UnitAddTorus.mFourierBasis (d := Fin 3)).repr G :=
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.map_sub (F j) G
          rw [hm]; rfl
        rw [h', coeff_eq_repr (hf (φ j)).1, ← hGb n, coeff_coeFn_eq_repr]
      have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
      have : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      simp_rw [this, Real.rpow_natCast, hv] at h2
      rw [← h2, Real.sqrt_sq (norm_nonneg _)]
    have hFG : Tendsto F atTop (𝓝 G) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [hnorm]
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa [Function.comp_def] using this
    have hed := (tendsto_iff_edist_tendsto_0).mp hFG
    refine hed.congr fun j => ?_
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hf (φ j)).1.coeFn_toLp] with θ hθ
    simp only [Pi.sub_apply, F, cellToLp, hθ]
  · intro n; rw [hGb]; exact hconv n

/-- **Rellich compactness on the cell** (Fourier form). -/
theorem rellich (f : ℕ → Cell → ℂ) (C : ℝ) (hf : ∀ j, MemH1 (f j))
    (hC : ∀ j, ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff (f j) n‖ ^ 2 ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Cell → ℂ, MemH1 g ∧
      ∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff g n‖ ^ 2 ≤ C ∧
      Tendsto (fun j => eLpNorm (fun θ => f (φ j) θ - g θ) 2 μcell) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, g, hg, hgC, hL2, -⟩ := rellich_coeff f C hf hC
  exact ⟨φ, hφ, g, hg, hgC, hL2⟩

end ThermalCrystals
