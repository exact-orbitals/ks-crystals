module

public import ThermalCrystals.Defs
public import ThermalCrystals.FreeElectrons
public import ThermalCrystals.CellMeasure

/-!
# Three-dimensional Fejér means

The Fejér means `fejerMean j f` (`j : ℕ`, order `N = j + 1`) of an integrable function `f` on the
cell are finite trigonometric polynomials. They are continuous (`fejerMean_continuous`), and they
keep every upper and lower bound of `f` (`fejerMean_order_bounds`), because the Fejér kernel is
nonnegative with unit mass. Their Fourier coefficients are those of `f` times finitely supported
weights that lie between zero and one and tend to one (`fejer_spectral_weights`).
-/

open MeasureTheory Set Filter Topology Real Complex
open scoped ContDiff ENNReal ComplexConjugate

@[expose] public noncomputable section

namespace ThermalCrystals

/-! ## Part 1: Measure invariance on `Cell` and 1D / 3D Fejér kernels -/

section FejerKernel

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_of_continuous_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cell → E} (hf : Continuous f) : Integrable f μcell :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The map `φ ↦ θ - φ` of the cell. -/
private def subLeftEquiv (θ : Cell) : Cell ≃ᵐ Cell where
  toFun φ := θ - φ
  invFun φ := θ - φ
  left_inv φ := sub_sub_cancel θ φ
  right_inv φ := sub_sub_cancel θ φ
  measurable_toFun := (continuous_const.sub continuous_id).measurable
  measurable_invFun := (continuous_const.sub continuous_id).measurable

/-- 1D Fejér kernel of order `j + 1` on the unit circle. -/
def fejerKernel1 (j : ℕ) (x : UnitAddCircle) : ℝ :=
  ((j + 1 : ℝ)⁻¹) * ‖∑ k ∈ Finset.range (j + 1), fourier (T := 1) (k : ℤ) x‖ ^ 2

/-- 3D Fejér kernel of order `j + 1` on `Cell`. -/
def fejerKernel (j : ℕ) (θ : Cell) : ℝ :=
  ∏ i : Fin 3, fejerKernel1 j (θ i)

/-- The Fourier coefficients of the Fejér kernel in one dimension. -/
private def fejerCoeff1 (j : ℕ) (m : ℤ) : ℝ :=
  ((j + 1 : ℝ)⁻¹) *
    ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1),
      if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0

/-- The Fourier coefficients of the Fejér kernel on the cell. -/
private def fejerCoeff (j : ℕ) (n : Fin 3 → ℤ) : ℝ :=
  ∏ i : Fin 3, fejerCoeff1 j (n i)

private lemma fejerKernel1_nonneg (j : ℕ) (x : UnitAddCircle) : 0 ≤ fejerKernel1 j x := by
  unfold fejerKernel1
  positivity

private lemma fejerKernel_nonneg (j : ℕ) (θ : Cell) : 0 ≤ fejerKernel j θ :=
  Finset.prod_nonneg fun i _ => fejerKernel1_nonneg j (θ i)

private lemma continuous_fejerKernel1 (j : ℕ) : Continuous (fejerKernel1 j) := by
  unfold fejerKernel1
  refine continuous_const.mul ?_
  have hs : Continuous (fun x : UnitAddCircle =>
      ∑ k ∈ Finset.range (j + 1), fourier (T := 1) (k : ℤ) x) :=
    continuous_finsetSum _ fun k _ => (fourier (T := 1) (k : ℤ)).continuous
  exact hs.norm.pow 2

private lemma continuous_fejerKernel (j : ℕ) : Continuous (fejerKernel j) := by
  unfold fejerKernel
  exact continuous_finsetProd _ fun i _ => (continuous_fejerKernel1 j).comp (continuous_apply i)

private lemma fejerCoeff1_nonneg (j : ℕ) (m : ℤ) : 0 ≤ fejerCoeff1 j m := by
  unfold fejerCoeff1
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_)
  split_ifs <;> norm_num

private lemma fejerCoeff1_le_one (j : ℕ) (m : ℤ) : fejerCoeff1 j m ≤ 1 := by
  unfold fejerCoeff1
  have hinner : ∀ k ∈ Finset.range (j + 1),
      (∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0) ≤ 1 := by
    intro k _
    have huniq : ∀ l₁ ∈ Finset.range (j + 1), ∀ l₂ ∈ Finset.range (j + 1),
        (l₁ : ℤ) - (k : ℤ) = m → (l₂ : ℤ) - (k : ℤ) = m → l₁ = l₂ := by
      intro l₁ _ l₂ _ h₁ h₂
      omega
    by_cases hex : ∃ l₀ ∈ Finset.range (j + 1), (l₀ : ℤ) - (k : ℤ) = m
    · rcases hex with ⟨l₀, hl₀, hml₀⟩
      rw [Finset.sum_eq_single l₀]
      · simp [hml₀]
      · intro l hl hne
        split_ifs with hm
        · exact absurd (huniq l hl l₀ hl₀ hm hml₀) hne
        · rfl
      · intro hnot
        exact absurd hl₀ hnot
    · push Not at hex
      have h0 : ∑ l ∈ Finset.range (j + 1),
          (if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun l hl => by simp [hex l hl]
      rw [h0]
      norm_num
  have hsum : (∑ k ∈ Finset.range (j + 1),
      ∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0) ≤ (j + 1 : ℝ) := by
    calc _ ≤ ∑ _k ∈ Finset.range (j + 1), (1 : ℝ) := Finset.sum_le_sum hinner
      _ = (j + 1 : ℝ) := by simp
  have hpos : (0 : ℝ) < j + 1 := by positivity
  calc ((j + 1 : ℝ)⁻¹) * _ ≤ ((j + 1 : ℝ)⁻¹) * (j + 1 : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma fejerCoeff1_zero_of_le (j : ℕ) {m : ℤ} (hm : j + 1 ≤ m.natAbs) :
    fejerCoeff1 j m = 0 := by
  unfold fejerCoeff1
  suffices h0 : (∑ k ∈ Finset.range (j + 1),
      ∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_range] at hk hl
  split_ifs with h
  · exfalso
    omega
  · rfl

private lemma fejerCoeff1_zero (j : ℕ) : fejerCoeff1 j 0 = 1 := by
  unfold fejerCoeff1
  have hsum : ∀ k ∈ Finset.range (j + 1),
      (∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = 0 then (1 : ℝ) else 0) = 1 := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hne
      split_ifs with h
      · exact absurd (by omega : l = k) hne
      · rfl
    · intro hnot
      exact absurd hk hnot
  rw [Finset.sum_congr rfl hsum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact inv_mul_cancel₀ (by positivity)

private lemma tendsto_fejerCoeff1 (m : ℤ) :
    Tendsto (fun j => fejerCoeff1 j m) atTop (𝓝 1) := by
  have hlow : ∀ j : ℕ, 2 * m.natAbs ≤ j + 1 →
      1 - (2 * (m.natAbs : ℝ)) / (j + 1 : ℝ) ≤ fejerCoeff1 j m := by
    intro j hj
    unfold fejerCoeff1
    have hinner : ∀ k ∈ Finset.Ico m.natAbs (j + 1 - m.natAbs),
        (1 : ℝ) ≤ ∑ l ∈ Finset.range (j + 1),
          if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hl_lt : ((k : ℤ) + m).toNat < j + 1 := by omega
      have hl_eq : ((((k : ℤ) + m).toNat : ℤ)) - (k : ℤ) = m := by omega
      have hsingle : (if ((((k : ℤ) + m).toNat : ℤ)) - (k : ℤ) = m then (1 : ℝ) else 0) ≤
          ∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0 :=
        Finset.single_le_sum
          (f := fun l : ℕ => if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0)
          (fun l _ => by split_ifs <;> norm_num) (Finset.mem_range.mpr hl_lt)
      simp only [hl_eq, ↓reduceIte] at hsingle
      exact hsingle
    have hsub : Finset.Ico m.natAbs (j + 1 - m.natAbs) ⊆ Finset.range (j + 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    have hsum1 : ((j + 1 - 2 * m.natAbs : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Ico m.natAbs (j + 1 - m.natAbs),
          ∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0 := by
      have hcard : (Finset.Ico m.natAbs (j + 1 - m.natAbs)).card = j + 1 - 2 * m.natAbs := by
        rw [Nat.card_Ico]; omega
      calc ((j + 1 - 2 * m.natAbs : ℕ) : ℝ)
          = ∑ _k ∈ Finset.Ico m.natAbs (j + 1 - m.natAbs), (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
        _ ≤ _ := Finset.sum_le_sum hinner
    have hsum2 : ((j + 1 - 2 * m.natAbs : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (j + 1),
          ∑ l ∈ Finset.range (j + 1), if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0 :=
      le_trans hsum1 (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
    have hcast : ((j + 1 - 2 * m.natAbs : ℕ) : ℝ) = (j + 1 : ℝ) - 2 * (m.natAbs : ℝ) := by
      rw [Nat.cast_sub hj]
      push_cast
      ring
    have hpos : (0 : ℝ) < j + 1 := by positivity
    calc 1 - (2 * (m.natAbs : ℝ)) / (j + 1 : ℝ)
        = ((j + 1 : ℝ)⁻¹) * ((j + 1 : ℝ) - 2 * (m.natAbs : ℝ)) := by
            field_simp [hpos.ne']
      _ ≤ ((j + 1 : ℝ)⁻¹) * _ := by
            rw [← hcast]
            exact mul_le_mul_of_nonneg_left hsum2 (by positivity)
  have hlim : Tendsto (fun j : ℕ => 1 - (2 * (m.natAbs : ℝ)) / (j + 1 : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun j : ℕ => (2 * (m.natAbs : ℝ)) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (eventually_atTop.mpr ⟨2 * m.natAbs, fun j hj => hlow j (by omega)⟩)
    (Eventually.of_forall fun j => fejerCoeff1_le_one j m)

private lemma fejerCoeff_nonneg (j : ℕ) (n : Fin 3 → ℤ) : 0 ≤ fejerCoeff j n :=
  Finset.prod_nonneg fun i _ => fejerCoeff1_nonneg j (n i)

private lemma fejerCoeff_le_one (j : ℕ) (n : Fin 3 → ℤ) : fejerCoeff j n ≤ 1 := by
  unfold fejerCoeff
  rw [Fin.prod_univ_three]
  have h01 : fejerCoeff1 j (n 0) * fejerCoeff1 j (n 1) ≤ 1 := by
    nlinarith [fejerCoeff1_nonneg j (n 0), fejerCoeff1_le_one j (n 0),
      fejerCoeff1_nonneg j (n 1), fejerCoeff1_le_one j (n 1)]
  have h01nn : 0 ≤ fejerCoeff1 j (n 0) * fejerCoeff1 j (n 1) :=
    mul_nonneg (fejerCoeff1_nonneg j (n 0)) (fejerCoeff1_nonneg j (n 1))
  nlinarith [fejerCoeff1_nonneg j (n 2), fejerCoeff1_le_one j (n 2)]

private lemma fejerCoeff_zero (j : ℕ) : fejerCoeff j 0 = 1 := by
  simp [fejerCoeff, fejerCoeff1_zero]

private lemma tendsto_fejerCoeff (n : Fin 3 → ℤ) :
    Tendsto (fun j => fejerCoeff j n) atTop (𝓝 1) := by
  unfold fejerCoeff
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin 3)) fun i _ => tendsto_fejerCoeff1 (n i)
  simpa using h

private lemma integral_fourier_haar (r : ℤ) :
    ∫ x : UnitAddCircle, fourier (T := 1) r x ∂AddCircle.haarAddCircle =
      if r = 0 then (1 : ℂ) else 0 := by
  have h := congrFun (fourierCoeff_const (T := 1) (1 : ℂ)) (-r)
  simpa [fourierCoeff, Pi.single_apply, eq_comm] using h

private lemma integral_fourier_mul_fejerKernel1 (j : ℕ) (m : ℤ) :
    ∫ x : UnitAddCircle,
        fourier (T := 1) (-m) x * (fejerKernel1 j x : ℂ) ∂AddCircle.haarAddCircle =
      (fejerCoeff1 j m : ℂ) := by
  have hker : ∀ x : UnitAddCircle, (fejerKernel1 j x : ℂ) =
      ((j + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1),
        fourier (T := 1) ((l : ℤ) - (k : ℤ)) x := by
    intro x
    unfold fejerKernel1
    push_cast
    congr 1
    set S : ℂ := ∑ k ∈ Finset.range (j + 1), fourier (T := 1) (k : ℤ) x
    have hnorm : ((‖S‖ : ℂ) ^ 2) = starRingEnd ℂ S * S := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [hnorm]
    have hconj : starRingEnd ℂ S =
        ∑ k ∈ Finset.range (j + 1), fourier (T := 1) (-(k : ℤ)) x := by
      simp only [S, map_sum, fourier_neg]
    rw [hconj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← fourier_add, neg_add_eq_sub]
  have hfn : (fun x : UnitAddCircle =>
      fourier (T := 1) (-m) x * (fejerKernel1 j x : ℂ)) =
      fun x => ((j + 1 : ℂ)⁻¹) * ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1),
        fourier (T := 1) ((l : ℤ) - (k : ℤ) - m) x := by
    ext x
    rw [hker x, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← fourier_add]
    congr 2
    ring
  rw [hfn, integral_const_mul, integral_finsetSum
    (s := Finset.range (j + 1))
    (f := fun (k : ℕ) (x : UnitAddCircle) =>
      ∑ l ∈ Finset.range (j + 1), fourier (T := 1) ((l : ℤ) - (k : ℤ) - m) x) fun k _ =>
    integrable_finsetSum _ fun l _ =>
      integrable_of_continuous_circle (fourier (T := 1) ((l : ℤ) - (k : ℤ) - m)).continuous]
  have hinner : ∀ k ∈ Finset.range (j + 1),
      (∫ x : UnitAddCircle, ∑ l ∈ Finset.range (j + 1),
        fourier (T := 1) ((l : ℤ) - (k : ℤ) - m) x ∂AddCircle.haarAddCircle) =
      ∑ l ∈ Finset.range (j + 1),
        if (l : ℤ) - (k : ℤ) = m then (1 : ℂ) else 0 := by
    intro k _
    rw [integral_finsetSum
      (s := Finset.range (j + 1))
      (f := fun (l : ℕ) (x : UnitAddCircle) => fourier (T := 1) ((l : ℤ) - (k : ℤ) - m) x)
      fun l _ => integrable_of_continuous_circle
        (fourier (T := 1) ((l : ℤ) - (k : ℤ) - m)).continuous]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_fourier_haar]
    simp only [sub_eq_zero]
  rw [Finset.sum_congr rfl hinner]
  unfold fejerCoeff1
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

private lemma coeff_fejerKernel (j : ℕ) (n : Fin 3 → ℤ) :
    coeff (fun θ => (fejerKernel j θ : ℂ)) n = (fejerCoeff j n : ℂ) := by
  unfold coeff fejerKernel fejerCoeff μcell
  have hfun : (fun θ : Cell => UnitAddTorus.mFourier (-n) θ * ((∏ i : Fin 3, fejerKernel1 j (θ i) : ℝ) : ℂ)) =
      fun θ : Cell => ∏ i : Fin 3,
        (fourier (T := 1) (-n i) (θ i) * (fejerKernel1 j (θ i) : ℂ)) := by
    ext θ
    simp [UnitAddTorus.mFourier, Finset.prod_mul_distrib]
  rw [hfun]
  have hp := integral_fintype_prod_eq_prod
    (E := fun _ : Fin 3 => UnitAddCircle)
    (μ := fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun i x => fourier (T := 1) (-n i) x * (fejerKernel1 j x : ℂ))
  rw [hp]
  push_cast
  exact Finset.prod_congr rfl fun i _ => integral_fourier_mul_fejerKernel1 j (n i)

private lemma integral_fejerKernel (j : ℕ) :
    ∫ θ : Cell, fejerKernel j θ ∂μcell = 1 := by
  have hc := coeff_fejerKernel j 0
  have hc0 : coeff (fun θ => (fejerKernel j θ : ℂ)) 0 =
      ((∫ θ : Cell, fejerKernel j θ ∂μcell : ℝ) : ℂ) := by
    unfold coeff
    simp only [neg_zero, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one, Pi.one_apply, one_mul]
    exact integral_ofReal
  rw [hc0, fejerCoeff_zero] at hc
  exact Complex.ofReal_inj.mp (by simpa using hc)

/-- The cube of frequencies outside which the Fejér coefficients vanish. -/
private def fejerBox (j : ℕ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Ioo (-(j + 1 : ℤ)) (j + 1 : ℤ)

private lemma fejerCoeff_eq_zero_of_not_mem (j : ℕ) {n : Fin 3 → ℤ} (hn : n ∉ fejerBox j) :
    fejerCoeff j n = 0 := by
  simp only [fejerBox, Fintype.mem_piFinset, Finset.mem_Ioo, not_forall, not_and, not_lt] at hn
  rcases hn with ⟨i, hi⟩
  have hnat : j + 1 ≤ (n i).natAbs := by omega
  unfold fejerCoeff
  exact Finset.prod_eq_zero (Finset.mem_univ i) (fejerCoeff1_zero_of_le j hnat)

private lemma fejerKernel_eq_sum (j : ℕ) (θ : Cell) :
    (fejerKernel j θ : ℂ) =
      ∑ n ∈ fejerBox j, (fejerCoeff j n : ℂ) * UnitAddTorus.mFourier n θ := by
  let F : C(Cell, ℂ) := ⟨fun θ => (fejerKernel j θ : ℂ),
    Complex.continuous_ofReal.comp (continuous_fejerKernel j)⟩
  have hcoeff : ∀ n, UnitAddTorus.mFourierCoeff F n = (fejerCoeff j n : ℂ) := by
    intro n
    change coeff (fun θ => (fejerKernel j θ : ℂ)) n = (fejerCoeff j n : ℂ)
    exact coeff_fejerKernel j n
  have hsupp : Function.support (UnitAddTorus.mFourierCoeff F) ⊆ fejerBox j := by
    intro n hn
    by_contra hnot
    apply hn
    rw [hcoeff n, fejerCoeff_eq_zero_of_not_mem j hnot, Complex.ofReal_zero]
  have hs : Summable (UnitAddTorus.mFourierCoeff F) :=
    summable_of_ne_finset_zero fun n hn => by
      by_contra hne
      exact hn (hsupp hne)
  have hsum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs θ
  have hfin : ∑' n, UnitAddTorus.mFourierCoeff F n • UnitAddTorus.mFourier n θ =
      ∑ n ∈ fejerBox j, (fejerCoeff j n : ℂ) * UnitAddTorus.mFourier n θ := by
    rw [tsum_eq_sum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [hcoeff n, smul_eq_mul]
    · intro n hn
      have hz : fejerCoeff j n = 0 := fejerCoeff_eq_zero_of_not_mem j hn
      rw [hcoeff n, hz, Complex.ofReal_zero, zero_smul]
  rw [← hfin]
  exact hsum.tsum_eq.symm

end FejerKernel

/-! ## Part 2: 3D Fejér means, smoothness, Laplacian and `L^p` contraction -/

section FejerMean

/-- 3D Fejér mean of order `j + 1` on `Cell`: convolution against `fejerKernel j`. -/
def fejerMean (j : ℕ) (f : Cell → ℝ) (θ : Cell) : ℝ :=
  ∫ φ : Cell, fejerKernel j (θ - φ) * f φ ∂μcell

private lemma fourier_sub (k : ℤ) (x y : UnitAddCircle) :
    fourier (T := 1) k (x - y) = fourier (T := 1) k x * fourier (T := 1) (-k) y := by
  rw [sub_eq_add_neg, fourier_apply, smul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, ← fourier_apply, ← neg_smul, ← fourier_apply]

private lemma fejerMean_coe_eq_sum (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell) (θ : Cell) :
    (fejerMean j f θ : ℂ) =
      ∑ n ∈ fejerBox j, (fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n *
        UnitAddTorus.mFourier n θ := by
  have hker : ∀ φ : Cell, (fejerKernel j (θ - φ) : ℂ) * (f φ : ℂ) =
      ∑ n ∈ fejerBox j, ((fejerCoeff j n : ℂ) * UnitAddTorus.mFourier n θ) *
        (UnitAddTorus.mFourier (-n) φ * (f φ : ℂ)) := by
    intro φ
    rw [fejerKernel_eq_sum j (θ - φ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hm : UnitAddTorus.mFourier n (θ - φ) =
        UnitAddTorus.mFourier n θ * UnitAddTorus.mFourier (-n) φ := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.sub_apply, Pi.neg_apply,
        fourier_sub, Finset.prod_mul_distrib]
    rw [hm]
    ring
  have hint : ∀ n ∈ fejerBox j, Integrable (fun φ : Cell =>
      ((fejerCoeff j n : ℂ) * UnitAddTorus.mFourier n θ) *
        (UnitAddTorus.mFourier (-n) φ * (f φ : ℂ))) μcell := by
    intro n _
    refine Integrable.const_mul ?_ _
    have hfC : Integrable (fun φ : Cell => (f φ : ℂ)) μcell :=
      Complex.ofRealCLM.integrable_comp hf
    refine Integrable.mono hfC ?_ ?_
    · exact ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul
        hfC.aestronglyMeasurable)
    · filter_upwards with φ
      rw [norm_mul, norm_mFourier_apply, one_mul]
  calc (fejerMean j f θ : ℂ)
      = ∫ φ : Cell, (fejerKernel j (θ - φ) : ℂ) * (f φ : ℂ) ∂μcell := by
          unfold fejerMean
          simp_rw [← Complex.ofReal_mul]
          exact integral_ofReal.symm
    _ = ∫ φ : Cell, ∑ n ∈ fejerBox j, ((fejerCoeff j n : ℂ) * UnitAddTorus.mFourier n θ) *
          (UnitAddTorus.mFourier (-n) φ * (f φ : ℂ)) ∂μcell := by
          congr 1; ext φ; exact hker φ
    _ = ∑ n ∈ fejerBox j, ∫ φ : Cell, ((fejerCoeff j n : ℂ) * UnitAddTorus.mFourier n θ) *
          (UnitAddTorus.mFourier (-n) φ * (f φ : ℂ)) ∂μcell :=
          integral_finsetSum _ hint
    _ = ∑ n ∈ fejerBox j, (fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n *
          UnitAddTorus.mFourier n θ := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [integral_const_mul]
          unfold coeff
          ring

private lemma coeff_fejerMean (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell) (m : Fin 3 → ℤ) :
    coeff (fun θ => (fejerMean j f θ : ℂ)) m =
      (fejerCoeff j m : ℂ) * coeff (fun φ => (f φ : ℂ)) m := by
  have hfn : (fun θ => (fejerMean j f θ : ℂ)) = fun θ => ∑ n ∈ fejerBox j,
      ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) * UnitAddTorus.mFourier n θ := by
    ext θ
    rw [fejerMean_coe_eq_sum j hf θ]
  unfold coeff
  rw [hfn]
  have hmul : (fun θ : Cell => UnitAddTorus.mFourier (-m) θ * ∑ n ∈ fejerBox j,
      ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) * UnitAddTorus.mFourier n θ) =
      fun θ : Cell => ∑ n ∈ fejerBox j,
        ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) *
          (UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ) := by
    ext θ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hmul, integral_finsetSum (f := fun n θ =>
    ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) *
      (UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ)) _ fun n _ =>
    Integrable.const_mul (integrable_of_continuous_cell
      ((UnitAddTorus.mFourier (-m)).continuous.mul (UnitAddTorus.mFourier n).continuous)) _]
  have hterm : ∀ n ∈ fejerBox j,
      (∫ θ : Cell, ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) *
        (UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ) ∂μcell) =
      if m = n then (fejerCoeff j m : ℂ) * coeff (fun φ => (f φ : ℂ)) m else 0 := by
    intro n _
    rw [integral_const_mul]
    have hc : ∫ θ : Cell, UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ ∂μcell =
        if m = n then (1 : ℂ) else 0 := by
      simpa [coeff] using coeff_mFourier n m
    rw [hc]
    split_ifs with h
    · subst h; ring
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ fejerBox j
  · simp [hm, coeff]
  · simp [fejerCoeff_eq_zero_of_not_mem j hm]

end FejerMean

/-! ## Part 3: Absolute convergence of `ρ̂` for `ρ ∈ W^{2,2}` and convergence of Fejér means -/

section Convergence

/-- The summable weight `(1 + k²)^(-2/3)` on the integers. -/
private def invOneAddSqRpow (k : ℤ) : ℝ :=
  (1 + (k : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))

private lemma invOneAddSqRpow_nonneg (k : ℤ) : 0 ≤ invOneAddSqRpow k := by
  unfold invOneAddSqRpow; positivity

private lemma summable_invOneAddSqRpow : Summable invOneAddSqRpow := by
  unfold invOneAddSqRpow
  have hp : (1 : ℝ) < 4 / 3 := by norm_num
  have hnat : Summable (fun k : ℕ => (1 + (k : ℝ) ^ 2) ^ (-(2 / 3 : ℝ))) := by
    have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ (4 / 3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr hp
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (h0.add (hasSum_ite_eq 0 (1 : ℝ)).summable)
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have h1 : (k : ℝ) ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by linarith
      have hle : (1 + (k : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) ≤ ((k : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      have hexp : ((2 : ℕ) : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) := by norm_num
      have hrpow : ((k : ℝ) ^ 2) ^ (-(2 / 3 : ℝ)) = ((k : ℝ) ^ (4 / 3 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le, hexp, Real.rpow_neg hkpos.le]
      rw [hrpow] at hle
      exact le_add_of_le_of_nonneg hle (by split_ifs; simp)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa using hnat

private lemma inv_sum_sq_le_prod (n : Fin 3 → ℤ) :
    (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2)⁻¹ ^ 2 ≤
      invOneAddSqRpow (n 0) * (invOneAddSqRpow (n 1) * invOneAddSqRpow (n 2)) := by
  let S : ℝ := 1 + ∑ i : Fin 3, (n i : ℝ) ^ 2
  have hsum_pos : 0 < S := by positivity
  have hS : S = 1 + (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + (n 2 : ℝ) ^ 2 := by
    simp [S, Fin.sum_univ_three]; ring
  have h01 : 0 < 1 + (n 0 : ℝ) ^ 2 := by positivity
  have h11 : 0 < 1 + (n 1 : ℝ) ^ 2 := by positivity
  have h21 : 0 < 1 + (n 2 : ℝ) ^ 2 := by positivity
  have h0le : 1 + (n 0 : ℝ) ^ 2 ≤ S := by rw [hS]; linarith [sq_nonneg (n 1 : ℝ), sq_nonneg (n 2 : ℝ)]
  have h1le : 1 + (n 1 : ℝ) ^ 2 ≤ S := by rw [hS]; linarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 2 : ℝ)]
  have h2le : 1 + (n 2 : ℝ) ^ 2 ≤ S := by rw [hS]; linarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ)]
  have hc0 : S ^ (-(2 / 3 : ℝ)) ≤ invOneAddSqRpow (n 0) :=
    Real.rpow_le_rpow_of_nonpos h01 h0le (by norm_num)
  have hc1 : S ^ (-(2 / 3 : ℝ)) ≤ invOneAddSqRpow (n 1) :=
    Real.rpow_le_rpow_of_nonpos h11 h1le (by norm_num)
  have hc2 : S ^ (-(2 / 3 : ℝ)) ≤ invOneAddSqRpow (n 2) :=
    Real.rpow_le_rpow_of_nonpos h21 h2le (by norm_num)
  have hSrnn : 0 ≤ S ^ (-(2 / 3 : ℝ)) := Real.rpow_nonneg hsum_pos.le _
  have hmul : S ^ (-(2 / 3 : ℝ)) * (S ^ (-(2 / 3 : ℝ)) * S ^ (-(2 / 3 : ℝ))) ≤
      invOneAddSqRpow (n 0) * (invOneAddSqRpow (n 1) * invOneAddSqRpow (n 2)) :=
    mul_le_mul hc0 (mul_le_mul hc1 hc2 hSrnn (invOneAddSqRpow_nonneg _))
      (mul_nonneg hSrnn hSrnn) (invOneAddSqRpow_nonneg _)
  have hlhs : S ^ (-(2 / 3 : ℝ)) * (S ^ (-(2 / 3 : ℝ)) * S ^ (-(2 / 3 : ℝ))) = S⁻¹ ^ 2 := by
    rw [← Real.rpow_add hsum_pos, ← Real.rpow_add hsum_pos]
    have hexp : -(2 / 3 : ℝ) + (-(2 / 3 : ℝ) + -(2 / 3 : ℝ)) = (-2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg hsum_pos.le, Real.rpow_two, inv_pow]
  rw [← hlhs]
  exact hmul

lemma summable_inv_norm_sq_sq :
    Summable (fun n : Fin 3 → ℤ => (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2)⁻¹ ^ 2) := by
  have hf_sum := summable_invOneAddSqRpow
  have h23 : Summable (fun p : ℤ × ℤ => invOneAddSqRpow p.1 * invOneAddSqRpow p.2) :=
    hf_sum.mul_of_nonneg (f := invOneAddSqRpow) (g := invOneAddSqRpow)
      hf_sum invOneAddSqRpow_nonneg invOneAddSqRpow_nonneg
  have h123 : Summable (fun p : ℤ × (ℤ × ℤ) =>
      invOneAddSqRpow p.1 * (invOneAddSqRpow p.2.1 * invOneAddSqRpow p.2.2)) :=
    hf_sum.mul_of_nonneg (f := invOneAddSqRpow)
      (g := fun p : ℤ × ℤ => invOneAddSqRpow p.1 * invOneAddSqRpow p.2)
      h23 invOneAddSqRpow_nonneg
      (fun p => mul_nonneg (invOneAddSqRpow_nonneg p.1) (invOneAddSqRpow_nonneg p.2))
  have hprod : Summable (fun n : Fin 3 → ℤ =>
      invOneAddSqRpow (n 0) * (invOneAddSqRpow (n 1) * invOneAddSqRpow (n 2))) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      invOneAddSqRpow p.1 * (invOneAddSqRpow p.2.1 * invOneAddSqRpow p.2.2))).mpr h123
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _) inv_sum_sq_le_prod hprod

end Convergence

/-! ## The Fejér means on `Cell` -/

lemma fejerMean_continuous (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell) :
    Continuous (fejerMean j f) := by
  have heq : fejerMean j f = fun θ : Cell => (∑ n ∈ fejerBox j,
      ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) *
        UnitAddTorus.mFourier n θ).re := by
    ext θ
    have hsum := congrArg Complex.re (fejerMean_coe_eq_sum j hf θ)
    simpa [mul_assoc] using hsum
  rw [heq]
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun n _ =>
    continuous_const.mul (UnitAddTorus.mFourier n).continuous)

lemma fejerMean_order_bounds (j : ℕ) {ρ : Cell → ℝ} (hρ_int : Integrable ρ μcell)
    {m M : ℝ} (hm : ∀ᵐ φ ∂μcell, m ≤ ρ φ) (hM : ∀ᵐ φ ∂μcell, ρ φ ≤ M) (θ : Cell) :
    m ≤ fejerMean j ρ θ ∧ fejerMean j ρ θ ≤ M := by
  have hint_ker : Integrable (fun φ : Cell => fejerKernel j (θ - φ)) μcell :=
    integrable_of_continuous_cell ((continuous_fejerKernel j).comp (continuous_const.sub continuous_id))
  have hint_prod : Integrable (fun φ : Cell => fejerKernel j (θ - φ) * ρ φ) μcell := by
    refine Integrable.mono (hρ_int.const_mul ‖ContinuousMap.mk (fejerKernel j) (continuous_fejerKernel j)‖) ?_ ?_
    · exact ((continuous_fejerKernel j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hρ_int.aestronglyMeasurable
    · filter_upwards with φ
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (fejerKernel_nonneg j _),
        Real.norm_of_nonneg (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.norm_of_nonneg (fejerKernel_nonneg j (θ - φ))]
      exact (ContinuousMap.mk (fejerKernel j) (continuous_fejerKernel j)).norm_coe_le_norm (θ - φ)
  have hmass : ∫ φ : Cell, fejerKernel j (θ - φ) ∂μcell = 1 := by
    rw [(measurePreserving_sub_left_cell θ).integral_comp (subLeftEquiv θ).measurableEmbedding (fejerKernel j)]
    exact integral_fejerKernel j
  have hlower : m ≤ fejerMean j ρ θ := by
    calc m = ∫ φ : Cell, fejerKernel j (θ - φ) * m ∂μcell := by
            rw [integral_mul_const, hmass, one_mul]
      _ ≤ fejerMean j ρ θ := by
            refine integral_mono_ae (hint_ker.mul_const m) hint_prod ?_
            filter_upwards [hm] with φ hφ
            exact mul_le_mul_of_nonneg_left hφ (fejerKernel_nonneg j _)
  have hupper : fejerMean j ρ θ ≤ M := by
    calc fejerMean j ρ θ
        ≤ ∫ φ : Cell, fejerKernel j (θ - φ) * M ∂μcell := by
            refine integral_mono_ae hint_prod (hint_ker.mul_const M) ?_
            filter_upwards [hM] with φ hφ
            exact mul_le_mul_of_nonneg_left hφ (fejerKernel_nonneg j _)
      _ = M := by
            rw [integral_mul_const, hmass, one_mul]
  exact ⟨hlower, hupper⟩

/-- The Fejér means are Fourier multipliers with finitely supported weights in `[0, 1]` that tend
to one at every frequency. -/
theorem fejer_spectral_weights : ∃ w : ℕ → (Fin 3 → ℤ) → ℝ,
    (∀ j n, 0 ≤ w j n ∧ w j n ≤ 1) ∧
    (∀ n, Tendsto (fun j => w j n) atTop (𝓝 1)) ∧
    (∀ j, (Function.support (w j)).Finite) ∧
    (∀ j (f : Cell → ℝ), Integrable f μcell → ∀ θ,
      (fejerMean j f θ : ℂ) = ∑' n : Fin 3 → ℤ,
        ((w j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) * UnitAddTorus.mFourier n θ) := by
  refine ⟨fejerCoeff, fun j n => ⟨fejerCoeff_nonneg j n, fejerCoeff_le_one j n⟩,
    tendsto_fejerCoeff, ?_, ?_⟩
  · intro j
    apply (fejerBox j).finite_toSet.subset
    intro n hn
    by_contra hnot
    exact hn (fejerCoeff_eq_zero_of_not_mem j hnot)
  · intro j f hf θ
    rw [fejerMean_coe_eq_sum j hf θ]
    symm
    apply tsum_eq_sum
    intro n hn
    rw [fejerCoeff_eq_zero_of_not_mem j hn]
    simp

end ThermalCrystals
