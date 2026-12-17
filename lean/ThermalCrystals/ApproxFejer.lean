import ThermalCrystals.R1
import ThermalCrystals.ProbeFree

/-!
# Node R1.1 for `p ≥ 2`: smooth approximation by 3D Fejér means

For a Bravais lattice `L` and exponent `p ≥ 2`, every `R1Target L p ρ` admits a `SmoothApprox L p ρ`
(`nodeApprox_of_two_le`):

* Coercivity of `-L.lapSymbol n` together with `g ∈ L²` and `ρ ∈ L²` yields `∑ |ρ̂(n)| < ∞`, so
  `ρ` agrees a.e. with the continuous sum of its Fourier series.
* The 3D Fejér means `fejerMean j ρ` (`j : ℕ`, order `N = j + 1`) are finite real trigonometric
  polynomials, hence `IsSmoothCell`, with Laplacians `fejerMean j g`.
* Nonnegativity and unit mass of the Fejér kernel give the uniform `m ≤ fejerMean j ρ θ ≤ M` bounds
  and the `L^p` contraction `‖fejerMean j g‖_p ≤ ‖g‖_p` (via Hölder + Tonelli).
* Dominated convergence on Fourier series gives uniform convergence `fejerMean j ρ → ρ` in `L^∞`
  and `L²` convergence `fejerMean j g → g` (`p₀(p) = 2`).
-/

open MeasureTheory Set Filter Topology Real Complex
open scoped ContDiff ENNReal ComplexConjugate

noncomputable section

namespace ThermalCrystals

/-! ## Part 1: Measure invariance on `Cell` and 1D / 3D Fejér kernels -/

section FejerKernel

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_of_continuous_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cell → E} (hf : Continuous f) : Integrable f μcell :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mp_sub_left_circle (x : UnitAddCircle) :
    MeasurePreserving (fun y : UnitAddCircle => x - y)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  have h1 : MeasurePreserving (fun y : UnitAddCircle => -y)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    Measure.measurePreserving_neg AddCircle.haarAddCircle
  have h2 : MeasurePreserving (fun z : UnitAddCircle => x + z)
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    measurePreserving_add_left AddCircle.haarAddCircle x
  have hfn : (fun y : UnitAddCircle => x - y) = (fun z => x + z) ∘ (fun y => -y) := by
    ext y; simp [sub_eq_add_neg]
  rw [hfn]
  exact h2.comp h1

private lemma mp_sub_right_circle (y : UnitAddCircle) :
    MeasurePreserving (fun x : UnitAddCircle => x - y)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  have h : (fun x : UnitAddCircle => x - y) = fun x => -y + x := by
    ext x; rw [sub_eq_add_neg, add_comm]
  rw [h]
  exact measurePreserving_add_left AddCircle.haarAddCircle (-y)

private lemma mp_sub_left_cell (θ : Cell) :
    MeasurePreserving (fun φ : Cell => θ - φ) μcell μcell := by
  unfold μcell
  exact MeasureTheory.measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ : Fin 3 => AddCircle.haarAddCircle) (fun i => mp_sub_left_circle (θ i))

private lemma mp_sub_right_cell (φ : Cell) :
    MeasurePreserving (fun θ : Cell => θ - φ) μcell μcell := by
  unfold μcell
  exact MeasureTheory.measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ : Fin 3 => AddCircle.haarAddCircle) (fun i => mp_sub_right_circle (φ i))

private def subLeftEquiv (θ : Cell) : Cell ≃ᵐ Cell where
  toFun φ := θ - φ
  invFun φ := θ - φ
  left_inv φ := sub_sub_cancel θ φ
  right_inv φ := sub_sub_cancel θ φ
  measurable_toFun := (continuous_const.sub continuous_id).measurable
  measurable_invFun := (continuous_const.sub continuous_id).measurable

private def subRightEquiv (φ : Cell) : Cell ≃ᵐ Cell where
  toFun θ := θ - φ
  invFun θ := θ + φ
  left_inv θ := sub_add_cancel θ φ
  right_inv θ := add_sub_cancel_right θ φ
  measurable_toFun := (continuous_id.sub continuous_const).measurable
  measurable_invFun := (continuous_id.add continuous_const).measurable

/-- 1D Fejér kernel of order `j + 1` on the unit circle. -/
def fejerKernel1 (j : ℕ) (x : UnitAddCircle) : ℝ :=
  ((j + 1 : ℝ)⁻¹) * ‖∑ k ∈ Finset.range (j + 1), fourier (T := 1) (k : ℤ) x‖ ^ 2

/-- 3D Fejér kernel of order `j + 1` on `Cell`. -/
def fejerKernel (j : ℕ) (θ : Cell) : ℝ :=
  ∏ i : Fin 3, fejerKernel1 j (θ i)

private def fejerCoeff1 (j : ℕ) (m : ℤ) : ℝ :=
  ((j + 1 : ℝ)⁻¹) *
    ∑ k ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1),
      if (l : ℤ) - (k : ℤ) = m then (1 : ℝ) else 0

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

private lemma isSmoothCell_mFourier (n : Fin 3 → ℤ) :
    IsSmoothCell (fun θ : Cell => (UnitAddTorus.mFourier n θ : ℂ)) := by
  unfold IsSmoothCell
  have hfn : (fun y : Fin 3 → ℝ =>
      UnitAddTorus.mFourier n (fun i => ((y i : ℝ) : UnitAddCircle))) =
      fun y : Fin 3 → ℝ => ∏ i : Fin 3,
        Complex.exp (2 * Real.pi * Complex.I * (n i : ℂ) * (y i : ℂ)) := by
    ext y
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [fourier_coe_apply]
    push_cast
    simp [div_one]
  rw [hfn]
  have h3 : (fun y : Fin 3 → ℝ => ∏ i : Fin 3,
      Complex.exp (2 * Real.pi * Complex.I * (n i : ℂ) * (y i : ℂ))) =
      fun y : Fin 3 → ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * (n 0 : ℂ) * (y 0 : ℂ)) *
        (Complex.exp (2 * Real.pi * Complex.I * (n 1 : ℂ) * (y 1 : ℂ)) *
         Complex.exp (2 * Real.pi * Complex.I * (n 2 : ℂ) * (y 2 : ℂ))) := by
    ext y
    simp [Fin.prod_univ_three, mul_assoc]
  rw [h3]
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y : Fin 3 → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (n i : ℂ) * (y i : ℂ))) := fun i =>
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) i))).cexp
  exact (hcoord 0).mul ((hcoord 1).mul (hcoord 2))

private lemma isSmoothCell_fejerMean (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell) :
    IsSmoothCell (fejerMean j f) := by
  unfold IsSmoothCell
  have hfn : (fun y : Fin 3 → ℝ => fejerMean j f (fun i => ((y i : ℝ) : UnitAddCircle))) =
      fun y : Fin 3 → ℝ => (∑ n ∈ fejerBox j,
        ((fejerCoeff j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) *
          UnitAddTorus.mFourier n (fun i => ((y i : ℝ) : UnitAddCircle))).re := by
    ext y
    have h := fejerMean_coe_eq_sum j hf (fun i => ((y i : ℝ) : UnitAddCircle))
    have hre := congrArg Complex.re h
    simpa [mul_assoc] using hre
  rw [hfn]
  refine Complex.reCLM.contDiff.comp (ContDiff.sum fun n _ => ?_)
  exact contDiff_const.mul (isSmoothCell_mFourier n)

private lemma continuous_fejerMean (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell) :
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

private lemma isLaplacian_fejerMean (L : Lattice) (j : ℕ) {ρ g : Cell → ℝ}
    (hlap : IsLaplacian L ρ g) :
    IsLaplacian L (fejerMean j ρ) (fejerMean j g) := by
  rcases hlap with ⟨hρ_int, hg_int, hcoeff⟩
  refine ⟨integrable_of_continuous_cell (continuous_fejerMean j hρ_int),
    integrable_of_continuous_cell (continuous_fejerMean j hg_int), fun n => ?_⟩
  rw [coeff_fejerMean j hg_int n, coeff_fejerMean j hρ_int n, hcoeff n]
  ring

private lemma fejerMean_bounds (j : ℕ) {ρ : Cell → ℝ} (hρ_int : Integrable ρ μcell)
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
    rw [(mp_sub_left_cell θ).integral_comp (subLeftEquiv θ).measurableEmbedding (fejerKernel j)]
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

private lemma eLpNorm_fejerMean_le (j : ℕ) {p : ℝ} (hp : 1 < p) {g : Cell → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μcell) :
    eLpNorm (fejerMean j g) (ENNReal.ofReal p) μcell ≤ eLpNorm g (ENNReal.ofReal p) μcell := by
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hg_int : Integrable g μcell := (hg.mono_exponent hp1).integrable le_rfl
  have hmeas_lhs : AEStronglyMeasurable (fejerMean j g) μcell :=
    (continuous_fejerMean j hg_int).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hmeas_lhs,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    have hp1' : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    dsimp [q]; field_simp; ring
  have hq0 : 0 < q := hpq.symm.pos
  have hpoint : ∀ θ : Cell, ‖fejerMean j g θ‖ₑ ^ p ≤
      ∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ^ p ∂μcell := by
    intro θ
    have hnorm : ‖fejerMean j g θ‖ₑ ≤
        ∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ∂μcell := by
      calc ‖∫ φ : Cell, fejerKernel j (θ - φ) * g φ ∂μcell‖ₑ
          ≤ ∫⁻ φ : Cell, ‖fejerKernel j (θ - φ) * g φ‖ₑ ∂μcell :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ∂μcell := by
            refine lintegral_congr fun φ => ?_
            rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (fejerKernel_nonneg j _)]
    have hsplit : (fun φ : Cell => ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ) =
        fun φ : Cell => (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / q)) *
          (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / p) * ‖g φ‖ₑ) := by
      ext φ
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have hqp : 1 / q + 1 / p = 1 := by
        simpa [add_comm] using hpq.inv_add_inv_eq_one
      rw [hqp, ENNReal.rpow_one]
    have hae1 : AEMeasurable (fun φ : Cell => ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / q)) μcell :=
      ((((continuous_fejerKernel j).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).pow_const _).aemeasurable
    have hae2 : AEMeasurable (fun φ : Cell =>
        ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / p) * ‖g φ‖ₑ) μcell :=
      (((((continuous_fejerKernel j).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).pow_const _).aemeasurable).mul
        hg.aestronglyMeasurable.eNorm
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μcell hpq.symm hae1 hae2
    have hhold' : ∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ∂μcell ≤
        (∫⁻ φ : Cell, (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / q)) ^ q ∂μcell) ^ (1 / q) *
        (∫⁻ φ : Cell, (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / p) * ‖g φ‖ₑ) ^ p ∂μcell) ^ (1 / p) := by
      simpa only [Pi.mul_apply, ← congrFun hsplit] using hhold
    have hmass1 : (∫⁻ φ : Cell, (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / q)) ^ q ∂μcell) = 1 := by
      have hpow : (fun φ : Cell => (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / q)) ^ q) =
          fun φ => ENNReal.ofReal (fejerKernel j (θ - φ)) := by
        ext φ
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      rw [hpow]
      have hlin : ∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) ∂μcell =
          ENNReal.ofReal (∫ φ : Cell, fejerKernel j (θ - φ) ∂μcell) := by
        have hint_ker : Integrable (fun φ : Cell => fejerKernel j (θ - φ)) μcell :=
          integrable_of_continuous_cell ((continuous_fejerKernel j).comp (continuous_const.sub continuous_id))
        exact (ofReal_integral_eq_lintegral_ofReal hint_ker
          (Eventually.of_forall fun φ => fejerKernel_nonneg j _)).symm
      rw [hlin, (mp_sub_left_cell θ).integral_comp (subLeftEquiv θ).measurableEmbedding (fejerKernel j),
        integral_fejerKernel j, ENNReal.ofReal_one]
    rw [hmass1, ENNReal.one_rpow, one_mul] at hhold'
    have hpow2 : (fun φ : Cell => (ENNReal.ofReal (fejerKernel j (θ - φ)) ^ (1 / p) * ‖g φ‖ₑ) ^ p) =
        fun φ => ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ^ p := by
      ext φ
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    rw [hpow2] at hhold'
    calc ‖fejerMean j g θ‖ₑ ^ p
        ≤ (∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ∂μcell) ^ p :=
          ENNReal.rpow_le_rpow hnorm hp0.le
      _ ≤ ((∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ^ p ∂μcell) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hhold' hp0.le
      _ = ∫⁻ φ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ^ p ∂μcell := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hae_prod : AEMeasurable (fun x : Cell × Cell =>
      ENNReal.ofReal (fejerKernel j (x.1 - x.2)) * ‖g x.2‖ₑ ^ p) (μcell.prod μcell) := by
    have h1 : Measurable (fun x : Cell × Cell => ENNReal.ofReal (fejerKernel j (x.1 - x.2))) :=
      ((continuous_fejerKernel j).comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
    have h2 : AEMeasurable (fun x : Cell × Cell => ‖g x.2‖ₑ ^ p) (μcell.prod μcell) :=
      (hg.aestronglyMeasurable.eNorm.pow_const p).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    exact h1.aemeasurable.mul h2
  calc ∫⁻ θ : Cell, ‖fejerMean j g θ‖ₑ ^ p ∂μcell
      ≤ ∫⁻ θ : Cell, ∫⁻ φ : Cell,
          ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ^ p ∂μcell ∂μcell :=
        lintegral_mono hpoint
    _ = ∫⁻ φ : Cell, ∫⁻ θ : Cell,
          ENNReal.ofReal (fejerKernel j (θ - φ)) * ‖g φ‖ₑ ^ p ∂μcell ∂μcell :=
        lintegral_lintegral_swap hae_prod
    _ = ∫⁻ φ : Cell, (∫⁻ θ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) ∂μcell) *
          ‖g φ‖ₑ ^ p ∂μcell := by
        refine lintegral_congr fun φ => lintegral_mul_const _
          (((continuous_fejerKernel j).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal)
    _ = ∫⁻ φ : Cell, ‖g φ‖ₑ ^ p ∂μcell := by
        refine lintegral_congr fun φ => ?_
        have hmass2 : ∫⁻ θ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) ∂μcell = 1 := by
          have hint_ker : Integrable (fun θ : Cell => fejerKernel j (θ - φ)) μcell :=
            integrable_of_continuous_cell ((continuous_fejerKernel j).comp (continuous_id.sub continuous_const))
          have hlin : ∫⁻ θ : Cell, ENNReal.ofReal (fejerKernel j (θ - φ)) ∂μcell =
              ENNReal.ofReal (∫ θ : Cell, fejerKernel j (θ - φ) ∂μcell) :=
            (ofReal_integral_eq_lintegral_ofReal hint_ker
              (Eventually.of_forall fun θ => fejerKernel_nonneg j _)).symm
          rw [hlin, (mp_sub_right_cell φ).integral_comp (subRightEquiv φ).measurableEmbedding (fejerKernel j),
            integral_fejerKernel j, ENNReal.ofReal_one]
        rw [hmass2, one_mul]

end FejerMean

/-! ## Part 3: Absolute convergence of `ρ̂` for `ρ ∈ W^{2,2}` and convergence of Fejér means -/

section Convergence

private lemma normSq_le_neg_lapSymbol (L : Lattice) (n : Fin 3 → ℤ) :
    (∑ i : Fin 3, (n i : ℝ) ^ 2) ≤ (frobSq L / (4 * Real.pi ^ 2)) * (-L.lapSymbol n) := by
  set u : Fin 3 → ℝ := fun i => (n i : ℝ)
  set w : Fin 3 → ℝ := (Matrix.transpose L.A⁻¹).mulVec u
  have hu : u = (Matrix.transpose L.A).mulVec w := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit, Matrix.transpose_one, Matrix.one_mulVec]
  have hcs : ∀ i : Fin 3, (u i) ^ 2 ≤ (∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 := by
    intro i
    have hi : u i = ∑ j : Fin 3, L.A j i * w j := by
      conv_lhs => rw [hu]
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hi]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => L.A j i) w
  have hsum_u : ∑ i : Fin 3, (u i) ^ 2 ≤ frobSq L * ∑ j : Fin 3, (w j) ^ 2 := by
    calc ∑ i : Fin 3, (u i) ^ 2
        ≤ ∑ i : Fin 3, (∑ j : Fin 3, (L.A j i) ^ 2) * ∑ j : Fin 3, (w j) ^ 2 :=
          Finset.sum_le_sum fun i _ => hcs i
      _ = frobSq L * ∑ j : Fin 3, (w j) ^ 2 := (Finset.sum_mul _ _ _).symm
  have hlap : -L.lapSymbol n = 4 * Real.pi ^ 2 * ∑ j : Fin 3, (w j) ^ 2 := by
    unfold Lattice.lapSymbol Lattice.kin Lattice.momentum
    have hu0 : (fun i : Fin 3 => (n i : ℝ) + (0 : Fin 3 → ℝ) i) = u := by
      ext i; simp [u]
    have hmul : ∀ j : Fin 3,
        (((2 * Real.pi) • (Matrix.transpose L.A⁻¹).mulVec (fun i => (n i : ℝ) + (0 : Fin 3 → ℝ) i)) j) ^ 2 =
          4 * Real.pi ^ 2 * (w j) ^ 2 := by
      intro j
      rw [hu0]
      simp only [Pi.smul_apply, smul_eq_mul, w]
      ring
    simp_rw [hmul, ← Finset.mul_sum]
    ring
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [hlap]
  calc ∑ i : Fin 3, (n i : ℝ) ^ 2
      ≤ frobSq L * ∑ j : Fin 3, (w j) ^ 2 := hsum_u
    _ = (frobSq L / (4 * Real.pi ^ 2)) * (4 * Real.pi ^ 2 * ∑ j : Fin 3, (w j) ^ 2) := by
        field_simp [hpi.ne']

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

private lemma summable_inv_norm_sq_sq :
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

private lemma summable_sq_coeff_of_memLp2 {f : Cell → ℝ} (hf : MemLp f 2 μcell) :
    Summable (fun n : Fin 3 → ℤ => ‖coeff (fun θ => (f θ : ℂ)) n‖ ^ 2) := by
  let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ => AddCircle.haarAddCircle
  have hfC : MemLp (fun θ => (f θ : ℂ)) 2 μT := Complex.ofRealCLM.comp_memLp' hf
  set F : Lp ℂ 2 μT := hfC.toLp (fun θ => (f θ : ℂ))
  have hFae : (F : Cell → ℂ) =ᵐ[μT] fun θ => (f θ : ℂ) := hfC.coeFn_toLp
  have hs := (UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin 3) F).summable
  refine hs.congr fun n => ?_
  have hco : UnitAddTorus.mFourierCoeff (F : Cell → ℂ) n = coeff (fun θ => (f θ : ℂ)) n := by
    unfold UnitAddTorus.mFourierCoeff coeff μcell
    refine integral_congr_ae ?_
    filter_upwards [hFae] with θ hθ
    rw [hθ, smul_eq_mul]
  rw [hco]

private lemma summable_coeff_of_isLaplacian_memLp2 (L : Lattice) {ρ g : Cell → ℝ}
    (hρ : MemLp ρ 2 μcell) (hg : MemLp g 2 μcell) (hlap : IsLaplacian L ρ g) :
    Summable (fun n : Fin 3 → ℤ => ‖coeff (fun θ => (ρ θ : ℂ)) n‖) := by
  have hρ_sq : Summable (fun n : Fin 3 → ℤ => ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) :=
    summable_sq_coeff_of_memLp2 hρ
  have hg_sq : Summable (fun n : Fin 3 → ℤ => ‖coeff (fun θ => (g θ : ℂ)) n‖ ^ 2) :=
    summable_sq_coeff_of_memLp2 hg
  let C : ℝ := frobSq L / (4 * Real.pi ^ 2)
  have hbound : Summable (fun n : Fin 3 → ℤ =>
      (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2) := by
    have hdom : Summable (fun n : Fin 3 → ℤ =>
        2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 + 2 * C ^ 2 * ‖coeff (fun θ => (g θ : ℂ)) n‖ ^ 2) :=
      (hρ_sq.mul_left 2).add (hg_sq.mul_left (2 * C ^ 2))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hdom
    have hns : (∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 ≤ C ^ 2 * (L.lapSymbol n) ^ 2 := by
      have h1 := normSq_le_neg_lapSymbol L n
      have hnn : 0 ≤ ∑ i : Fin 3, (n i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 := mul_self_le_mul_self hnn h1
      calc (∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2
          = (∑ i : Fin 3, (n i : ℝ) ^ 2) * (∑ i : Fin 3, (n i : ℝ) ^ 2) := sq _
        _ ≤ (C * -L.lapSymbol n) * (C * -L.lapSymbol n) := h2
        _ = C ^ 2 * (L.lapSymbol n) ^ 2 := by ring
    have hcs : (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 ≤
        2 + 2 * (∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (1 - ∑ i : Fin 3, (n i : ℝ) ^ 2)]
    have hgc : ‖coeff (fun θ => (g θ : ℂ)) n‖ ^ 2 =
        (L.lapSymbol n) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 := by
      rw [hlap.2.2 n, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    calc (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2
        ≤ (2 + 2 * C ^ 2 * (L.lapSymbol n) ^ 2) * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 := by
          gcongr; linarith
      _ = 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 +
            2 * C ^ 2 * ‖coeff (fun θ => (g θ : ℂ)) n‖ ^ 2 := by
          rw [hgc]; ring
  have hsum : Summable (fun n : Fin 3 → ℤ =>
      ((1 + ∑ i : Fin 3, (n i : ℝ) ^ 2) ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 +
        (1 + ∑ i : Fin 3, (n i : ℝ) ^ 2)⁻¹ ^ 2) / 2) :=
    ((hbound.add summable_inv_norm_sq_sq).mul_left (1 / 2)).congr fun n => by ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum
  set w : ℝ := 1 + ∑ i : Fin 3, (n i : ℝ) ^ 2
  have hw : w ≠ 0 := by positivity
  have ham : (w * ‖coeff (fun θ => (ρ θ : ℂ)) n‖) * w⁻¹ ≤
      ((w * ‖coeff (fun θ => (ρ θ : ℂ)) n‖) ^ 2 + (w⁻¹) ^ 2) / 2 := by
    nlinarith [sq_nonneg (w * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ - w⁻¹)]
  calc ‖coeff (fun θ => (ρ θ : ℂ)) n‖
      = (w * ‖coeff (fun θ => (ρ θ : ℂ)) n‖) * w⁻¹ := by field_simp [hw]
    _ ≤ ((w * ‖coeff (fun θ => (ρ θ : ℂ)) n‖) ^ 2 + (w⁻¹) ^ 2) / 2 := ham
    _ = (w ^ 2 * ‖coeff (fun θ => (ρ θ : ℂ)) n‖ ^ 2 + w⁻¹ ^ 2) / 2 := by ring

private lemma ae_eq_tsum_of_summable_coeff {ρ : Cell → ℝ} (hρ2 : MemLp ρ 2 μcell)
    (hs : Summable (fun n : Fin 3 → ℤ => ‖coeff (fun θ => (ρ θ : ℂ)) n‖)) :
    (fun θ : Cell => (ρ θ : ℂ)) =ᵐ[μcell]
      fun θ => ∑' n : Fin 3 → ℤ, coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ := by
  let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ => AddCircle.haarAddCircle
  let f : Cell → ℂ := fun θ => ∑' n : Fin 3 → ℤ,
    coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ
  have hf_cont : Continuous f := by
    refine continuous_tsum (fun n => continuous_const.mul (UnitAddTorus.mFourier n).continuous)
      hs fun n θ => ?_
    rw [norm_mul, norm_mFourier_apply, mul_one]
  have hf_le : ∀ θ : Cell, ‖f θ‖ ≤ ∑' n : Fin 3 → ℤ, ‖coeff (fun φ => (ρ φ : ℂ)) n‖ := by
    intro θ
    have hs_term : Summable (fun n : Fin 3 → ℤ => ‖coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ‖) :=
      hs.congr fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]
    calc ‖f θ‖
        ≤ ∑' n : Fin 3 → ℤ, ‖coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ‖ :=
          norm_tsum_le_tsum_norm hs_term
      _ = ∑' n : Fin 3 → ℤ, ‖coeff (fun φ => (ρ φ : ℂ)) n‖ :=
          tsum_congr fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]
  have hf2 : MemLp f 2 μT :=
    MemLp.of_bound hf_cont.aestronglyMeasurable
      (∑' n : Fin 3 → ℤ, ‖coeff (fun φ => (ρ φ : ℂ)) n‖) (Eventually.of_forall hf_le)
  have hρC : MemLp (fun θ => (ρ θ : ℂ)) 2 μT := Complex.ofRealCLM.comp_memLp' hρ2
  set F : Lp ℂ 2 μT := hf2.toLp f
  set R : Lp ℂ 2 μT := hρC.toLp (fun θ => (ρ θ : ℂ))
  have hFae : (F : Cell → ℂ) =ᵐ[μT] f := hf2.coeFn_toLp
  have hRae : (R : Cell → ℂ) =ᵐ[μT] fun θ => (ρ θ : ℂ) := hρC.coeFn_toLp
  have hrepr : (UnitAddTorus.mFourierBasis (d := Fin 3)).repr F =
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr R := by
    ext m
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
    have hFcoeff : UnitAddTorus.mFourierCoeff (F : Cell → ℂ) m = coeff f m := by
      unfold UnitAddTorus.mFourierCoeff coeff μcell
      refine integral_congr_ae ?_
      filter_upwards [hFae] with θ hθ
      rw [hθ, smul_eq_mul]
    have hRcoeff : UnitAddTorus.mFourierCoeff (R : Cell → ℂ) m =
        coeff (fun θ => (ρ θ : ℂ)) m := by
      unfold UnitAddTorus.mFourierCoeff coeff μcell
      refine integral_congr_ae ?_
      filter_upwards [hRae] with θ hθ
      rw [hθ, smul_eq_mul]
    rw [hFcoeff, hRcoeff]
    unfold coeff
    have hmul : (fun θ : Cell => UnitAddTorus.mFourier (-m) θ * f θ) =
        fun θ => ∑' n : Fin 3 → ℤ,
          UnitAddTorus.mFourier (-m) θ * (coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ) := by
      ext θ
      have hterm : Summable (fun n : Fin 3 → ℤ =>
          coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ) :=
        Summable.of_norm_bounded hs fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]
      exact (hterm.tsum_mul_left _).symm
    rw [hmul, integral_tsum]
    · have hterm : ∀ n : Fin 3 → ℤ,
          (∫ θ : Cell, UnitAddTorus.mFourier (-m) θ *
            (coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ) ∂μcell) =
          if n = m then coeff (fun φ => (ρ φ : ℂ)) m else 0 := by
        intro n
        have hre : (fun θ : Cell => UnitAddTorus.mFourier (-m) θ *
            (coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ)) =
            fun θ : Cell => coeff (fun φ => (ρ φ : ℂ)) n *
              (UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ) := by
          ext θ; ring
        rw [hre, integral_const_mul]
        have hc : ∫ θ : Cell, UnitAddTorus.mFourier (-m) θ * UnitAddTorus.mFourier n θ ∂μcell =
            if n = m then (1 : ℂ) else 0 := by
          simpa [coeff] using coeff_mFourier n m |>.trans (by simp [eq_comm])
        rw [hc]
        split_ifs with h
        · subst h; ring
        · simp
      simp_rw [hterm, tsum_ite_eq]
      rfl
    · intro n
      exact (integrable_of_continuous_cell ((UnitAddTorus.mFourier (-m)).continuous.mul
        (continuous_const.mul (UnitAddTorus.mFourier n).continuous))).aestronglyMeasurable
    · have hle : ∀ n : Fin 3 → ℤ,
          (∫⁻ θ : Cell, ‖UnitAddTorus.mFourier (-m) θ *
            (coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ)‖ₑ ∂μcell) =
          ENNReal.ofReal ‖coeff (fun φ => (ρ φ : ℂ)) n‖ := by
        intro n
        have hconst : (fun θ : Cell => ‖UnitAddTorus.mFourier (-m) θ *
            (coeff (fun φ => (ρ φ : ℂ)) n * UnitAddTorus.mFourier n θ)‖ₑ) =
            fun _ => ENNReal.ofReal ‖coeff (fun φ => (ρ φ : ℂ)) n‖ := by
          ext θ
          rw [← ofReal_norm, norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply,
            one_mul, mul_one]
        rw [hconst, lintegral_const, measure_univ, mul_one]
      simp_rw [hle]
      exact hs.tsum_ofReal_lt_top.ne
  have hFR : F = R := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective hrepr
  have hFR_ae : (F : Cell → ℂ) =ᵐ[μT] (R : Cell → ℂ) := by rw [hFR]
  exact hRae.symm.trans (hFR_ae.symm.trans hFae)

private lemma tendsto_fejerMean_unif (L : Lattice) {ρ g : Cell → ℝ}
    (hρ : MemLp ρ 2 μcell) (hg : MemLp g 2 μcell) (hlap : IsLaplacian L ρ g) :
    Tendsto (fun j => eLpNorm (fun θ => fejerMean j ρ θ - ρ θ) (⊤ : ℝ≥0∞) μcell) atTop (𝓝 0) := by
  let c : (Fin 3 → ℤ) → ℂ := fun n => coeff (fun φ => (ρ φ : ℂ)) n
  have hs : Summable (fun n : Fin 3 → ℤ => ‖c n‖) :=
    summable_coeff_of_isLaplacian_memLp2 L hρ hg hlap
  have hae : (fun θ : Cell => (ρ θ : ℂ)) =ᵐ[μcell]
      fun θ => ∑' n : Fin 3 → ℤ, c n * UnitAddTorus.mFourier n θ :=
    ae_eq_tsum_of_summable_coeff hρ hs
  let B : ℕ → ℝ := fun j => ∑' n : Fin 3 → ℤ, |fejerCoeff j n - 1| * ‖c n‖
  have hB_le : ∀ j n, ‖|fejerCoeff j n - 1| * ‖c n‖‖ ≤ ‖c n‖ := by
    intro j n
    have h0 := fejerCoeff_nonneg j n
    have h1 := fejerCoeff_le_one j n
    have habs : |fejerCoeff j n - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  have hbound_le : ∀ j, eLpNorm (fun θ => fejerMean j ρ θ - ρ θ) (⊤ : ℝ≥0∞) μcell ≤ ENNReal.ofReal (B j) := by
    intro j
    have hae_diff : ∀ᵐ θ ∂μcell, ‖fejerMean j ρ θ - ρ θ‖ ≤ B j := by
      filter_upwards [hae] with θ hθ
      have hfejer : (fejerMean j ρ θ : ℂ) =
          ∑' n : Fin 3 → ℤ, (fejerCoeff j n : ℂ) * c n * UnitAddTorus.mFourier n θ := by
        rw [fejerMean_coe_eq_sum j hlap.1 θ, tsum_eq_sum]
        intro n hn
        rw [fejerCoeff_eq_zero_of_not_mem j hn, Complex.ofReal_zero, zero_mul, zero_mul]
      have hsum1 : Summable (fun n : Fin 3 → ℤ =>
          (fejerCoeff j n : ℂ) * c n * UnitAddTorus.mFourier n θ) := by
        refine summable_of_ne_finset_zero (s := fejerBox j) fun n hn => ?_
        rw [fejerCoeff_eq_zero_of_not_mem j hn, Complex.ofReal_zero, zero_mul, zero_mul]
      have hsum2 : Summable (fun n : Fin 3 → ℤ => c n * UnitAddTorus.mFourier n θ) :=
        Summable.of_norm_bounded hs fun n => by rw [norm_mul, norm_mFourier_apply, mul_one]
      have hdiff : ((fejerMean j ρ θ - ρ θ : ℝ) : ℂ) =
          ∑' n : Fin 3 → ℤ, ((fejerCoeff j n : ℂ) - 1) * c n * UnitAddTorus.mFourier n θ := by
        push_cast
        rw [hfejer, hθ, ← Summable.tsum_sub hsum1 hsum2]
        refine tsum_congr fun n => by ring
      have hsum3 : Summable (fun n : Fin 3 → ℤ => ‖((fejerCoeff j n : ℂ) - 1) * c n *
          UnitAddTorus.mFourier n θ‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
        rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one]
        have hre : ‖(fejerCoeff j n : ℂ) - 1‖ = |fejerCoeff j n - 1| := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hre]
        have h0 := fejerCoeff_nonneg j n
        have h1 := fejerCoeff_le_one j n
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
      calc ‖fejerMean j ρ θ - ρ θ‖
          = ‖((fejerMean j ρ θ - ρ θ : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖∑' n : Fin 3 → ℤ, ((fejerCoeff j n : ℂ) - 1) * c n * UnitAddTorus.mFourier n θ‖ := by
            rw [hdiff]
        _ ≤ ∑' n : Fin 3 → ℤ, ‖((fejerCoeff j n : ℂ) - 1) * c n * UnitAddTorus.mFourier n θ‖ :=
            norm_tsum_le_tsum_norm hsum3
        _ = B j := by
            refine tsum_congr fun n => ?_
            rw [norm_mul, norm_mul, norm_mFourier_apply, mul_one, ← Complex.ofReal_one,
              ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hmeas : AEStronglyMeasurable (fun θ => fejerMean j ρ θ - ρ θ) μcell :=
      (continuous_fejerMean j hlap.1).aestronglyMeasurable.sub hρ.aestronglyMeasurable
    simpa [eLpNorm, hmeas] using eLpNormEssSup_le_of_ae_bound hae_diff
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' _n : Fin 3 → ℤ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_)
      (Eventually.of_forall fun j n => hB_le j n)
    have hlim1 : Tendsto (fun j => |fejerCoeff j n - 1|) atTop (𝓝 |1 - 1|) :=
      ((tendsto_fejerCoeff n).sub tendsto_const_nhds).abs
    simpa using hlim1.mul tendsto_const_nhds
  have hB_enn : Tendsto (fun j => ENNReal.ofReal (B j)) atTop (𝓝 0) := by
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_lim
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_enn
    (fun _ => bot_le) hbound_le

private lemma tendsto_fejerMean_L2 {g : Cell → ℝ} (hg : MemLp g 2 μcell) :
    Tendsto (fun j => eLpNorm (fun θ => fejerMean j g θ - g θ) 2 μcell) atTop (𝓝 0) := by
  have hg_int : Integrable g μcell := hg.integrable one_le_two
  let c : (Fin 3 → ℤ) → ℂ := fun n => coeff (fun φ => (g φ : ℂ)) n
  have hs_sq : Summable (fun n : Fin 3 → ℤ => ‖c n‖ ^ 2) := summable_sq_coeff_of_memLp2 hg
  let B : ℕ → ℝ := fun j => ∑' n : Fin 3 → ℤ, (fejerCoeff j n - 1) ^ 2 * ‖c n‖ ^ 2
  have hB_le : ∀ j n, ‖(fejerCoeff j n - 1) ^ 2 * ‖c n‖ ^ 2‖ ≤ ‖c n‖ ^ 2 := by
    intro j n
    have h0 := fejerCoeff_nonneg j n
    have h1 := fejerCoeff_le_one j n
    have hsq : (fejerCoeff j n - 1) ^ 2 ≤ 1 := by nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (sq_nonneg _) hsq
  have hparseval : ∀ j,
      ∫ θ : Cell, ‖fejerMean j g θ - g θ‖ ^ 2 ∂μcell = B j := by
    intro j
    let μT : Measure (UnitAddTorus (Fin 3)) := Measure.pi fun _ => AddCircle.haarAddCircle
    have h1 : MemLp (fejerMean j g) 2 μcell :=
      MemLp.of_bound (continuous_fejerMean j hg_int).aestronglyMeasurable
        ‖ContinuousMap.mk (fejerMean j g) (continuous_fejerMean j hg_int)‖
        (Eventually.of_forall fun θ =>
          (ContinuousMap.mk _ (continuous_fejerMean j hg_int)).norm_coe_le_norm θ)
    have hdiff_Lp : MemLp (fun θ : Cell => ((fejerMean j g θ - g θ : ℝ) : ℂ)) 2 μT :=
      Complex.ofRealCLM.comp_memLp' (h1.sub hg)
    set H : Lp ℂ 2 μT := hdiff_Lp.toLp _
    have hHae : (H : Cell → ℂ) =ᵐ[μT] fun θ => ((fejerMean j g θ - g θ : ℝ) : ℂ) :=
      hdiff_Lp.coeFn_toLp
    have hsq_eq : ∫ θ : Cell, ‖fejerMean j g θ - g θ‖ ^ 2 ∂μcell =
        ∫ θ : Cell, ‖(H : Cell → ℂ) θ‖ ^ 2 ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [hHae] with θ hθ
      rw [hθ, Complex.norm_real]
    have hcoeff_H : ∀ n : Fin 3 → ℤ,
        UnitAddTorus.mFourierCoeff (H : Cell → ℂ) n = ((fejerCoeff j n : ℂ) - 1) * c n := by
      intro n
      have hco : UnitAddTorus.mFourierCoeff (H : Cell → ℂ) n =
          coeff (fun θ => ((fejerMean j g θ - g θ : ℝ) : ℂ)) n := by
        unfold UnitAddTorus.mFourierCoeff coeff μcell
        refine integral_congr_ae ?_
        filter_upwards [hHae] with θ hθ
        rw [hθ, smul_eq_mul]
      rw [hco]
      have hsub : (fun θ : Cell => ((fejerMean j g θ - g θ : ℝ) : ℂ)) =
          fun θ => (fejerMean j g θ : ℂ) - (g θ : ℂ) := by
        ext θ; push_cast; rfl
      have hfejerC : Integrable (fun θ : Cell => (fejerMean j g θ : ℂ)) μcell :=
        integrable_of_continuous_cell (Complex.continuous_ofReal.comp (continuous_fejerMean j hg_int))
      have hgC : Integrable (fun θ : Cell => (g θ : ℂ)) μcell :=
        Complex.ofRealCLM.integrable_comp hg_int
      have hm1 : Integrable (fun θ : Cell => UnitAddTorus.mFourier (-n) θ * (fejerMean j g θ : ℂ)) μcell := by
        refine Integrable.mono hfejerC
          ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul hfejerC.aestronglyMeasurable) ?_
        filter_upwards with θ; rw [norm_mul, norm_mFourier_apply, one_mul]
      have hm2 : Integrable (fun θ : Cell => UnitAddTorus.mFourier (-n) θ * (g θ : ℂ)) μcell := by
        refine Integrable.mono hgC
          ((UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul hgC.aestronglyMeasurable) ?_
        filter_upwards with θ; rw [norm_mul, norm_mFourier_apply, one_mul]
      have hlin : coeff (fun θ => (fejerMean j g θ : ℂ) - (g θ : ℂ)) n =
          coeff (fun θ => (fejerMean j g θ : ℂ)) n - coeff (fun θ => (g θ : ℂ)) n := by
        unfold coeff
        simp_rw [mul_sub]
        exact integral_sub hm1 hm2
      rw [hsub, hlin, coeff_fejerMean j hg_int n]
      dsimp [c]
      ring
    have hvol : ∫ θ : Cell, ‖(H : Cell → ℂ) θ‖ ^ 2 ∂μT =
        ∑' n : Fin 3 → ℤ, ‖UnitAddTorus.mFourierCoeff (H : Cell → ℂ) n‖ ^ 2 := by
      exact (UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin 3) H).tsum_eq.symm
    rw [hsq_eq, hvol]
    refine tsum_congr fun n => ?_
    rw [hcoeff_H n, norm_mul, mul_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have heLp : ∀ j, eLpNorm (fun θ => fejerMean j g θ - g θ) 2 μcell = ENNReal.ofReal (Real.sqrt (B j)) := by
    intro j
    have hmeas : AEStronglyMeasurable (fun θ => fejerMean j g θ - g θ) μcell :=
      (continuous_fejerMean j hg_int).aestronglyMeasurable.sub hg.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat]
    have hmem2 : MemLp (fun θ => fejerMean j g θ - g θ) 2 μcell :=
      (MemLp.of_bound (continuous_fejerMean j hg_int).aestronglyMeasurable
        ‖ContinuousMap.mk (fejerMean j g) (continuous_fejerMean j hg_int)‖
        (Eventually.of_forall fun θ =>
          (ContinuousMap.mk _ (continuous_fejerMean j hg_int)).norm_coe_le_norm θ)).sub hg
    have hint2 : Integrable (fun θ => ‖fejerMean j g θ - g θ‖ ^ (2 : ℝ)) μcell :=
      hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hlin : ∫⁻ θ : Cell, ‖fejerMean j g θ - g θ‖ₑ ^ (2 : ℝ) ∂μcell =
        ENNReal.ofReal (B j) := by
      have hcast : (fun θ : Cell => ‖fejerMean j g θ - g θ‖ₑ ^ (2 : ℝ)) =
          fun θ => ENNReal.ofReal (‖fejerMean j g θ - g θ‖ ^ 2) := by
        ext θ
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hcast, ← ofReal_integral_eq_lintegral_ofReal (by simpa [Real.rpow_two] using hint2)
        (Eventually.of_forall fun _ => sq_nonneg _), hparseval j]
    have hB0 : 0 ≤ B j := tsum_nonneg fun _ => by positivity
    rw [hlin, ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow]
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑' _n : Fin 3 → ℤ, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_tsum_of_dominated_convergence hs_sq (fun n => ?_)
      (Eventually.of_forall fun j n => hB_le j n)
    have hlim1 : Tendsto (fun j => (fejerCoeff j n - 1) ^ 2) atTop (𝓝 ((1 - 1) ^ 2)) :=
      ((tendsto_fejerCoeff n).sub tendsto_const_nhds).pow 2
    simpa using hlim1.mul tendsto_const_nhds
  have hsqrt : Tendsto (fun j => ENNReal.ofReal (Real.sqrt (B j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => Real.sqrt (B j)) atTop (𝓝 0) := by
      have hc := Real.continuous_sqrt.continuousAt.tendsto.comp hB_lim
      simpa [Function.comp_def, Real.sqrt_zero] using hc
    have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    simpa [Function.comp_def, ENNReal.ofReal_zero] using h2
  simpa [heLp] using hsqrt

end Convergence

/-! ## Part 4: Main theorem `nodeApprox_of_two_le` -/

/-- **Node R1.1 for `p ≥ 2`:** every `R1Target L p ρ` has a smooth approximation via 3D Fejér means. -/
theorem nodeApprox_of_two_le (L : Lattice) {p : ℝ} (hp : 2 ≤ p) : NodeApprox L p := by
  intro ρ hρ
  rcases hρ.floor with ⟨m, hm_pos, hm_ae⟩
  rcases hρ.w2p with ⟨hρ_Lp, g, hlap, hg_Lp⟩
  have hp1 : 1 < p := by linarith
  have hp2 : ENNReal.ofReal 2 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp
  have hp2' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using hp2
  have hρ2 : MemLp ρ 2 μcell := hρ_Lp.mono_exponent hp2'
  have hg2 : MemLp g 2 μcell := hg_Lp.mono_exponent hp2'
  have hM_lt : eLpNorm ρ (⊤ : ℝ≥0∞) μcell < ⊤ := hρ.bounded.eLpNorm_lt_top
  set M₀ : ℝ := (eLpNorm ρ (⊤ : ℝ≥0∞) μcell).toReal
  set M : ℝ := max M₀ m
  set K : ℝ := (eLpNorm g (ENNReal.ofReal p) μcell).toReal
  have hM_ae : ∀ᵐ θ ∂μcell, ρ θ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := ρ) (μ := μcell)] with θ hθ
    have heq : eLpNormEssSup ρ μcell = eLpNorm ρ (⊤ : ℝ≥0∞) μcell := by
      simp [eLpNorm, hρ.bounded.aestronglyMeasurable]
    rw [heq] at hθ
    have hle_enn : ENNReal.ofReal ‖ρ θ‖ ≤ ENNReal.ofReal M₀ := by
      rw [ofReal_norm, ENNReal.ofReal_toReal hM_lt.ne]
      exact hθ
    have hnorm : ‖ρ θ‖ ≤ M₀ :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn
    exact le_trans (le_abs_self _) (le_trans hnorm (le_max_left M₀ m))
  have hp0 : p0 p = 2 := min_eq_right hp
  refine ⟨⟨m, M, K, hm_pos, fun j => fejerMean j ρ, fun j => fejerMean j g, g, hlap,
    fun j => isSmoothCell_fejerMean j hlap.1,
    fun j => isLaplacian_fejerMean L j hlap,
    fun j θ => fejerMean_bounds j hlap.1 hm_ae hM_ae θ,
    fun j => ?_,
    tendsto_fejerMean_unif L hρ2 hg2 hlap,
    ?_⟩⟩
  · have hK : eLpNorm g (ENNReal.ofReal p) μcell = ENNReal.ofReal K :=
      (ENNReal.ofReal_toReal hg_Lp.eLpNorm_lt_top.ne).symm
    rw [← hK]
    exact eLpNorm_fejerMean_le j hp1 hg_Lp
  · rw [hp0]
    simpa using tendsto_fejerMean_L2 hg2

/-! ## Public Fejér estimates for grid Sobolev approximations -/

theorem fejerMean_continuous (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell) :
    Continuous (fejerMean j f) := continuous_fejerMean j hf

theorem fejerMean_order_bounds (j : ℕ) {f : Cell → ℝ} (hf : Integrable f μcell)
    {m M : ℝ} (hm : ∀ᵐ θ ∂μcell, m ≤ f θ) (hM : ∀ᵐ θ ∂μcell, f θ ≤ M) (θ : Cell) :
    m ≤ fejerMean j f θ ∧ fejerMean j f θ ≤ M := fejerMean_bounds j hf hm hM θ

theorem fejer_spectral_weights : ∃ w : ℕ → (Fin 3 → ℤ) → ℝ,
    (∀ j n, 0 ≤ w j n ∧ w j n ≤ 1) ∧
    (∀ n, Tendsto (fun j => w j n) atTop (𝓝 1)) ∧
    (∀ j, (Function.support (w j)).Finite) ∧
    (∀ j (f : Cell → ℝ), Integrable f μcell → ∀ θ,
      (fejerMean j f θ : ℂ) = ∑' n : Fin 3 → ℤ,
        ((w j n : ℂ) * coeff (fun φ => (f φ : ℂ)) n) * UnitAddTorus.mFourier n θ) ∧
    (∀ j (f : Cell → ℝ), Integrable f μcell → ∀ n,
      coeff (fun θ => (fejerMean j f θ : ℂ)) n =
        (w j n : ℂ) * coeff (fun θ => (f θ : ℂ)) n) := by
  refine ⟨fejerCoeff, fun j n => ⟨fejerCoeff_nonneg j n, fejerCoeff_le_one j n⟩,
    tendsto_fejerCoeff, ?_, ?_, fun j f hf n => coeff_fejerMean j hf n⟩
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
