module

public import ThermalCrystals.Ground.FourierMatrix
public import ThermalCrystals.SpectralLimitResolvent

/-!
# Measurable selection of a complete eigenbasis

A weakly measurable field of bounded operators which on almost every fibre is diagonal in some
complete orthonormal basis, with nonzero real eigenvalues that accumulate only at zero, has a
complete orthonormal eigenbasis whose vectors are strongly measurable functions of the fibre.

The basis is built from countably many measurable vectors: the spectral projections onto rational
windows, as strong limits of polynomials of the operators; the projections of the Fourier modes
that are eigenvectors, by the equality case of the Cauchy–Schwarz inequality; and the Gram–Schmidt
process in a fixed order, which keeps every vector inside one eigenspace, followed by the removal
of the zero vectors and normalization.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

local instance selectOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance selectOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "H" => Lp ℂ 2 μcell
local notation "Op" => H →L[ℂ] H
local notation "Z" => Fin 3 → ℤ

open SpectralLimit

section Fields

variable {K : Type*} [MeasurableSpace K] {ν : Measure K}

/-- The Fourier series of a function on the cell converges to it in `L²`. -/
theorem fourier_hasSum (z : H) :
    HasSum (fun a => inner ℂ (fourierVector a) z • fourierVector a) z := by
  have h := fourierBasis.hasSum_repr z
  simp only [HilbertBasis.repr_apply_apply] at h
  exact h

/-- A vector field is a.e. strongly measurable when all its Fourier coefficients are. -/
theorem aestronglyMeasurable_of_fourier {z : K → H}
    (h : ∀ a, AEStronglyMeasurable (fun κ => inner ℂ (fourierVector a) (z κ)) ν) :
    AEStronglyMeasurable z ν := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Z))
    (f := fun s κ => ∑ a ∈ s, inner ℂ (fourierVector a) (z κ) • fourierVector a)
    (fun s => ?_) (Eventually.of_forall fun κ => fourier_hasSum (z κ))
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (h a).smul_const _

/-- A weakly measurable bounded operator field applied to a measurable vector field. -/
theorem aestronglyMeasurable_apply {T : K → Op}
    (hT : ∀ x, AEStronglyMeasurable (fun κ => T κ x) ν) {z : K → H}
    (hz : AEStronglyMeasurable z ν) : AEStronglyMeasurable (fun κ => T κ (z κ)) ν := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Z))
    (f := fun s κ => ∑ a ∈ s, inner ℂ (fourierVector a) (z κ) • T κ (fourierVector a))
    (fun s => ?_) (Eventually.of_forall fun κ => ?_)
  · exact Finset.aestronglyMeasurable_fun_sum _ fun a _ =>
      (aestronglyMeasurable_const.inner hz).fun_smul (hT _)
  · have h : HasSum (fun a => inner ℂ (fourierVector a) (z κ) • T κ (fourierVector a))
        (T κ (z κ)) := by
      simpa only [map_smul] using (fourier_hasSum (z κ)).mapL (T κ)
    exact h

/-- A real polynomial of a bounded operator. -/
def polyOp (p : Polynomial ℝ) (T : Op) : Op :=
  ∑ n ∈ p.support, ((p.coeff n : ℝ) : ℂ) • T ^ n

/-- A polynomial of an operator acts on an eigenvector by the value of the polynomial at the
eigenvalue. -/
theorem polyOp_eigen {T : Op} {x : H} {e : ℝ} (h : T x = (e : ℂ) • x) (p : Polynomial ℝ) :
    polyOp p T x = ((p.eval e : ℝ) : ℂ) • x := by
  have hpow : ∀ n : ℕ, (T ^ n) x = ((e ^ n : ℝ) : ℂ) • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change T ((T ^ n) x) = _
      rw [ih, map_smul, h, smul_smul]
      push_cast
      ring_nf
  simp only [polyOp, _root_.sum_apply, _root_.smul_apply, hpow,
    smul_smul]
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum, Polynomial.sum_def]
  push_cast
  rfl

/-- A polynomial of a weakly measurable field of operators is weakly measurable. -/
theorem polyOp_aestronglyMeasurable {T : K → Op}
    (hT : ∀ x, AEStronglyMeasurable (fun κ => T κ x) ν) (p : Polynomial ℝ) (x : H) :
    AEStronglyMeasurable (fun κ => polyOp p (T κ) x) ν := by
  have hpow : ∀ n : ℕ, AEStronglyMeasurable (fun κ => (T κ ^ n) x) ν := by
    intro n
    induction n with
    | zero => simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : K => x) ν)
    | succ n ih =>
      simp only [pow_succ']
      exact aestronglyMeasurable_apply hT ih
  simp only [polyOp, _root_.sum_apply, _root_.smul_apply]
  exact Finset.aestronglyMeasurable_fun_sum _ fun n _ => (hpow n).fun_const_smul _

end Fields

/-! ## Diagonal operators -/

/-- Parseval in an arbitrary Hilbert basis. -/
theorem hilbertBasis_hasSum_norm_sq (b : HilbertBasis ℕ ℂ H) (z : H) :
    HasSum (fun i => ‖inner ℂ (b i) z‖ ^ 2) (‖z‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner z z
  have h' := Complex.reCLM.hasSum h
  simp only [Complex.reCLM_apply] at h'
  convert h' using 1
  · funext a
    change ‖inner ℂ (b a) z‖ ^ 2 = (inner ℂ z (b a) * inner ℂ (b a) z).re
    rw [← inner_conj_symm z (b a), Complex.conj_mul']
    norm_cast
  · rw [inner_self_eq_norm_sq_to_K]
    norm_cast

/-- The coefficients of a multiplier in its own basis. -/
theorem basisMultiplier_inner (b : HilbertBasis ℕ ℂ H) (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) (x : H) (i : ℕ) :
    inner ℂ (b i) (basisMultiplier b m hC hm x) = (m i : ℂ) * inner ℂ (b i) x := by
  rw [← b.repr_apply_apply, basisMultiplier_coeff, b.repr_apply_apply]

/-- Pointwise bounded convergence of multipliers gives strong convergence. -/
theorem basisMultiplier_tendsto (b : HilbertBasis ℕ ℂ H) {m : ℕ → ℕ → ℝ} {m₀ : ℕ → ℝ}
    {C C₀ : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hm : ∀ k i, |m k i| ≤ C) (hm₀ : ∀ i, |m₀ i| ≤ C₀)
    (hlim : ∀ i, Tendsto (fun k => m k i) atTop (𝓝 (m₀ i))) (x : H) :
    Tendsto (fun k => basisMultiplier b (m k) hC (hm k) x) atTop
      (𝓝 (basisMultiplier b m₀ hC₀ hm₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set y : ℕ → H := fun k => basisMultiplier b (m k) hC (hm k) x - basisMultiplier b m₀ hC₀ hm₀ x
  have hcoef (k i : ℕ) : ‖inner ℂ (b i) (y k)‖ ^ 2 =
      (m k i - m₀ i) ^ 2 * ‖inner ℂ (b i) x‖ ^ 2 := by
    simp only [y, inner_sub_right, basisMultiplier_inner, ← sub_mul, norm_mul, mul_pow]
    congr 1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : Tendsto (fun k => ‖y k‖ ^ 2) atTop (𝓝 0) := by
    have he (k : ℕ) : ‖y k‖ ^ 2 = ∑' i, (m k i - m₀ i) ^ 2 * ‖inner ℂ (b i) x‖ ^ 2 := by
      rw [← (hilbertBasis_hasSum_norm_sq b (y k)).tsum_eq]
      exact tsum_congr (hcoef k)
    simp only [he]
    have h0 : (0 : ℝ) = ∑' i : ℕ, (0 : ℝ) := by simp
    rw [h0]
    apply tendsto_tsum_of_dominated_convergence
      (bound := fun i => (C + C₀) ^ 2 * ‖inner ℂ (b i) x‖ ^ 2)
    · exact (hilbertBasis_hasSum_norm_sq b x).summable.mul_left _
    · intro i
      have h := ((hlim i).sub_const (m₀ i)).pow 2
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
      simpa using h.mul_const (‖inner ℂ (b i) x‖ ^ 2)
    · refine Eventually.of_forall fun k i => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      calc |m k i - m₀ i| ≤ |m k i| + |m₀ i| := abs_sub _ _
        _ ≤ C + C₀ := by linarith [hm k i, hm₀ i]
  have h := hsq.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- A complete orthonormal eigenbasis of a bounded operator, with real eigenvalues in
`[-M, M]`. -/
structure DiagData (T : Op) (M : ℝ) where
  b : HilbertBasis ℕ ℂ H
  ev : ℕ → ℝ
  eigen : ∀ i, T (b i) = (ev i : ℂ) • b i
  bound : ∀ i, |ev i| ≤ M
  ev_ne : ∀ i, ev i ≠ 0
  discrete : ∀ δ > 0, {i | δ ≤ |ev i|}.Finite

/-- A polynomial of a diagonal operator is the corresponding multiplier. -/
theorem polyOp_eq_multiplier {T : Op} {M : ℝ} (d : DiagData T M) (p : Polynomial ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hp : ∀ i, |p.eval (d.ev i)| ≤ C) :
    polyOp p T = basisMultiplier d.b (fun i => p.eval (d.ev i)) hC hp := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr d.b.dense_span)
  rintro _ ⟨i, rfl⟩
  rw [polyOp_eigen (d.eigen i), basisMultiplier_basis]

/-- Continuous approximations of the indicator of an open window. -/
private def windowRamp (p q : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  min 1 ((k + 1) * max 0 (min (t - p) (q - t)))

private theorem windowRamp_continuous (p q : ℝ) (k : ℕ) : Continuous (windowRamp p q k) := by
  unfold windowRamp
  fun_prop

private theorem windowRamp_bounds (p q : ℝ) (k : ℕ) (t : ℝ) :
    0 ≤ windowRamp p q k t ∧ windowRamp p q k t ≤ 1 := by
  unfold windowRamp
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

private theorem windowRamp_tendsto (p q t : ℝ) :
    Tendsto (fun k => windowRamp p q k t) atTop
      (𝓝 ((Set.Ioo p q).indicator (fun _ => (1 : ℝ)) t)) := by
  by_cases ht : t ∈ Set.Ioo p q
  · rw [Set.indicator_of_mem ht]
    have hpos : 0 < min (t - p) (q - t) := lt_min (by linarith [ht.1]) (by linarith [ht.2])
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (t - p) (q - t))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with k hk
    unfold windowRamp
    rw [max_eq_right hpos.le]
    symm
    apply min_eq_left
    have : (1 / min (t - p) (q - t)) < k + 1 := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    rw [div_lt_iff₀ hpos] at this
    linarith
  · rw [Set.indicator_of_notMem ht]
    have hle : min (t - p) (q - t) ≤ 0 := by
      by_contra h
      push Not at h
      exact ht ⟨by linarith [min_le_left (t - p) (q - t)], by linarith [min_le_right (t - p) (q - t)]⟩
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun k => ?_
    unfold windowRamp
    rw [max_eq_left hle]
    simp

/-- Polynomials converging boundedly to the indicator of an open window on `[-M, M]`. -/
theorem exists_window_polynomials (p q M : ℝ) :
    ∃ Q : ℕ → Polynomial ℝ, (∀ k, ∀ t ∈ Set.Icc (-M) M, |(Q k).eval t| ≤ 2) ∧
      ∀ t ∈ Set.Icc (-M) M, Tendsto (fun k => (Q k).eval t) atTop
        (𝓝 ((Set.Ioo p q).indicator (fun _ => (1 : ℝ)) t)) := by
  have h (k : ℕ) := exists_polynomial_near_of_continuousOn (-M) M (windowRamp p q k)
    (windowRamp_continuous p q k).continuousOn (1 / (k + 1)) (by positivity)
  choose Q hQ using h
  refine ⟨Q, fun k t ht => ?_, fun t ht => ?_⟩
  · have h1 := hQ k t ht
    have h2 := windowRamp_bounds p q k t
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [abs_lt] at h1
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · have herr : Tendsto (fun k => (Q k).eval t - windowRamp p q k t) atTop (𝓝 0) := by
      have hb : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hb
      rw [Real.norm_eq_abs]
      exact (hQ k t ht).le
    have h := herr.add (windowRamp_tendsto p q t)
    simpa using h

/-- The spectral projection of a diagonal operator onto an open window. -/
def DiagData.window {T : Op} {M : ℝ} (d : DiagData T M) (p q : ℝ) : Op :=
  basisMultiplier d.b (fun i => (Set.Ioo p q).indicator (fun _ => (1 : ℝ)) (d.ev i)) zero_le_one
    (fun i => by
      by_cases h : d.ev i ∈ Set.Ioo p q
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h])

/-- A spectral projection acts on the eigenbasis by the indicator of the window. -/
theorem DiagData.window_basis {T : Op} {M : ℝ} (d : DiagData T M) (p q : ℝ) (i : ℕ) :
    d.window p q (d.b i) =
      (((Set.Ioo p q).indicator (fun _ => (1 : ℝ)) (d.ev i) : ℝ) : ℂ) • d.b i :=
  basisMultiplier_basis _ _ _ _ _

open scoped Classical in
/-- The window projection of a field of operators, using an eigenbasis chosen on each fibre. -/
def windowField {K : Type*} (T : K → Op) (M p q : ℝ) (κ : K) : Op :=
  if h : Nonempty (DiagData (T κ) M) then h.some.window p q else 0

theorem windowField_eq {K : Type*} (T : K → Op) (M p q : ℝ) (κ : K)
    (h : Nonempty (DiagData (T κ) M)) : windowField T M p q κ = h.some.window p q := by
  rw [windowField, dite_eq_left h]

/-- Window projections of a weakly measurable field are weakly measurable. -/
theorem windowField_aestronglyMeasurable {K : Type*} [MeasurableSpace K] {ν : Measure K}
    {T : K → Op} (hT : ∀ x, AEStronglyMeasurable (fun κ => T κ x) ν) {M : ℝ}
    (hd : ∀ᵐ κ ∂ν, Nonempty (DiagData (T κ) M)) (p q : ℝ) (x : H) :
    AEStronglyMeasurable (fun κ => windowField T M p q κ x) ν := by
  obtain ⟨Q, hQb, hQl⟩ := exists_window_polynomials p q M
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun k κ => polyOp (Q k) (T κ) x) (fun k => polyOp_aestronglyMeasurable hT _ x) ?_
  filter_upwards [hd] with κ h
  set d := h.some
  have hmem (i : ℕ) : d.ev i ∈ Set.Icc (-M) M := abs_le.mp (d.bound i)
  have heq (k : ℕ) : polyOp (Q k) (T κ) x = basisMultiplier d.b (fun i => (Q k).eval (d.ev i))
      zero_le_two (fun i => hQb k _ (hmem i)) x := by
    rw [polyOp_eq_multiplier d (Q k) zero_le_two]
  simp only [heq, windowField_eq T M p q κ h]
  exact basisMultiplier_tendsto d.b zero_le_two zero_le_one _ _ (fun i => hQl _ (hmem i)) x

/-! ## One fibre: eigenvector candidates and Gram–Schmidt -/

/-- A real multiplier in a Hilbert basis is symmetric. -/
theorem basisMultiplier_isSymmetric (b : HilbertBasis ℕ ℂ H) (m : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ i, |m i| ≤ C) : (basisMultiplier b m hC hm).IsSymmetric := by
  intro x y
  change inner ℂ (basisMultiplier b m hC hm x) y = inner ℂ x (basisMultiplier b m hC hm y)
  rw [← b.tsum_inner_mul_inner, ← b.tsum_inner_mul_inner]
  refine tsum_congr fun i => ?_
  rw [← inner_conj_symm, basisMultiplier_inner, basisMultiplier_inner, map_mul,
    Complex.conj_ofReal, inner_conj_symm]
  ring

/-- A diagonal operator is the multiplier by its eigenvalues. -/
theorem DiagData.eq_multiplier {T : Op} {M : ℝ} (d : DiagData T M) :
    T = basisMultiplier d.b d.ev (le_trans (abs_nonneg _) (d.bound 0)) d.bound := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr d.b.dense_span)
  rintro _ ⟨i, rfl⟩
  rw [d.eigen, basisMultiplier_basis]

theorem DiagData.isSymmetric {T : Op} {M : ℝ} (d : DiagData T M) : T.IsSymmetric := by
  rw [d.eq_multiplier]
  exact basisMultiplier_isSymmetric _ _ _ _

/-- The spectral projections are symmetric. -/
theorem DiagData.window_isSymmetric {T : Op} {M : ℝ} (d : DiagData T M) (p q : ℝ) :
    (d.window p q).IsSymmetric :=
  basisMultiplier_isSymmetric _ _ _ _

/-- A vector orthogonal to every vector of a Hilbert basis is zero. -/
theorem eq_zero_of_inner_basis {ι : Type*} (b : HilbertBasis ι ℂ H) {z : H}
    (h : ∀ i, inner ℂ (b i) z = 0) : z = 0 := by
  have hs := b.hasSum_repr z
  simp only [HilbertBasis.repr_apply_apply, h, zero_smul] at hs
  exact hs.unique hasSum_zero

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_le_of_finite {s : Set ℕ} (hs : s.Finite) (f : ℕ → ℝ)
    (hf : ∀ j ∈ s, 0 < f j) : ∃ ρ > 0, ∀ j ∈ s, ρ ≤ f j := by
  rcases hs.toFinset.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun j hj => ?_⟩
    have : j ∈ hs.toFinset := hs.mem_toFinset.mpr hj
    rw [he] at this
    exact absurd this (Finset.notMem_empty j)
  · obtain ⟨j₀, hj₀, hmin⟩ := hs.toFinset.exists_min_image f hne
    exact ⟨f j₀, hf j₀ (hs.mem_toFinset.mp hj₀),
      fun j hj => hmin j (hs.mem_toFinset.mpr hj)⟩

/-- A window around one nonzero eigenvalue meeting no other eigenvalue. -/
theorem DiagData.exists_isolating_window {T : Op} {M : ℝ} (d : DiagData T M) (i : ℕ) :
    ∃ p q : ℚ, (p : ℝ) < d.ev i ∧ d.ev i < q ∧
      ∀ j, d.ev j ∈ Set.Ioo (p : ℝ) q → d.ev j = d.ev i := by
  set l := d.ev i
  have hl : 0 < |l| := abs_pos.mpr (d.ev_ne i)
  have hF : {j | |l| / 2 ≤ |d.ev j| ∧ d.ev j ≠ l}.Finite :=
    (d.discrete (|l| / 2) (by positivity)).subset fun j hj => hj.1
  obtain ⟨ρ₀, hρ₀, hle⟩ := exists_pos_le_of_finite hF (fun j => |d.ev j - l|)
    (fun j hj => abs_pos.mpr (sub_ne_zero.mpr hj.2))
  set ρ := min ρ₀ (|l| / 2)
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show l - ρ < l by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < l + ρ by linarith)
  refine ⟨p, q, hp2, hq1, fun j hj => ?_⟩
  have hclose : |d.ev j - l| < ρ := by
    rw [abs_lt]; constructor <;> linarith [hj.1, hj.2]
  by_contra hne
  have hbig : |l| / 2 ≤ |d.ev j| := by
    have h1 : ρ ≤ |l| / 2 := min_le_right _ _
    have h2 := abs_sub_abs_le_abs_sub l (d.ev j)
    rw [abs_sub_comm] at h2
    linarith
  have := hle j ⟨hbig, hne⟩
  have : ρ ≤ ρ₀ := min_le_left _ _
  linarith

/-- An isolating window projection maps everything into one eigenspace. -/
theorem DiagData.window_eigen {T : Op} {M : ℝ} (d : DiagData T M) {p q : ℝ} {l : ℝ}
    (hiso : ∀ j, d.ev j ∈ Set.Ioo p q → d.ev j = l) (x : H) :
    T (d.window p q x) = (l : ℂ) • d.window p q x := by
  have h : T ∘L d.window p q = (l : ℂ) • d.window p q := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr d.b.dense_span)
    rintro _ ⟨j, rfl⟩
    simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, d.window_basis,
      map_smul, d.eigen, smul_smul]
    by_cases hj : d.ev j ∈ Set.Ioo p q
    · rw [hiso j hj]; ring_nf
    · simp [Set.indicator_of_notMem hj]
  exact congrArg (fun A : Op => A x) h

/-- The Cauchy–Schwarz equality test detects eigenvectors of a symmetric operator. -/
theorem eigen_of_inner_eq {T : Op} (hT : T.IsSymmetric) {c : H}
    (h : ‖inner ℂ c (T c)‖ = ‖c‖ * ‖T c‖) : ∃ e : ℝ, T c = (e : ℂ) • c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hc]⟩
  by_cases hTc : T c = 0
  · exact ⟨0, by simp [hTc]⟩
  obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff hc hTc).mp h
  refine ⟨r.re, ?_⟩
  have hsym := hT c c
  change inner ℂ (T c) c = inner ℂ c (T c) at hsym
  rw [hr, inner_smul_left, inner_smul_right] at hsym
  have hn : inner ℂ c c ≠ 0 := inner_self_ne_zero.mpr hc
  have hconj : (starRingEnd ℂ) r = r := mul_right_cancel₀ hn hsym
  have him : r.im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  rw [hr]
  congr 1
  exact Complex.ext (by simp) (by simp [him])

/-- An eigenvector satisfies the equality in the Cauchy–Schwarz inequality. -/
theorem cauchySchwarz_eq_of_eigen {T : Op} {c : H} {e : ℝ} (h : T c = (e : ℂ) • c) :
    ‖inner ℂ c (T c)‖ = ‖c‖ * ‖T c‖ := by
  rw [h, inner_smul_right, norm_mul, norm_smul, inner_self_eq_norm_sq_to_K]
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_pow, RCLike.norm_ofReal, abs_norm]
  ring

/-- Enumeration of the candidate data: a rational window and a Fourier mode. -/
def candidateIndex : ℕ → ℚ × ℚ × Z := (exists_surjective_nat (ℚ × ℚ × Z)).choose

theorem candidateIndex_surjective : Function.Surjective candidateIndex :=
  (exists_surjective_nat (ℚ × ℚ × Z)).choose_spec

/-- The window projection of a Fourier mode, kept only when it is an eigenvector. -/
def eigenCandidate (T : Op) (P : ℕ → Op) (n : ℕ) : H :=
  if ‖inner ℂ (P n (fourierVector (candidateIndex n).2.2))
      (T (P n (fourierVector (candidateIndex n).2.2)))‖ =
    ‖P n (fourierVector (candidateIndex n).2.2)‖ * ‖T (P n (fourierVector (candidateIndex n).2.2))‖
  then P n (fourierVector (candidateIndex n).2.2) else 0

/-- Every candidate is an eigenvector or zero. -/
theorem eigenCandidate_eigen {T : Op} (hT : T.IsSymmetric) (P : ℕ → Op) (n : ℕ) :
    ∃ e : ℝ, T (eigenCandidate T P n) = (e : ℂ) • eigenCandidate T P n := by
  unfold eigenCandidate
  split_ifs with h
  · exact eigen_of_inner_eq hT h
  · exact ⟨0, by simp⟩

/-- On a diagonal fibre the eigenvector candidates of the window projections span a dense
subspace. -/
theorem DiagData.candidates_dense {T : Op} {M : ℝ} (d : DiagData T M) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (eigenCandidate T
      (fun n => d.window (candidateIndex n).1 (candidateIndex n).2.1)))).topologicalClosure := by
  set S := Submodule.span ℂ (Set.range (eigenCandidate T
      (fun n => d.window (candidateIndex n).1 (candidateIndex n).2.1)))
  have hperp : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    rw [Submodule.mem_orthogonal] at hy
    apply eq_zero_of_inner_basis d.b
    intro i
    obtain ⟨p, q, hp, hq, hiso⟩ := d.exists_isolating_window i
    set P := d.window p q
    have hPy : P y = 0 := by
      apply eq_zero_of_inner_basis fourierBasis
      intro a
      obtain ⟨n, hn⟩ := candidateIndex_surjective (p, q, a)
      have hmem : eigenCandidate T (fun n => d.window (candidateIndex n).1 (candidateIndex n).2.1) n
          = P (fourierVector a) := by
        unfold eigenCandidate
        simp only [hn]
        rw [ite_eq_left (cauchySchwarz_eq_of_eigen (d.window_eigen hiso _))]
      have hin : P (fourierVector a) ∈ S := Submodule.subset_span (Set.mem_range.mpr ⟨n, hmem⟩)
      have h0 := hy (P (fourierVector a)) hin
      have hs := d.window_isSymmetric (p : ℝ) q (fourierVector a) y
      change inner ℂ (P (fourierVector a)) y = inner ℂ (fourierVector a) (P y) at hs
      change inner ℂ (fourierVector a) (P y) = 0
      rw [← hs]
      exact h0
    have hPb : P (d.b i) = d.b i := by
      rw [d.window_basis, Set.indicator_of_mem (show d.ev i ∈ Set.Ioo (p : ℝ) q from ⟨hp, hq⟩)]
      simp
    rw [← hPb]
    have hs := d.window_isSymmetric (p : ℝ) q (d.b i) y
    change inner ℂ (P (d.b i)) y = inner ℂ (d.b i) (P y) at hs
    rw [hs, hPy, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hperp]
  simp

/-- Gram–Schmidt applied to eigenvectors of a symmetric operator keeps each vector in the
eigenspace of its input. -/
theorem gramSchmidt_eigen {T : Op} (hT : T.IsSymmetric) {f : ℕ → H}
    (hf : ∀ n, ∃ e : ℝ, T (f n) = (e : ℂ) • f n) (n : ℕ) {e : ℝ}
    (he : T (f n) = (e : ℂ) • f n) : T (gramSchmidt ℂ f n) = (e : ℂ) • gramSchmidt ℂ f n := by
  induction n using Nat.strong_induction_on generalizing e with
  | _ n ih =>
  have hmem : gramSchmidt ℂ f n ∈ Module.End.eigenspace (T : Module.End ℂ H) (e : ℂ) := by
    rw [gramSchmidt_def]
    refine Submodule.sub_mem _ (Module.End.mem_eigenspace_iff.mpr he)
      (Submodule.sum_mem _ fun i hi => ?_)
    rw [Submodule.starProjection_singleton]
    obtain ⟨ei, hei⟩ := hf i
    have hgi := ih i (Finset.mem_Iio.mp hi) hei
    by_cases hee : ei = e
    · subst hee
      exact Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr hgi)
    · have h0 : inner ℂ (gramSchmidt ℂ f i) (f n) = 0 := by
        have hs := hT (gramSchmidt ℂ f i) (f n)
        change inner ℂ (T (gramSchmidt ℂ f i)) (f n) = inner ℂ (gramSchmidt ℂ f i) (T (f n)) at hs
        rw [hgi, he, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hs
        have hne : ((ei : ℂ) - e) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hee
        have : ((ei : ℂ) - e) * inner ℂ (gramSchmidt ℂ f i) (f n) = 0 := by
          rw [sub_mul, hs, sub_self]
        exact (mul_eq_zero.mp this).resolve_left hne
      rw [h0, zero_div, zero_smul]
      exact Submodule.zero_mem _
  exact Module.End.mem_eigenspace_iff.mp hmem

/-- A sequence whose span is dense in the infinite-dimensional cell space has infinitely many
nonzero terms. -/
theorem infinite_nonzero_of_dense {u : ℕ → H}
    (hd : ⊤ ≤ (Submodule.span ℂ (Set.range u)).topologicalClosure) : {n | u n ≠ 0}.Infinite := by
  intro hfin
  set S := {n | u n ≠ 0}
  have hspan : Submodule.span ℂ (Set.range u) = Submodule.span ℂ (u '' S) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      by_cases h : u n = 0
      · rw [h]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨n, h, rfl⟩
    · exact Submodule.span_mono (Set.image_subset_range _ _)
  have : FiniteDimensional ℂ (Submodule.span ℂ (u '' S)) :=
    FiniteDimensional.span_of_finite ℂ (hfin.image u)
  have hcl : (Submodule.span ℂ (u '' S)).topologicalClosure = Submodule.span ℂ (u '' S) :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  rw [hspan, hcl] at hd
  have htop : Submodule.span ℂ (u '' S) = ⊤ := top_le_iff.mp hd
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := htop ▸ inferInstance
  have : FiniteDimensional ℂ H := (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  exact Module.Finite.not_linearIndependent_of_infinite (fun a : Z => fourierBasis a)
    fourierBasis.orthonormal.linearIndependent

/-- The position of the `i`-th nonzero Gram–Schmidt vector. -/
def nonzeroIndex (v : ℕ → H) (i : ℕ) : ℕ := Nat.nth (fun n => gramSchmidt ℂ v n ≠ 0) i

/-- The `i`-th nonzero Gram–Schmidt vector, normalized. -/
def selectedVector (v : ℕ → H) (i : ℕ) : H := gramSchmidtNormed ℂ v (nonzeroIndex v i)

/-- From eigenvector candidates with dense span to a complete orthonormal eigenbasis. -/
theorem selectedVector_eigenbasis {T : Op} (hT : T.IsSymmetric) {v : ℕ → H}
    (he : ∀ n, ∃ e : ℝ, T (v n) = (e : ℂ) • v n)
    (hd : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    {n | gramSchmidt ℂ v n ≠ 0}.Infinite ∧ Orthonormal ℂ (selectedVector v) ∧
      ⊤ ≤ (Submodule.span ℂ (Set.range (selectedVector v))).topologicalClosure ∧
      ∀ i, ∃ e : ℝ, T (selectedVector v i) = (e : ℂ) • selectedVector v i := by
  classical
  set u := gramSchmidt ℂ v
  have hdu : ⊤ ≤ (Submodule.span ℂ (Set.range u)).topologicalClosure := by
    rw [span_gramSchmidt]; exact hd
  have hinf := infinite_nonzero_of_dense hdu
  have hmono := Nat.nth_strictMono hinf
  have hmem (i : ℕ) : u (nonzeroIndex v i) ≠ 0 := Nat.nth_mem_of_infinite hinf i
  refine ⟨hinf, ?_, ?_, ?_⟩
  · have ho := gramSchmidtNormed_orthonormal' (𝕜 := ℂ) v
    let f : ℕ → {n | gramSchmidtNormed ℂ v n ≠ 0} := fun i => ⟨nonzeroIndex v i, by
      simp only [Set.mem_ofPred_eq, gramSchmidtNormed, ne_eq, smul_eq_zero, inv_eq_zero]
      rintro (h | h)
      · exact hmem i (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp h))
      · exact hmem i h⟩
    exact ho.comp f fun i j h => hmono.injective (congrArg Subtype.val h)
  · refine hdu.trans (Submodule.topologicalClosure_mono ?_)
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    by_cases h : u n = 0
    · rw [h]; exact Submodule.zero_mem _
    · have hn : nonzeroIndex v (Nat.count (fun m => u m ≠ 0) n) = n := Nat.nth_count h
      have hne : ((‖u n‖ : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h
      have hsel : selectedVector v (Nat.count (fun m => u m ≠ 0) n) =
          (((‖u n‖ : ℝ) : ℂ))⁻¹ • u n := by
        simp only [selectedVector, hn, gramSchmidtNormed]
        rfl
      have hu : u n = ((‖u n‖ : ℝ) : ℂ) • selectedVector v (Nat.count (fun m => u m ≠ 0) n) := by
        rw [hsel, smul_inv_smul₀ hne]
      rw [hu]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · intro i
    obtain ⟨e, hev⟩ := he (nonzeroIndex v i)
    refine ⟨e, ?_⟩
    simp only [selectedVector, gramSchmidtNormed, map_smul,
      gramSchmidt_eigen hT he (nonzeroIndex v i) hev, smul_comm (e : ℂ)]

section Measurable

variable {K : Type*} [MeasurableSpace K]

/-- The Gram–Schmidt process preserves strong measurability. -/
theorem gramSchmidt_stronglyMeasurable {f : K → ℕ → H}
    (hf : ∀ n, StronglyMeasurable fun κ => f κ n) (n : ℕ) :
    StronglyMeasurable fun κ => gramSchmidt ℂ (f κ) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have he : (fun κ => gramSchmidt ℂ (f κ) n) = fun κ => f κ n - ∑ i ∈ Finset.Iio n,
      (inner ℂ (gramSchmidt ℂ (f κ) i) (f κ n) / (((‖gramSchmidt ℂ (f κ) i‖ ^ 2 : ℝ)) : ℂ)) •
        gramSchmidt ℂ (f κ) i := by
    funext κ
    rw [gramSchmidt_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Submodule.starProjection_singleton ℂ _
  rw [he]
  refine (hf n).sub (Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_)
  have hi' := ih i (Finset.mem_Iio.mp hi)
  refine StronglyMeasurable.smul (𝕜 := ℂ) ?_ hi'
  exact ((hi'.inner (hf n)).measurable.div
    (Complex.measurable_ofReal.comp (hi'.norm.measurable.pow_const 2))).stronglyMeasurable

theorem measurableSet_ne_zero {f : K → H} (hf : StronglyMeasurable f) :
    MeasurableSet {κ | f κ ≠ 0} := by
  have h : {κ | f κ ≠ 0} = (fun κ => ‖f κ‖) ⁻¹' {0}ᶜ := by
    ext κ; simp
  rw [h]
  exact hf.norm.measurable (measurableSet_singleton 0).compl

/-- Selecting the value of a countable family of measurable fields at a measurable index. -/
theorem stronglyMeasurable_at_index {β : Type*} [NormedAddCommGroup β] {g : ℕ → K → β}
    (hg : ∀ n, StronglyMeasurable (g n))
    {N : K → ℕ} (hN : ∀ n, MeasurableSet {κ | N κ = n}) :
    StronglyMeasurable fun κ => g (N κ) κ := by
  classical
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun m κ => ∑ n ∈ Finset.range m, {κ | N κ = n}.indicator (g n) κ) (fun m => ?_) ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun n _ => (hg n).indicator (hN n)
  · rw [tendsto_pi_nhds]
    intro κ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (N κ)] with m hm
    rw [Finset.sum_eq_single (N κ)]
    · simp
    · intro n _ hn
      rw [Set.indicator_of_notMem]
      exact fun h => hn h.symm
    · intro h
      exact absurd (Finset.mem_range.mpr hm) h

/-- The selected vectors are measurable when infinitely many Gram–Schmidt vectors are
nonzero on every fibre. -/
theorem selectedVector_stronglyMeasurable {f : K → ℕ → H}
    (hf : ∀ n, StronglyMeasurable fun κ => f κ n)
    (hinf : ∀ κ, {n | gramSchmidt ℂ (f κ) n ≠ 0}.Infinite) (i : ℕ) :
    StronglyMeasurable fun κ => selectedVector (f κ) i := by
  classical
  have hg := gramSchmidt_stronglyMeasurable hf
  have hz (n : ℕ) := measurableSet_ne_zero (hg n)
  have hcount (n : ℕ) : Measurable fun κ => Nat.count (fun m => gramSchmidt ℂ (f κ) m ≠ 0) n := by
    have he : (fun κ => Nat.count (fun m => gramSchmidt ℂ (f κ) m ≠ 0) n) = fun κ =>
        ∑ m ∈ Finset.range n, if gramSchmidt ℂ (f κ) m ≠ 0 then 1 else 0 := by
      funext κ
      rw [Nat.count_eq_card_filter_range, Finset.card_filter]
    rw [he]
    exact Finset.measurable_sum _ fun m _ => Measurable.ite (hz m) measurable_const measurable_const
  have hN (n : ℕ) : MeasurableSet {κ | nonzeroIndex (f κ) i = n} := by
    have he : {κ | nonzeroIndex (f κ) i = n} = {κ | gramSchmidt ℂ (f κ) n ≠ 0} ∩
        {κ | Nat.count (fun m => gramSchmidt ℂ (f κ) m ≠ 0) n = i} := by
      ext κ
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, nonzeroIndex]
      constructor
      · rintro rfl
        exact ⟨Nat.nth_mem_of_infinite (hinf κ) i, Nat.count_nth_of_infinite (hinf κ) i⟩
      · rintro ⟨h1, rfl⟩
        exact Nat.nth_count h1
    rw [he]
    exact (hz n).inter (hcount n (measurableSet_singleton i))
  have hgn (n : ℕ) : StronglyMeasurable fun κ => gramSchmidtNormed ℂ (f κ) n := by
    change StronglyMeasurable fun κ => ((‖gramSchmidt ℂ (f κ) n‖ : ℂ))⁻¹ • gramSchmidt ℂ (f κ) n
    refine StronglyMeasurable.smul (𝕜 := ℂ) ?_ (hg n)
    exact (Complex.measurable_ofReal.comp (hg n).norm.measurable).inv.stronglyMeasurable
  exact stronglyMeasurable_at_index (g := fun n κ => gramSchmidtNormed ℂ (f κ) n) hgn hN

end Measurable

/-- **Measurable eigenbasis.** A weakly measurable field of bounded operators which on almost
every fibre is diagonal in a complete orthonormal basis, with nonzero real eigenvalues in
`[-M, M]` accumulating only at zero, has an almost everywhere complete orthonormal eigenbasis
whose vectors are strongly measurable in the fibre. -/
theorem exists_measurable_eigenbasis {K : Type*} [MeasurableSpace K] {ν : Measure K}
    {T : K → Op} (hT : ∀ x, AEStronglyMeasurable (fun κ => T κ x) ν) {M : ℝ}
    (hd : ∀ᵐ κ ∂ν, Nonempty (DiagData (T κ) M)) :
    ∃ B : K → ℕ → H, (∀ i, StronglyMeasurable fun κ => B κ i) ∧
      ∀ᵐ κ ∂ν, Orthonormal ℂ (B κ) ∧
        ⊤ ≤ (Submodule.span ℂ (Set.range (B κ))).topologicalClosure ∧
        ∀ i, ∃ e : ℝ, T κ (B κ i) = (e : ℂ) • B κ i := by
  classical
  let P (n : ℕ) (κ : K) : Op := windowField T M (candidateIndex n).1 (candidateIndex n).2.1 κ
  let a (n : ℕ) : H := fourierVector (candidateIndex n).2.2
  have hc (n : ℕ) : AEStronglyMeasurable (fun κ => P n κ (a n)) ν :=
    windowField_aestronglyMeasurable hT hd _ _ _
  let c (n : ℕ) : K → H := (hc n).mk
  have hcm (n : ℕ) : StronglyMeasurable (c n) := (hc n).stronglyMeasurable_mk
  have hw (n : ℕ) : AEStronglyMeasurable (fun κ => T κ (c n κ)) ν :=
    aestronglyMeasurable_apply hT (hcm n).aestronglyMeasurable
  let w (n : ℕ) : K → H := (hw n).mk
  have hwm (n : ℕ) : StronglyMeasurable (w n) := (hw n).stronglyMeasurable_mk
  -- a measurable set of full measure on which the operators are diagonal
  let Good : Set K := {κ | Nonempty (DiagData (T κ) M) ∧
    ∀ n, c n κ = P n κ (a n) ∧ w n κ = T κ (c n κ)}
  have hgood : ∀ᵐ κ ∂ν, κ ∈ Good := by
    have h1 := ae_all_iff.mpr fun n => (hc n).ae_eq_mk
    have h2 := ae_all_iff.mpr fun n => (hw n).ae_eq_mk
    filter_upwards [hd, h1, h2] with κ hκ e1 e2
    exact ⟨hκ, fun n => ⟨(e1 n).symm, (e2 n).symm⟩⟩
  let G : Set K := (toMeasurable ν Goodᶜ)ᶜ
  have hG : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGsub : G ⊆ Good := fun κ hκ => by
    by_contra h
    exact hκ (subset_toMeasurable ν Goodᶜ h)
  have hGae : ∀ᵐ κ ∂ν, κ ∈ G := by
    have h0 : ν Goodᶜ = 0 := hgood
    change ν (Gᶜ) = 0
    simp only [G, compl_compl, measure_toMeasurable]
    exact h0
  -- the candidate vectors: eigenvector tests on the good set, Fourier modes elsewhere
  let v (κ : K) (n : ℕ) : H := if κ ∈ G then
      (if ‖inner ℂ (c n κ) (w n κ)‖ = ‖c n κ‖ * ‖w n κ‖ then c n κ else 0)
    else fourierVector (fun _ => (n : ℤ))
  have hvm (n : ℕ) : StronglyMeasurable fun κ => v κ n := by
    refine StronglyMeasurable.ite hG ?_ stronglyMeasurable_const
    refine StronglyMeasurable.ite ?_ (hcm n) stronglyMeasurable_const
    exact measurableSet_eq_fun ((hcm n).inner (hwm n)).norm.measurable
      ((hcm n).norm.measurable.mul (hwm n).norm.measurable)
  have hgoodfib (κ : K) (hκ : κ ∈ G) :
      {n | gramSchmidt ℂ (v κ) n ≠ 0}.Infinite ∧ Orthonormal ℂ (selectedVector (v κ)) ∧
      ⊤ ≤ (Submodule.span ℂ (Set.range (selectedVector (v κ)))).topologicalClosure ∧
      ∀ i, ∃ e : ℝ, T κ (selectedVector (v κ) i) = (e : ℂ) • selectedVector (v κ) i := by
    obtain ⟨hne, hcw⟩ := hGsub hκ
    set d := hne.some
    have hv : v κ = eigenCandidate (T κ)
        (fun n => d.window (candidateIndex n).1 (candidateIndex n).2.1) := by
      funext n
      have h1 := (hcw n).1
      have h2 := (hcw n).2
      simp only [P, a, windowField_eq T M _ _ κ hne] at h1
      simp only [v, ite_eq_left hκ, eigenCandidate, h2, h1]
      rfl
    rw [hv]
    exact selectedVector_eigenbasis d.isSymmetric (eigenCandidate_eigen d.isSymmetric _)
      d.candidates_dense
  have hbad (κ : K) (hκ : κ ∉ G) : {n | gramSchmidt ℂ (v κ) n ≠ 0}.Infinite := by
    have hv : v κ = fun n : ℕ => fourierVector (fun _ => (n : ℤ)) := funext fun n => by
      simp only [v, ite_eq_right hκ]
    have hinj : Function.Injective (fun n : ℕ => (fun _ : Fin 3 => (n : ℤ))) := by
      intro m n h
      have := congrFun h 0
      simpa using this
    have horth : Orthonormal ℂ (fun n : ℕ => fourierVector (fun _ => (n : ℤ))) :=
      fourierBasis.orthonormal.comp _ hinj
    rw [hv, gramSchmidt_of_orthogonal ℂ horth.2]
    have : {n | (fun n : ℕ => fourierVector (fun _ => (n : ℤ))) n ≠ 0} = Set.univ :=
      Set.eq_univ_of_forall fun n => horth.ne_zero n
    rw [this]
    exact Set.infinite_univ
  have hinf (κ : K) : {n | gramSchmidt ℂ (v κ) n ≠ 0}.Infinite := by
    by_cases hκ : κ ∈ G
    · exact (hgoodfib κ hκ).1
    · exact hbad κ hκ
  refine ⟨fun κ => selectedVector (v κ), fun i => selectedVector_stronglyMeasurable hvm hinf i, ?_⟩
  filter_upwards [hGae] with κ hκ
  exact (hgoodfib κ hκ).2

end ThermalCrystals.Ground
