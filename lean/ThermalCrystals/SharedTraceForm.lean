import ThermalCrystals.GibbsPreparedOperator

/-!
# Trace identity for nonnegative overlap forms

For a positive operator `T` with an eigenbasis `T e_i = λ_i e_i` and a
nonnegative quadratic form written as a countable sum of squared overlaps,
`Q(u) = Σ_k |⟨φ_k, u⟩|²` (valued in `[0, ∞]`), the eigen-weighted form
`Σ_i λ_i Q(e_i)` equals the form trace `Σ_k ⟨φ_k, T φ_k⟩`. The form trace
is additive along norm-convergent sums of positive operators, scales with
nonnegative weights, and on an ensemble operator `∫ |w(y)⟩⟨w(y)| dμ` it is
`∫ Q(w(y)) dμ`. Together: `Σ_i λ_i Q(e_i) = Σ ∫ Q(w)` for any operator built
from ensembles by nonnegative sums, with no domain hypothesis (both sides
are in `[0, ∞]`; Tonelli does the rest).

The kinetic form (`sectorKin`), the H² weight and every nonnegative
multiplication form `∫ W |u|²` are overlap forms (`sector_kin_overlap`,
`mult_overlap` below).
-/

noncomputable section
open MeasureTheory Set Filter Topology InnerProductSpace
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary
namespace TraceForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {κ : Type*} (φ : κ → H)

/-- The nonnegative quadratic form `u ↦ Σ_k |⟨φ_k, u⟩|²`, valued in `[0, ∞]`. -/
def overlapForm (u : H) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (‖inner ℂ (φ k) u‖^2)

/-- The form trace `Σ_k Re ⟨φ_k, T φ_k⟩` of an operator. -/
def overlapTrace (T : H →L[ℂ] H) : ℝ≥0∞ := ∑' k, ENNReal.ofReal (inner ℂ (φ k) (T (φ k))).re

/-- The quadratic form of a positive operator in an eigenbasis. -/
theorem eigen_quad_hasSum {ι : Type*} (T : H →L[ℂ] H) (hT : T.IsPositive) (e : HilbertBasis ι ℂ H)
    (ev : ι → ℝ) (heig : ∀ i, T (e i) = (ev i : ℂ) • e i) (x : H) :
    HasSum (fun i => ev i * ‖inner ℂ (e i) x‖^2) (inner ℂ x (T x)).re := by
  have h := e.hasSum_inner_mul_inner x (T x)
  have sym : ∀ i, inner ℂ (e i) (T x) = (ev i : ℂ) * inner ℂ (e i) x := by
    intro i
    have hs := hT.isSelfAdjoint.isSymmetric (e i) x
    simp only [ContinuousLinearMap.coe_coe] at hs
    rw [← hs, heig, inner_smul_left, Complex.conj_ofReal]
  have h' := Complex.reCLM.hasSum h
  convert h' using 1
  · funext i
    simp only [Complex.reCLM_apply, sym]
    have hc : inner ℂ (e i) x = conj (inner ℂ x (e i)) := (inner_conj_symm _ _).symm
    rw [hc, Complex.norm_conj, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  · rfl

/-- **Eigen side of the trace identity.** For a positive operator with an
eigenbasis and nonnegative eigenvalues, the form trace is the eigen-weighted
form, `Σ_k ⟨φ_k, T φ_k⟩ = Σ_i λ_i Q(e_i)` in `[0, ∞]`. -/
theorem overlapTrace_eigen {ι : Type*} (T : H →L[ℂ] H) (hT : T.IsPositive) (e : HilbertBasis ι ℂ H)
    (ev : ι → ℝ) (hev : ∀ i, 0 ≤ ev i) (heig : ∀ i, T (e i) = (ev i : ℂ) • e i) :
    overlapTrace φ T = ∑' i, ENNReal.ofReal (ev i) * overlapForm φ (e i) := by
  unfold overlapTrace overlapForm
  have row (k : κ) : ENNReal.ofReal (inner ℂ (φ k) (T (φ k))).re =
      ∑' i, ENNReal.ofReal (ev i * ‖inner ℂ (e i) (φ k)‖^2) := by
    have h := eigen_quad_hasSum T hT e ev heig (φ k)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (hev i) (sq_nonneg _)) h.summable]
  simp_rw [row, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun i => tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (hev i), norm_inner_symm]

omit [CompleteSpace H] in
/-- The form trace is additive along a norm-convergent sum of positive operators. -/
theorem overlapTrace_hasSum {D : Type*} (A : D → H →L[ℂ] H) {T : H →L[ℂ] H} (hA : HasSum A T)
    (pos : ∀ t, (A t).IsPositive) : overlapTrace φ T = ∑' t, overlapTrace φ (A t) := by
  unfold overlapTrace
  rw [tsum_comm]
  refine tsum_congr fun k => ?_
  have h : HasSum (fun t => (inner ℂ (φ k) (A t (φ k))).re) (inner ℂ (φ k) (T (φ k))).re :=
    Complex.reCLM.hasSum (((innerSL ℂ (φ k)).comp (ContinuousLinearMap.apply ℂ H (φ k))).hasSum hA)
  have nn : ∀ t, 0 ≤ (inner ℂ (φ k) (A t (φ k))).re := fun t => (pos t).re_inner_nonneg_right _
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg nn h.summable]

omit [CompleteSpace H] in
/-- The form trace scales with a nonnegative weight. -/
theorem overlapTrace_smul (c : ℝ) (hc : 0 ≤ c) (T : H →L[ℂ] H) :
    overlapTrace φ ((c : ℂ) • T) = ENNReal.ofReal c * overlapTrace φ T := by
  unfold overlapTrace
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul, ENNReal.ofReal_mul hc]

/-- **Ensemble side of the trace identity.** On an ensemble operator
`∫ |w(y)⟩⟨w(y)| dμ` the form trace is `∫ Q(w(y)) dμ`. -/
theorem overlapTrace_ensemble [Countable κ] {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (w : Y → H)
    (hm : AEStronglyMeasurable w μ) (hi : Integrable (fun y => ‖w y‖^2) μ) :
    overlapTrace φ (ensembleOperator μ w) = ∫⁻ y, overlapForm φ (w y) ∂μ := by
  unfold overlapTrace overlapForm
  rw [lintegral_tsum]
  · refine tsum_congr fun k => ?_
    rw [ensembleOperator_quad μ w hm hi (φ k), Complex.ofReal_re]
    have int : Integrable (fun y => ‖inner ℂ (w y) (φ k)‖^2) μ := by
      refine (hi.mul_const (‖φ k‖^2)).mono' ((hm.inner aestronglyMeasurable_const).norm.pow 2)
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ fun _ => sq_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [norm_inner_symm]
  · intro k
    have m1 : AEStronglyMeasurable (fun y => inner ℂ (φ k) (w y)) μ := aestronglyMeasurable_const.inner hm
    have m2 : AEMeasurable (fun y => ‖inner ℂ (φ k) (w y)‖^2) μ := (m1.norm.pow 2).aemeasurable
    exact m2.ennreal_ofReal

/-- A finite `[0, ∞]` sum of nonnegative reals reads out as a real sum. -/
theorem real_tsum_of_ofReal {ι : Type*} (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∑' i, ENNReal.ofReal (r i) ≠ ⊤) :
    Summable r ∧ ∑' i, r i = (∑' i, ENNReal.ofReal (r i)).toReal := by
  have e : (fun i => (ENNReal.ofReal (r i)).toReal) = r := funext fun i => ENNReal.toReal_ofReal (hr i)
  refine ⟨e ▸ ENNReal.summable_toReal h, ?_⟩
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), e]

/-! ### Multiplication forms -/

section Mult
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- `‖v‖² = ∫ |v|²` in `L²`, in `[0, ∞]`. -/
theorem ofReal_L2_norm_sq (v : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖v‖^2) = ∫⁻ x, ENNReal.ofReal (‖v x‖^2) ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have e : ‖v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
    have h := L2.inner_def (𝕜 := ℂ) v v
    rw [inner_self_eq_norm_sq_to_K] at h
    have h2 : (∫ a, inner ℂ (v a) (v a) ∂μ) = ((∫ a, ‖v a‖^2 ∂μ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [h2] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h)
  rw [e, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]

/-- The `m`-th integer band of a weight. -/
def band (W : X → ℝ) (m : ℕ) (x : X) : ℝ := if ⌊W x⌋₊ = m then W x else 0

theorem measurable_band {W : X → ℝ} (mW : Measurable W) (m : ℕ) : Measurable (band W m) :=
  Measurable.ite (measurableSet_eq_fun (Nat.measurable_floor.comp mW) measurable_const) mW measurable_const

omit [MeasurableSpace X] in
theorem band_nonneg {W : X → ℝ} (hW : ∀ x, 0 ≤ W x) (m : ℕ) (x : X) : 0 ≤ band W m x := by
  unfold band; split_ifs <;> simp [hW x]

omit [MeasurableSpace X] in
theorem band_le (W : X → ℝ) (m : ℕ) (x : X) : band W m x ≤ m + 1 := by
  unfold band
  split_ifs with h
  · have := Nat.lt_floor_add_one (W x); rw [h] at this; exact this.le
  · positivity

/-- Multiplication by the square root of a band, as a map of `L²` vectors. -/
def bandMul {W : X → ℝ} (mW : Measurable W) (m : ℕ) (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (MemLp.of_le_mul (c := m + 1) (Lp.memLp v)
    (((Complex.continuous_ofReal.measurable.comp ((measurable_band mW m).sqrt)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable v))
    (ae_of_all _ fun x => by
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      gcongr
      calc Real.sqrt (band W m x) ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (band_le W m x)
        _ ≤ m + 1 := by
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])).toLp
    (fun x => (Real.sqrt (band W m x) : ℂ) * v x)

theorem bandMul_ae {W : X → ℝ} (mW : Measurable W) (m : ℕ) (v : Lp ℂ 2 μ) :
    ⇑(bandMul (μ := μ) mW m v) =ᵐ[μ] fun x => (Real.sqrt (band W m x) : ℂ) * v x :=
  MemLp.coeFn_toLp _

theorem inner_bandMul {W : X → ℝ} (mW : Measurable W) (m : ℕ) (v u : Lp ℂ 2 μ) :
    inner ℂ (bandMul mW m v) u = inner ℂ v (bandMul mW m u) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [bandMul_ae mW m v, bandMul_ae mW m u] with x hv hu
  rw [hv, hu]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_bandMul {W : X → ℝ} (mW : Measurable W) (hW : ∀ x, 0 ≤ W x) (m : ℕ) (u : Lp ℂ 2 μ) :
    ENNReal.ofReal (‖bandMul mW m u‖^2) = ∫⁻ x, ENNReal.ofReal (band W m x * ‖u x‖^2) ∂μ := by
  rw [ofReal_L2_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [bandMul_ae mW m u] with x hx
  rw [hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (band_nonneg hW m x)]

/-- **Every nonnegative multiplication form is an overlap form.** Given a
Parseval family of `L²` (for instance a Hilbert basis), the form
`∫ W |u|²` (in `[0, ∞]`) is `Σ_k |⟨φ_k, u⟩|²` with `φ_{m,a} = √(W_m) b_a`,
`W_m` the `m`-th integer band of `W`. -/
theorem mult_overlap {ι : Type*} (b : ι → Lp ℂ 2 μ)
    (parseval : ∀ v, HasSum (fun a => ‖inner ℂ (b a) v‖^2) (‖v‖^2))
    (W : X → ℝ) (mW : Measurable W) (hW : ∀ x, 0 ≤ W x) :
    ∃ φ : ℕ × ι → Lp ℂ 2 μ, ∀ u : Lp ℂ 2 μ,
      ∫⁻ x, ENNReal.ofReal (W x * ‖u x‖^2) ∂μ = overlapForm φ u := by
  refine ⟨fun k => bandMul mW k.1 (b k.2), fun u => ?_⟩
  unfold overlapForm
  show _ = ∑' k : ℕ × ι, ENNReal.ofReal (‖inner ℂ (bandMul mW k.1 (b k.2)) u‖^2)
  rw [tsum_prod (f := fun m a => ENNReal.ofReal (‖inner ℂ (bandMul mW m (b a)) u‖^2))]
  have row (m : ℕ) : ∑' a, ENNReal.ofReal (‖inner ℂ (bandMul mW m (b a)) u‖^2) =
      ∫⁻ x, ENNReal.ofReal (band W m x * ‖u x‖^2) ∂μ := by
    simp_rw [inner_bandMul]
    have h := parseval (bandMul mW m u)
    rw [← norm_bandMul mW hW m u, ← h.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  simp_rw [row]
  have am (m : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (band W m x * ‖u x‖^2)) μ := by
    have h1 : AEMeasurable (fun x => ‖u x‖^2) μ := ((Lp.aestronglyMeasurable u).norm.pow 2).aemeasurable
    exact ((measurable_band mW m).aemeasurable.mul h1).ennreal_ofReal
  rw [← lintegral_tsum am]
  refine lintegral_congr fun x => ?_
  rw [tsum_eq_single ⌊W x⌋₊]
  · simp [band]
  · intro m hm
    simp [band, Ne.symm hm]

/-- `mult_overlap` for an a.e.-strongly-measurable nonnegative weight. -/
theorem mult_overlap_ae {ι : Type*} (b : ι → Lp ℂ 2 μ)
    (parseval : ∀ v, HasSum (fun a => ‖inner ℂ (b a) v‖^2) (‖v‖^2))
    (W : X → ℝ) (hW : AEStronglyMeasurable W μ) (nn : ∀ x, 0 ≤ W x) :
    ∃ φ : ℕ × ι → Lp ℂ 2 μ, ∀ u : Lp ℂ 2 μ,
      ∫⁻ x, ENNReal.ofReal (W x * ‖u x‖^2) ∂μ = overlapForm φ u := by
  obtain ⟨φ, hφ⟩ := mult_overlap b parseval (fun x => max (hW.mk W x) 0)
    (hW.stronglyMeasurable_mk.measurable.max measurable_const) (fun x => le_max_right _ _)
  refine ⟨φ, fun u => ?_⟩
  rw [← hφ u]
  refine lintegral_congr_ae ?_
  filter_upwards [hW.ae_eq_mk] with x hx
  rw [← hx, max_eq_left (nn x)]

/-- A signed multiplication form with finite positive and negative parts:
the integrand is integrable and the integral is the difference of the parts. -/
theorem integral_mul_of_parts (V : X → ℝ) (hV : AEStronglyMeasurable V μ) (u : Lp ℂ 2 μ)
    (hp : ∫⁻ x, ENNReal.ofReal (max (V x) 0 * ‖u x‖^2) ∂μ ≠ ⊤)
    (hn : ∫⁻ x, ENNReal.ofReal (max (-V x) 0 * ‖u x‖^2) ∂μ ≠ ⊤) :
    Integrable (fun x => V x * ‖u x‖^2) μ ∧
    ∫ x, V x * ‖u x‖^2 ∂μ = (∫⁻ x, ENNReal.ofReal (max (V x) 0 * ‖u x‖^2) ∂μ).toReal -
      (∫⁻ x, ENNReal.ofReal (max (-V x) 0 * ‖u x‖^2) ∂μ).toReal := by
  have mu : AEStronglyMeasurable (fun x => ‖u x‖^2) μ := (Lp.aestronglyMeasurable u).norm.pow 2
  have mp : AEStronglyMeasurable (fun x => max (V x) 0 * ‖u x‖^2) μ :=
    (hV.sup aestronglyMeasurable_const).mul mu
  have mn : AEStronglyMeasurable (fun x => max (-V x) 0 * ‖u x‖^2) μ :=
    (hV.neg.sup aestronglyMeasurable_const).mul mu
  have np : 0 ≤ᵐ[μ] fun x => max (V x) 0 * ‖u x‖^2 :=
    ae_of_all _ fun x => mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have nn : 0 ≤ᵐ[μ] fun x => max (-V x) 0 * ‖u x‖^2 :=
    ae_of_all _ fun x => mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have ip := (lintegral_ofReal_ne_top_iff_integrable mp np).1 hp
  have iN := (lintegral_ofReal_ne_top_iff_integrable mn nn).1 hn
  have e : (fun x => V x * ‖u x‖^2) = fun x => max (V x) 0 * ‖u x‖^2 - max (-V x) 0 * ‖u x‖^2 := by
    funext x; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [e]
  refine ⟨ip.sub iN, ?_⟩
  rw [integral_sub ip iN, integral_eq_lintegral_of_nonneg_ae np mp, integral_eq_lintegral_of_nonneg_ae nn mn]

end Mult

/-- **Real readout of a weighted `[0, ∞]` sum.** If `Σ_i p q_i F_i` is finite
with `p > 0` and `q ≥ 0`, every occupied `F_i` is finite, `q_i F_i` is
summable, and `p Σ_i q_i F_i` is the real value of the sum. -/
theorem weighted_readout {ι : Type*} {p : ℝ} (hp : 0 < p) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (F : ι → ℝ≥0∞) (h : ∑' i, ENNReal.ofReal (p * q i) * F i ≠ ⊤) :
    (∀ i, 0 < q i → F i ≠ ⊤) ∧ Summable (fun i => q i * (F i).toReal) ∧
      p * ∑' i, q i * (F i).toReal = (∑' i, ENNReal.ofReal (p * q i) * F i).toReal := by
  have fin (i) (hi : 0 < q i) : F i ≠ ⊤ := by
    intro top
    apply h
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine le_trans ?_ (le_tsum (fun i => ENNReal.ofReal (p * q i) * F i) i)
    rw [top, ENNReal.mul_top (by simp [mul_pos hp hi])]
    exact le_top
  have term (i) : ENNReal.ofReal (p * q i) * F i = ENNReal.ofReal (p * (q i * (F i).toReal)) := by
    rcases (hq i).eq_or_lt with h0 | hi
    · simp [← h0]
    · rw [← mul_assoc, ENNReal.ofReal_mul (mul_pos hp hi).le, ENNReal.ofReal_toReal (fin i hi)]
  simp_rw [term] at h ⊢
  obtain ⟨sm, eq⟩ := real_tsum_of_ofReal _ (fun i => mul_nonneg hp.le (mul_nonneg (hq i) ENNReal.toReal_nonneg)) h
  refine ⟨fin, (summable_mul_left_iff hp.ne').1 sm, ?_⟩
  rw [← tsum_mul_left, eq]

/-! ### Fourier forms on the physical sector -/

section Sector
variable {N : ℕ}

/-- Parseval in the physical Fourier modes. -/
theorem sector_parseval_norm (S : Lattice) (v : SpaceSpinL2 S N) :
    HasSum (fun a : SectorSpin N × SectorFreq N => ‖inner ℂ (sectorMode S a.1 a.2) v‖^2) (‖v‖^2) := by
  have h := Complex.reCLM.hasSum (sector_parseval S v v)
  convert h using 1
  · funext a
    simp only [Complex.reCLM_apply, sectorCoeff, Complex.conj_mul']
    norm_cast
  · simp only [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    norm_cast

/-- Fourier modes weighted by a real multiplier. -/
def weightedModes (S : Lattice) (f : SectorFreq N → ℝ) (a : SectorSpin N × SectorFreq N) : SpaceSpinL2 S N :=
  (f a.2 : ℂ) • sectorMode S a.1 a.2

theorem overlapForm_weightedModes (S : Lattice) (f : SectorFreq N → ℝ) (u : SpaceSpinL2 S N) :
    overlapForm (weightedModes S f) u =
      ∑ s, ∑' n, ENNReal.ofReal (f n ^ 2 * ‖sectorCoeff S u s n‖^2) := by
  unfold overlapForm weightedModes
  rw [tsum_prod (f := fun s n => ENNReal.ofReal (‖inner ℂ ((f n : ℂ) • sectorMode S s n) u‖^2)), tsum_fintype]
  refine Finset.sum_congr rfl fun s _ => tsum_congr fun n => ?_
  rw [inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rfl

/-- **The kinetic energy in `[0, ∞]`**: `Σ_s Σ_n |k_n|²/2 · |û(s,n)|²`. It is
finite exactly on the H¹ form domain, where its real value is `Re sectorKin(u,u)`. -/
def sectorKinENN (S : Lattice) (u : SpaceSpinL2 S N) : ℝ≥0∞ :=
  ∑ s, ∑' n, ENNReal.ofReal (sectorSymbol S n * ‖sectorCoeff S u s n‖^2)

theorem sectorKinENN_overlap (S : Lattice) (u : SpaceSpinL2 S N) :
    sectorKinENN S u = overlapForm (weightedModes S (fun n => Real.sqrt (sectorSymbol S n))) u := by
  rw [overlapForm_weightedModes]
  simp_rw [Real.sq_sqrt (sectorSymbol_nonneg S _)]
  rfl

/-- On finite kinetic energy, the real kinetic form is its value. -/
theorem sectorKin_re_eq (S : Lattice) (u : SpaceSpinL2 S N) (h : sectorKinENN S u ≠ ⊤) :
    (sectorKin S u u).re = (sectorKinENN S u).toReal := by
  have hterm (s : SectorSpin N) (n : SectorFreq N) :
      (sectorSymbol S n : ℂ) * (conj (sectorCoeff S u s n) * sectorCoeff S u s n) =
        ((sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; norm_cast
  have hreal : sectorKin S u u = ((∑ s : SectorSpin N, ∑' n : SectorFreq N,
      sectorSymbol S n * ‖sectorCoeff S u s n‖ ^ 2 : ℝ) : ℂ) := by
    simp [sectorKin, hterm, Complex.ofReal_tsum]
  have each (s : SectorSpin N) := ENNReal.sum_ne_top.1 h s (Finset.mem_univ s)
  rw [hreal, Complex.ofReal_re, sectorKinENN, ENNReal.toReal_sum (fun s _ => each s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact (real_tsum_of_ofReal _ (fun n => mul_nonneg (sectorSymbol_nonneg S n) (sq_nonneg _)) (each s)).2

end Sector

end TraceForm
end ThermalCrystals.PhysicalBoundary
