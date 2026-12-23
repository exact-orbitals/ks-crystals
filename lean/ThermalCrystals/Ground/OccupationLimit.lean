module

public import ThermalCrystals.Ground.FourierEnergy
public import ThermalCrystals.Ground.WeakExtraction

/-!
# Weak limits of weighted occupation fields

Let `γⱼ(κ)` be density matrices on the fibres of the zone with measurable Fourier matrices, and
let `Sκ` be the operator `1 - ½ D²` in the fibre `κ`. A uniform bound for `Tr (Sκ γⱼ(κ) Sκ)`
bounds the fields `Sκ γⱼ(κ) Sκ` in `L²` of the zone with values in the Hilbert–Schmidt operators.

`weighted_occupation_limit`: a subsequence converges weakly there to `Sκ Γ(κ) Sκ`, where the
Fourier matrix `Γ(κ)` is positive with cap two and `Tr (Sκ Γ(κ) Sκ)` obeys the same bound for
almost every `κ`.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open OperatorLayerMajorization

local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- Fourier matrix fields: one complex function on the zone for each pair of modes. -/
abbrev FourierField := Z → Z → K → ℂ

/-- The product of the zone with the pairs of Fourier modes. -/
def modeMeasure : Measure (K × (Z × Z)) := zoneMeasure.prod Measure.count

instance : SFinite modeMeasure := by unfold modeMeasure; infer_instance

/-- The matrix of `Sκ M(κ) Sκ`, where `Sκ` is the operator `1 - ½ D²` in the fibre `κ`. -/
def weighted (L : Lattice) (M : FourierField) (p : K × (Z × Z)) : ℂ :=
  symbol L p.1 p.2.1 * symbol L p.1 p.2.2 * M p.2.1 p.2.2 p.1

/-- Bounded sequences in `L²` have weakly convergent subsequences. -/
theorem l2_weak_subseq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsSeparable ν] [SFinite ν] {F : ℕ → X → ℂ} (hF : ∀ j, MemLp (F j) 2 ν) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hb : ∀ j, eLpNorm (F j) 2 ν ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : X → ℂ, StronglyMeasurable G ∧ MemLp G 2 ν ∧
      ∀ T : X → ℂ, MemLp T 2 ν →
        Tendsto (fun j => ∫ x, T x * F (φ j) x ∂ν) atTop (𝓝 (∫ x, T x * G x ∂ν)) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨φ, hφ, y, hy⟩ := exists_common_weak_subseq (ι := Unit)
    (fun _ j => (hF j).toLp) (fun _ => C.toReal) fun _ j => by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hC (hb j)
  refine ⟨φ, hφ, y (), Lp.stronglyMeasurable _, Lp.memLp _, fun T hT => ?_⟩
  have hl {f : X → ℂ} (u : Lp ℂ 2 ν) (hf : (u : X → ℂ) =ᵐ[ν] f) :
      conj (inner ℂ u (hT.star.toLp (star T))) = ∫ x, T x * f x ∂ν := by
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hf, hT.star.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp only [Pi.star_apply, RCLike.inner_apply, map_mul, RCLike.star_def, RCLike.conj_conj]
  have h := (Complex.continuous_conj.tendsto _).comp (hy () (hT.star.toLp (star T)))
  rw [hl (y ()) .rfl] at h
  exact h.congr fun j => hl _ (hF (φ j)).coeFn_toLp

private theorem tsum_mul_self {ι : Type*} (f : ι → ℝ≥0∞) :
    ∑' q : ι × ι, f q.1 * f q.2 = (∑' a, f a) ^ 2 := by
  have h : ∑' q : ι × ι, f q.1 * f q.2 = ∑' a, ∑' b, f a * f b :=
    tsum_prod (f := fun a b => f a * f b)
  simp only [h, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sq]

/-- The Hilbert–Schmidt norm of `Sκ M Sκ` is at most its trace. -/
theorem tsum_weighted_sq_le (L : Lattice) {M : FourierField} {κ : K}
    (hM : ∀ (S : Finset Z) (c : Z → ℂ), OccupationBoundOn (fun a b => M a b κ) S c) {C : ℝ}
    (hs : Summable fun a => symbol L κ a ^ 2 * (M a a κ).re)
    (hC : (∑' a, symbol L κ a ^ 2 * (M a a κ).re) ≤ C) :
    ∑' q : Z × Z, ‖weighted L M (κ, q)‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
  set x : Z → ℝ := fun a => symbol L κ a ^ 2 * (M a a κ).re
  have hx (a : Z) : 0 ≤ x a := mul_nonneg (sq_nonneg _) (fourierField_diag_nonneg hM a)
  have h (q : Z × Z) : ‖weighted L M (κ, q)‖ₑ ^ 2 ≤
      ENNReal.ofReal (x q.1) * ENNReal.ofReal (x q.2) := by
    rw [← ENNReal.ofReal_mul (hx _), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : ‖weighted L M (κ, q)‖ = symbol L κ q.1 * symbol L κ q.2 * ‖M q.1 q.2 κ‖ := by
      simp [weighted, abs_of_pos (symbol_pos L κ _)]
    rw [hn, mul_pow]
    refine (mul_le_mul_of_nonneg_left (fourierField_entry_sq_le hM q.1 q.2)
      (sq_nonneg _)).trans_eq ?_
    simp only [x]
    ring
  calc _ ≤ ∑' q : Z × Z, ENNReal.ofReal (x q.1) * ENNReal.ofReal (x q.2) := tsum_le_tsum h
    _ = ENNReal.ofReal (∑' a, x a) ^ 2 := by
      rw [ENNReal.ofReal_tsum_of_nonneg hx hs]
      exact tsum_mul_self fun a => ENNReal.ofReal (x a)
    _ ≤ _ := by gcongr

theorem modes_aestronglyMeasurable {F : K × (Z × Z) → ℂ}
    (h : ∀ q, AEStronglyMeasurable (fun κ => F (κ, q)) zoneMeasure) :
    AEStronglyMeasurable F modeMeasure := by
  refine ⟨fun p => (h p.2).mk _ p.1, (measurable_from_prod_countable_left fun q =>
    (h q).stronglyMeasurable_mk.measurable).stronglyMeasurable, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_all_iff.mpr fun q => (h q).ae_eq_mk)] with p hp using hp p.2

theorem weighted_aestronglyMeasurable (L : Lattice) {M : FourierField}
    (hM : ∀ a b, AEStronglyMeasurable (M a b) zoneMeasure) :
    AEStronglyMeasurable (weighted L M) modeMeasure := by
  refine modes_aestronglyMeasurable fun q => ?_
  have hs (a : Z) : Continuous fun κ => (symbol L κ a : ℂ) := by
    unfold symbol Lattice.kin Lattice.momentum
    fun_prop
  exact ((hs q.1).mul (hs q.2)).aestronglyMeasurable.mul (hM q.1 q.2)

theorem weighted_memLp (L : Lattice) {M : FourierField}
    (hm : ∀ a b, AEStronglyMeasurable (M a b) zoneMeasure) {C : ℝ}
    (hM : ∀ᵐ κ ∂zoneMeasure, (∀ (S : Finset Z) (c : Z → ℂ), OccupationBoundOn (fun a b => M a b κ) S c) ∧
      Summable (fun a => symbol L κ a ^ 2 * (M a a κ).re) ∧
      (∑' a, symbol L κ a ^ 2 * (M a a κ).re) ≤ C) :
    MemLp (weighted L M) 2 modeMeasure ∧
      eLpNorm (weighted L M) 2 modeMeasure ≤ ENNReal.ofReal C := by
  have hw := weighted_aestronglyMeasurable L hm
  have h : ∫⁻ p, ‖weighted L M p‖ₑ ^ 2 ∂modeMeasure ≤ ENNReal.ofReal C ^ 2 := by
    rw [modeMeasure, lintegral_prod _ (hw.eNorm.pow_const 2)]
    simp only [lintegral_count]
    calc _ ≤ ∫⁻ _, ENNReal.ofReal C ^ 2 ∂zoneMeasure :=
          lintegral_mono_ae (hM.mono fun κ h => tsum_weighted_sq_le L h.1 h.2.1 h.2.2)
      _ = _ := by simp
  have hb : eLpNorm (weighted L M) 2 modeMeasure ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hw]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact ⟨hb.trans_lt ENNReal.ofReal_lt_top, hb⟩

/-- The Fourier matrices of a field of density matrices. -/
def occupationField (γ : K → DensityMatrix) : FourierField := fun a b κ => fourierEntry (γ κ) a b

theorem integral_modes {F : K × (Z × Z) → ℂ} (hF : Integrable F modeMeasure) :
    Integrable (fun κ => ∑' q, F (κ, q)) zoneMeasure ∧
      ∫ p, F p ∂modeMeasure = ∫ κ, ∑' q, F (κ, q) ∂zoneMeasure := by
  have h : (fun κ => ∫ q, F (κ, q) ∂Measure.count) =ᵐ[zoneMeasure] fun κ => ∑' q, F (κ, q) := by
    filter_upwards [hF.prod_right_ae] with κ hκ
    rw [integral_countable hκ]
    simp [Measure.real]
  exact ⟨hF.integral_prod_left.congr h, (integral_prod _ hF).trans (integral_congr_ae h)⟩

theorem modes_memLp {T : K × (Z × Z) → ℂ}
    (hm : ∀ q, AEStronglyMeasurable (fun κ => T (κ, q)) zoneMeasure) {b : Z × Z → ℝ}
    (hb : Summable fun q => b q ^ 2) (h : ∀ᵐ κ ∂zoneMeasure, ∀ q, ‖T (κ, q)‖ ≤ b q) :
    MemLp T 2 modeMeasure := by
  have hc : MemLp b 2 Measure.count :=
    (memLp_two_iff_integrable_sq (measurable_of_countable b).aestronglyMeasurable).mpr
      (integrable_count_iff.mpr hb.norm)
  refine (hc.comp_measurePreserving (measurePreserving_snd (μ := zoneMeasure))).mono
    (modes_aestronglyMeasurable hm) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
  exact (hp p.2).trans (le_abs_self _)

/-- A closed scalar window passes to weak limits tested on measurable sets. -/
theorem ae_window_of_weak {F : ℕ → K → ℂ} {G : K → ℂ} (hG : Integrable G zoneMeasure)
    (hF : ∀ j, Integrable (F j) zoneMeasure)
    (weak : ∀ s, MeasurableSet s → Tendsto (fun j => ∫ κ in s, F j κ ∂zoneMeasure) atTop
      (𝓝 (∫ κ in s, G κ ∂zoneMeasure)))
    {lo hi : ℝ} (hb : ∀ j, ∀ᵐ κ ∂zoneMeasure, (F j κ).im = 0 ∧ lo ≤ (F j κ).re ∧ (F j κ).re ≤ hi) :
    ∀ᵐ κ ∂zoneMeasure, (G κ).im = 0 ∧ lo ≤ (G κ).re ∧ (G κ).re ≤ hi := by
  have hre (j : ℕ) (s : Set K) :
      (∫ κ in s, F j κ ∂zoneMeasure).re = ∫ κ in s, (F j κ).re ∂zoneMeasure :=
    (integral_re (hF j).integrableOn).symm
  have him (j : ℕ) (s : Set K) :
      (∫ κ in s, F j κ ∂zoneMeasure).im = ∫ κ in s, (F j κ).im ∂zoneMeasure :=
    (integral_im (hF j).integrableOn).symm
  have lre (s : Set K) (hs : MeasurableSet s) : Tendsto (fun j => ∫ κ in s, (F j κ).re ∂zoneMeasure)
      atTop (𝓝 (∫ κ in s, (G κ).re ∂zoneMeasure)) := by
    have e : (∫ κ in s, G κ ∂zoneMeasure).re = ∫ κ in s, (G κ).re ∂zoneMeasure :=
      (integral_re hG.integrableOn).symm
    rw [← e]
    exact ((Complex.continuous_re.tendsto _).comp (weak s hs)).congr fun j => hre j s
  have lim (s : Set K) (hs : MeasurableSet s) : Tendsto (fun j => ∫ κ in s, (F j κ).im ∂zoneMeasure)
      atTop (𝓝 (∫ κ in s, (G κ).im ∂zoneMeasure)) := by
    have e : (∫ κ in s, G κ ∂zoneMeasure).im = ∫ κ in s, (G κ).im ∂zoneMeasure :=
      (integral_im hG.integrableOn).symm
    rw [← e]
    exact ((Complex.continuous_im.tendsto _).comp (weak s hs)).congr fun j => him j s
  have hGre : Integrable (fun κ => (G κ).re) zoneMeasure := hG.re
  have hGim : Integrable (fun κ => (G κ).im) zoneMeasure := hG.im
  have hFre (j : ℕ) : Integrable (fun κ => (F j κ).re) zoneMeasure := (hF j).re
  have h1 : (fun κ => (G κ).im) =ᵐ[zoneMeasure] 0 := by
    refine hGim.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
    refine tendsto_nhds_unique (lim s hs) ?_
    refine tendsto_const_nhds.congr fun j => ?_
    rw [setIntegral_congr_ae hs ((hb j).mono fun κ h _ => h.1)]
    simp
  have h2 : 0 ≤ᵐ[zoneMeasure] fun κ => (G κ).re - lo := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (hGre.sub (integrable_const lo))
      fun s hs _ => ?_
    rw [integral_sub hGre.integrableOn (integrable_const lo).integrableOn]
    refine sub_nonneg.mpr (ge_of_tendsto (lre s hs) (.of_forall fun j => ?_))
    rw [← sub_nonneg, ← integral_sub (hFre j).integrableOn (integrable_const lo).integrableOn]
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae ((hb j).mono fun κ h =>
      sub_nonneg.mpr h.2.1))
  have h3 : 0 ≤ᵐ[zoneMeasure] fun κ => hi - (G κ).re := by
    refine ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const hi).sub hGre)
      fun s hs _ => ?_
    rw [integral_sub (integrable_const hi).integrableOn hGre.integrableOn]
    refine sub_nonneg.mpr (le_of_tendsto (lre s hs) (.of_forall fun j => ?_))
    rw [← sub_nonneg, ← integral_sub (integrable_const hi).integrableOn (hFre j).integrableOn]
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae ((hb j).mono fun κ h =>
      sub_nonneg.mpr h.2.2))
  filter_upwards [h1, h2, h3] with κ e1 e2 e3
  exact ⟨e1, sub_nonneg.mp e2, sub_nonneg.mp e3⟩

/-- Finite sums of matrix entries converge weakly on measurable sets. -/
private theorem tendsto_finite_test {F : ℕ → K × (Z × Z) → ℂ} {G : K × (Z × Z) → ℂ}
    (hF : ∀ j, MemLp (F j) 2 modeMeasure) (hG : MemLp G 2 modeMeasure)
    (weak : ∀ T, MemLp T 2 modeMeasure →
      Tendsto (fun j => ∫ p, T p * F j p ∂modeMeasure) atTop (𝓝 (∫ p, T p * G p ∂modeMeasure)))
    (S : Finset (Z × Z)) {w : Z × Z → K → ℂ} (hw : ∀ q, AEStronglyMeasurable (w q) zoneMeasure)
    {D : Z × Z → ℝ} (hD : ∀ q κ, ‖w q κ‖ ≤ D q) {s : Set K} (hs : MeasurableSet s) :
    Tendsto (fun j => ∫ κ in s, ∑ q ∈ S, w q κ * F j (κ, q) ∂zoneMeasure) atTop
      (𝓝 (∫ κ in s, ∑ q ∈ S, w q κ * G (κ, q) ∂zoneMeasure)) := by
  classical
  let T : K × (Z × Z) → ℂ := fun p => if p.2 ∈ S then s.indicator (w p.2) p.1 else 0
  have hT : MemLp T 2 modeMeasure := by
    refine modes_memLp (b := fun q => if q ∈ S then D q else 0) (fun q => ?_)
      (summable_of_ne_finset_zero (s := S) fun q hq => by simp [hq]) (.of_forall fun κ q => ?_)
    · by_cases hq : q ∈ S
      · simpa [T, hq] using (hw q).indicator hs
      · simpa [T, hq] using aestronglyMeasurable_const
    · by_cases hq : q ∈ S
      · simpa [T, hq] using (norm_indicator_le_norm_self _ _).trans (hD q κ)
      · simp [T, hq]
  have h {H : K × (Z × Z) → ℂ} (hH : MemLp H 2 modeMeasure) :
      ∫ p, T p * H p ∂modeMeasure = ∫ κ in s, ∑ q ∈ S, w q κ * H (κ, q) ∂zoneMeasure := by
    rw [(integral_modes (F := fun p => T p * H p) (hT.integrable_mul hH)).2,
      ← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun κ => ?_)
    change ∑' q, T (κ, q) * H (κ, q) = _
    rw [tsum_eq_sum (s := S) fun q hq => by simp [T, hq]]
    by_cases hκ : κ ∈ s
    · simp +contextual [T, hκ]
    · simp [T, hκ]
  have := weak T hT
  rw [h hG] at this
  exact this.congr fun j => h (hF j)

/-- Extension by zero of coefficients on a finite set of modes. -/
private def extend (S : Finset Z) (c : S → ℂ) (a : Z) : ℂ := if h : a ∈ S then c ⟨a, h⟩ else 0

private theorem occupationBoundOn_congr {M : Z → Z → ℂ} {S : Finset Z} {c d : Z → ℂ}
    (h : ∀ a ∈ S, c a = d a) : OccupationBoundOn M S c ↔ OccupationBoundOn M S d := by
  have hq : fourierQuadratic M S c = fourierQuadratic M S d :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [h a ha, h b hb]
  have hn : ∑ a ∈ S, ‖c a‖ ^ 2 = ∑ a ∈ S, ‖d a‖ ^ 2 :=
    Finset.sum_congr rfl fun a ha => by rw [h a ha]
  simp only [OccupationBoundOn, hq, hn]

private theorem isClosed_occupationBoundOn (M : Z → Z → ℂ) (S : Finset Z) :
    IsClosed {c : S → ℂ | OccupationBoundOn M S (extend S c)} := by
  have hc (a : Z) : Continuous fun c : S → ℂ => extend S c a := by
    by_cases h : a ∈ S
    · simp only [extend, h, dite_true]; exact continuous_apply _
    · simp only [extend, h, dite_false]; exact continuous_const
  have hq : Continuous fun c : S → ℂ => fourierQuadratic M S (extend S c) := by
    unfold fourierQuadratic
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
    exact ((Complex.continuous_conj.comp (hc a)).mul (hc b)).mul continuous_const
  have hn : Continuous fun c : S → ℂ => 2 * ∑ a ∈ S, ‖extend S c a‖ ^ 2 :=
    continuous_const.mul (continuous_finsetSum _ fun a _ => ((hc a).norm.pow 2))
  have hset : {c : S → ℂ | OccupationBoundOn M S (extend S c)} =
      ({c | (fourierQuadratic M S (extend S c)).im = 0} ∩
        {c | 0 ≤ (fourierQuadratic M S (extend S c)).re}) ∩
        {c | (fourierQuadratic M S (extend S c)).re ≤ 2 * ∑ a ∈ S, ‖extend S c a‖ ^ 2} := by
    ext c
    simp only [OccupationBoundOn, mem_ofPred_eq, mem_inter_iff, and_assoc]
  rw [hset]
  exact ((isClosed_eq (Complex.continuous_im.comp hq) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hq))).inter
      (isClosed_le (Complex.continuous_re.comp hq) hn)

/-- The matrix `Γ` with `Sκ Γ(κ) Sκ = G(κ)`. -/
def unweighted (L : Lattice) (G : K × (Z × Z) → ℂ) : FourierField := fun a b κ =>
  (symbol L κ a * symbol L κ b : ℂ)⁻¹ * G (κ, (a, b))

private theorem symbol_ne_zero (L : Lattice) (κ : K) (a : Z) : (symbol L κ a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (symbol_pos L κ a).ne'

theorem weighted_unweighted (L : Lattice) (G : K × (Z × Z) → ℂ) :
    weighted L (unweighted L G) = G := by
  funext p
  exact mul_inv_cancel_left₀ (mul_ne_zero (symbol_ne_zero L _ _) (symbol_ne_zero L _ _)) _

theorem unweighted_weighted (L : Lattice) (M : FourierField) : unweighted L (weighted L M) = M := by
  funext a b κ
  exact inv_mul_cancel_left₀ (mul_ne_zero (symbol_ne_zero L _ _) (symbol_ne_zero L _ _)) _

theorem continuous_symbol (L : Lattice) (a : Z) : Continuous fun κ : K => symbol L κ a := by
  unfold symbol Lattice.kin Lattice.momentum
  fun_prop

private theorem weight_inv (L : Lattice) (a b : Z) :
    AEStronglyMeasurable (fun κ => (symbol L κ a * symbol L κ b : ℂ)⁻¹) zoneMeasure ∧
      ∀ κ, ‖(symbol L κ a * symbol L κ b : ℂ)⁻¹‖ ≤ 1 := by
  refine ⟨(((Complex.continuous_ofReal.comp (continuous_symbol L a)).mul
    (Complex.continuous_ofReal.comp (continuous_symbol L b))).inv₀ fun κ =>
      mul_ne_zero (symbol_ne_zero L _ _) (symbol_ne_zero L _ _)).aestronglyMeasurable, fun κ => ?_⟩
  rw [norm_inv, norm_mul, Complex.norm_real, Complex.norm_real]
  refine inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ?_ ?_) <;>
    exact (one_le_symbol L κ _).trans (le_abs_self _)

/-- Sections of a square integrable matrix field are integrable. -/
private theorem section_integrable {G : K × (Z × Z) → ℂ} (hG : MemLp G 2 modeMeasure)
    (q : Z × Z) : Integrable (fun κ => G (κ, q)) zoneMeasure := by
  classical
  let T : K × (Z × Z) → ℂ := fun p => if p.2 = q then 1 else 0
  have hT : MemLp T 2 modeMeasure := modes_memLp (b := fun r => if r = q then 1 else 0)
    (fun r => aestronglyMeasurable_const (b := if r = q then 1 else 0))
    (summable_of_ne_finset_zero (s := {q}) fun r hr => by simp_all)
    (.of_forall fun κ r => by by_cases h : r = q <;> simp [T, h])
  refine (integral_modes (F := fun p => T p * G p) (hT.integrable_mul hG)).1.congr
    (.of_forall fun κ => ?_)
  change ∑' r, T (κ, r) * G (κ, r) = _
  rw [tsum_eq_single q fun r hr => by simp [T, hr]]
  simp [T]

private theorem quadratic_eq (L : Lattice) (G : K × (Z × Z) → ℂ) (S : Finset Z) (c : Z → ℂ)
    (κ : K) : fourierQuadratic (fun a b => unweighted L G a b κ) S c = ∑ q ∈ S ×ˢ S,
      conj (c q.1) * c q.2 * (symbol L κ q.1 * symbol L κ q.2 : ℂ)⁻¹ * G (κ, q) := by
  rw [fourierQuadratic, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    rw [unweighted, mul_assoc, mul_assoc, mul_assoc]

section limit

variable {L : Lattice} {γ : ℕ → K → DensityMatrix} {G : K × (Z × Z) → ℂ}
  (hF : ∀ j, MemLp (weighted L (occupationField (γ j))) 2 modeMeasure)
  (hG : MemLp G 2 modeMeasure)
  (weak : ∀ T, MemLp T 2 modeMeasure →
    Tendsto (fun j => ∫ p, T p * weighted L (occupationField (γ j)) p ∂modeMeasure) atTop
      (𝓝 (∫ p, T p * G p ∂modeMeasure)))

include hF hG weak

/-- Closed scalar conditions on finite sums of matrix entries pass to the limit. -/
private theorem limit_window (S : Finset (Z × Z)) {w : Z × Z → K → ℂ}
    (hw : ∀ q, AEStronglyMeasurable (w q) zoneMeasure) {D : Z × Z → ℝ} (hD : ∀ q κ, ‖w q κ‖ ≤ D q)
    {lo hi : ℝ} (hb : ∀ j, ∀ᵐ κ ∂zoneMeasure,
      (∑ q ∈ S, w q κ * weighted L (occupationField (γ j)) (κ, q)).im = 0 ∧
      lo ≤ (∑ q ∈ S, w q κ * weighted L (occupationField (γ j)) (κ, q)).re ∧
      (∑ q ∈ S, w q κ * weighted L (occupationField (γ j)) (κ, q)).re ≤ hi) :
    ∀ᵐ κ ∂zoneMeasure, (∑ q ∈ S, w q κ * G (κ, q)).im = 0 ∧
      lo ≤ (∑ q ∈ S, w q κ * G (κ, q)).re ∧ (∑ q ∈ S, w q κ * G (κ, q)).re ≤ hi := by
  have hi {H : K × (Z × Z) → ℂ} (hH : MemLp H 2 modeMeasure) :
      Integrable (fun κ => ∑ q ∈ S, w q κ * H (κ, q)) zoneMeasure :=
    integrable_finsetSum _ fun q _ =>
      (section_integrable hH q).bdd_mul (hw q) (.of_forall fun κ => hD q κ)
  exact ae_window_of_weak (hi hG) (fun j => hi (hF j))
    (fun s hs => tendsto_finite_test hF hG weak S hw hD hs) hb

/-- Almost every limit fibre is positive with cap two on every finite set of modes. -/
private theorem limit_occupation_bound : ∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (c : Z → ℂ),
    OccupationBoundOn (fun a b => unweighted L G a b κ) S c := by
  have hfix (S : Finset Z) (c : Z → ℂ) :
      ∀ᵐ κ ∂zoneMeasure, OccupationBoundOn (fun a b => unweighted L G a b κ) S c := by
    have hD (q : Z × Z) (κ : K) : ‖conj (c q.1) * c q.2 *
        (symbol L κ q.1 * symbol L κ q.2 : ℂ)⁻¹‖ ≤ ‖c q.1‖ * ‖c q.2‖ := by
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_of_le_one_right (by positivity) ((weight_inv L q.1 q.2).2 κ)
    have h := limit_window hF hG weak (S ×ˢ S) (fun q => (weight_inv L q.1 q.2).1.const_mul _) hD
      (lo := 0) (hi := 2 * ∑ a ∈ S, ‖c a‖ ^ 2) fun j => .of_forall fun κ => by
        rw [← quadratic_eq, unweighted_weighted]
        exact occupationBoundOn_fourierEntry (γ j κ) S c
    refine h.mono fun κ h => ?_
    rwa [← quadratic_eq] at h
  have hD (S : Finset Z) : ∃ u : ℕ → (S → ℂ), DenseRange u := TopologicalSpace.exists_dense_seq _
  choose D hD using hD
  have hall : ∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (m : ℕ),
      OccupationBoundOn (fun a b => unweighted L G a b κ) S (extend S (D S m)) := by
    rw [ae_all_iff]; intro S
    rw [ae_all_iff]; intro m
    exact hfix S _
  filter_upwards [hall] with κ hκ S c
  have h := (hD S).induction_on (p := fun c' => OccupationBoundOn (fun a b => unweighted L G a b κ) S
    (extend S c')) (fun a : S => c a) (isClosed_occupationBoundOn _ S) (hκ S)
  refine (occupationBoundOn_congr fun a ha => ?_).mp h
  simp [extend, ha]

/-- The bound for `Tr (Sκ γ Sκ)` passes to almost every limit fibre. -/
private theorem limit_moment {C : ℝ} (hC : ∀ j, ∀ᵐ κ ∂zoneMeasure,
      Summable (fun a => symbol L κ a ^ 2 * (γ j κ).modeOccupation a) ∧
      (∑' a, symbol L κ a ^ 2 * (γ j κ).modeOccupation a) ≤ C) :
    ∀ᵐ κ ∂zoneMeasure, Summable (fun a => symbol L κ a ^ 2 * (unweighted L G a a κ).re) ∧
      (∑' a, symbol L κ a ^ 2 * (unweighted L G a a κ).re) ≤ C := by
  classical
  have hsum (H : K × (Z × Z) → ℂ) (S : Finset Z) (κ : K) :
      ∑ q ∈ S.image fun a => (a, a), (1 : ℂ) * H (κ, q) = ∑ a ∈ S, H (κ, (a, a)) := by
    rw [Finset.sum_image fun a _ b _ h => congrArg Prod.fst h]
    simp
  have hdiag (H : K × (Z × Z) → ℂ) (κ : K) (a : Z) :
      (H (κ, (a, a))).re = symbol L κ a ^ 2 * (unweighted L H a a κ).re := by
    conv_lhs => rw [← weighted_unweighted L H]
    simp [weighted, sq, ← Complex.ofReal_mul]
  have hall : ∀ᵐ κ ∂zoneMeasure, ∀ S : Finset Z, ∑ a ∈ S, (G (κ, (a, a))).re ≤ C := by
    rw [ae_all_iff]; intro S
    have h := limit_window hF hG weak (S.image fun a => (a, a)) (w := fun _ _ => 1)
      (fun _ => aestronglyMeasurable_const) (D := fun _ => 1) (fun _ _ => by simp)
      (lo := 0) (hi := C) fun j => (hC j).mono fun κ hκ => by
        have hterm (a : Z) : weighted L (occupationField (γ j)) (κ, (a, a)) =
            ((symbol L κ a ^ 2 * (γ j κ).modeOccupation a : ℝ) : ℂ) := by
          have : fourierEntry (γ j κ) a a = (γ j κ).modeOccupation a :=
            Complex.ext (fourierEntry_diag _ a) ((γ j κ).operator_quadratic_im_zero _)
          simp only [weighted, occupationField, this]
          push_cast
          ring
        have h0 (a : Z) : 0 ≤ symbol L κ a ^ 2 * (γ j κ).modeOccupation a :=
          mul_nonneg (sq_nonneg _) ((γ j κ).modeOccupation_nonneg a)
        simp only [hsum, hterm, ← Complex.ofReal_sum, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨trivial, Finset.sum_nonneg fun a _ => h0 a,
          (hκ.1.sum_le_tsum S fun a _ => h0 a).trans hκ.2⟩
    refine h.mono fun κ hκ => ?_
    have := hκ.2.2
    rwa [hsum, Complex.re_sum] at this
  filter_upwards [hall, limit_occupation_bound hF hG weak] with κ hκ hM
  have h0 (a : Z) : 0 ≤ symbol L κ a ^ 2 * (unweighted L G a a κ).re :=
    mul_nonneg (sq_nonneg _) (fourierField_diag_nonneg hM a)
  simp only [hdiag] at hκ
  have hs := summable_of_sum_le h0 hκ
  exact ⟨hs, hs.tsum_le_of_sum_le hκ⟩

end limit

/-- **Weak limit of weighted occupation fields.** If `Tr (Sκ γⱼ(κ) Sκ) ≤ C` in almost every
fibre, then along a subsequence `Sκ γⱼ Sκ` converges weakly in `L²` of the zone with values in the
Hilbert–Schmidt operators. In almost every fibre the limit has the form `Sκ Γ Sκ`, where `Γ` is
positive with cap two and `Tr (Sκ Γ Sκ) ≤ C`. -/
theorem weighted_occupation_limit (L : Lattice) (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (occupationField (γ j) a b) zoneMeasure) {C : ℝ}
    (hC : ∀ j, ∀ᵐ κ ∂zoneMeasure,
      Summable (fun a => symbol L κ a ^ 2 * (γ j κ).modeOccupation a) ∧
      (∑' a, symbol L κ a ^ 2 * (γ j κ).modeOccupation a) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : FourierField,
      (∀ a b, AEStronglyMeasurable (Γ a b) zoneMeasure) ∧
      (∀ᵐ κ ∂zoneMeasure, (∀ (S : Finset Z) (c : Z → ℂ), OccupationBoundOn (fun a b => Γ a b κ) S c) ∧
        Summable (fun a => symbol L κ a ^ 2 * (Γ a a κ).re) ∧
        (∑' a, symbol L κ a ^ 2 * (Γ a a κ).re) ≤ C) ∧
      MemLp (weighted L Γ) 2 modeMeasure ∧
      ∀ T : K × (Z × Z) → ℂ, MemLp T 2 modeMeasure →
        Tendsto (fun j => ∫ p, T p * weighted L (occupationField (γ (φ j))) p ∂modeMeasure) atTop
          (𝓝 (∫ p, T p * weighted L Γ p ∂modeMeasure)) := by
  have hF (j : ℕ) := weighted_memLp L (hmeas j) (C := C) ((hC j).mono fun κ h =>
    ⟨occupationBoundOn_fourierEntry (γ j κ), by simpa only [occupationField, fourierEntry_diag] using h⟩)
  obtain ⟨φ, hφ, G, hGm, hG, weak⟩ :=
    l2_weak_subseq (fun j => (hF j).1) ENNReal.ofReal_ne_top fun j => (hF j).2
  have hF' (j : ℕ) := (hF (φ j)).1
  refine ⟨φ, hφ, unweighted L G, fun a b => (weight_inv L a b).1.mul
    (hGm.comp_measurable measurable_prodMk_right).aestronglyMeasurable, ?_, ?_, ?_⟩
  · filter_upwards [limit_occupation_bound hF' hG weak, limit_moment hF' hG weak fun j => hC (φ j)]
      with κ h1 h2 using ⟨h1, h2⟩
  · rwa [weighted_unweighted]
  · rwa [weighted_unweighted]

end ThermalCrystals.Ground
