import ThermalCrystals.Ground.FourierCompression
import ThermalCrystals.Ground.WeakExtraction

/-!
# Weak limits of occupation fields in the Fourier matrix

Extract a cap-two occupation field
by finite Fourier compressions, and identify its density with the kinetic tail bound.

For a sequence of fibre occupation fields `γ j : (Fin 3 → ℝ) → DensityMatrix` with measurable
Fourier matrix entries:

* `occupation_field_limit`: one subsequence along which every Fourier matrix entry converges
  weakly in `L²` of the zone to a limit field `Γ a b`.
* `occupation_limit_psd`: almost every limit fibre matrix is Hermitian positive semidefinite
  with cap two on every finite Fourier compression.
* `occupation_limit_trace`, `occupation_limit_kinetic`: the integrated retained trace and
  kinetic energy of the limit are bounded by the uniform bounds along the sequence.
* `occupation_limit_density`: every bounded density test of the sequence is reproduced by
  the limit up to the compression error `‖f‖ (t N + T/(k₀ t))`.
-/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate

noncomputable section
namespace ThermalCrystals.Ground
open OperatorLayerMajorization

local instance limitOperatorNormedGroup : NormedAddCommGroup
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedAddCommGroup
local instance limitOperatorNormedSpace : NormedSpace ℂ
    (Lp ℂ 2 μcell →L[ℂ] Lp ℂ 2 μcell) := ContinuousLinearMap.toNormedSpace

local notation "Z" => Fin 3 → ℤ
local notation "K" => Fin 3 → ℝ

/-- Fourier matrix fields: one complex function on the zone for each pair of modes. -/
abbrev FourierField := Z → Z → K → ℂ

/-- One subsequence makes every Fourier matrix entry of the occupation fields converge weakly
in `L²` of the zone. -/
theorem occupation_field_limit (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Γ : FourierField,
      (∀ a b, MemLp (Γ a b) 2 zoneMeasure) ∧
      ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
        Tendsto (fun j => ∫ κ, fourierEntry (γ (φ j) κ) a b * ψ κ ∂zoneMeasure) atTop
          (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)) := by
  let F : Z × Z → ℕ → K → ℂ := fun p j κ => conj (fourierEntry (γ j κ) p.1 p.2)
  have hF (p : Z × Z) (j : ℕ) : AEStronglyMeasurable (F p j) (volume.restrict BZ) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (hmeas j p.1 p.2)
  have hb (p : Z × Z) (j : ℕ) (κ : K) : ‖F p j κ‖ ≤ 2 := by
    simpa [F] using norm_fourierEntry_le (γ j κ) p.1 p.2
  obtain ⟨φ, hφ, G, hG, hlim⟩ := zone_common_weak_subseq F hF (fun _ => 2) hb
  refine ⟨φ, hφ, fun a b κ => conj (G (a, b) κ), fun a b => ?_, fun a b ψ hψ => ?_⟩
  · have h := hG (a, b)
    exact h.of_le (Complex.continuous_conj.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (.of_forall fun κ => by simp)
  · simpa [F, zoneMeasure] using hlim (a, b) ψ hψ

/-- The quadratic form of a Fourier matrix on a finite set of modes. -/
def fourierQuadratic (M : Z → Z → ℂ) (S : Finset Z) (c : Z → ℂ) : ℂ :=
  ∑ a ∈ S, ∑ b ∈ S, conj (c a) * c b * M a b

/-- Hermitian, positive semidefinite, and bounded by two on the modes in `S`. -/
def CapTwoOn (M : Z → Z → ℂ) (S : Finset Z) (c : Z → ℂ) : Prop :=
  (fourierQuadratic M S c).im = 0 ∧ 0 ≤ (fourierQuadratic M S c).re ∧
    (fourierQuadratic M S c).re ≤ 2 * ∑ a ∈ S, ‖c a‖ ^ 2

theorem capTwoOn_fourierEntry (γ : DensityMatrix) (S : Finset Z) (c : Z → ℂ) :
    CapTwoOn (fourierEntry γ) S c := by
  have h := fourierEntry_quadratic γ S c
  unfold CapTwoOn fourierQuadratic
  rw [h, ← norm_sq_fourier_combination S c]
  exact ⟨γ.operator_quadratic_im_zero _, γ.operator_pauli _⟩

private theorem integrable_of_memLp_two {f : K → ℂ} (hf : MemLp f 2 zoneMeasure) :
    Integrable f zoneMeasure := hf.integrable one_le_two

private theorem memLp_indicator_one {s : Set K} (hs : MeasurableSet s) :
    MemLp (s.indicator fun _ => (1 : ℂ)) 2 zoneMeasure :=
  (memLp_const (1 : ℂ)).indicator hs.nullMeasurableSet

private theorem integral_mul_indicator {f : K → ℂ} {s : Set K} (hs : MeasurableSet s) :
    ∫ κ, f κ * s.indicator (fun _ => (1 : ℂ)) κ ∂zoneMeasure = ∫ κ in s, f κ ∂zoneMeasure := by
  rw [← integral_indicator hs]
  congr 1
  funext κ
  by_cases h : κ ∈ s <;> simp [h]

private theorem integrable_entry {γ : K → DensityMatrix} {a b : Z}
    (h : AEStronglyMeasurable (fun κ => fourierEntry (γ κ) a b) zoneMeasure) :
    Integrable (fun κ => fourierEntry (γ κ) a b) zoneMeasure :=
  Integrable.of_bound h 2 (.of_forall fun _ => norm_fourierEntry_le _ _ _)

/-- A closed scalar window passes to weak limits tested on measurable sets. -/
theorem ae_window_of_weak {F : ℕ → K → ℂ} {G : K → ℂ} (hG : Integrable G zoneMeasure)
    (hF : ∀ j, Integrable (F j) zoneMeasure)
    (weak : ∀ s, MeasurableSet s → Tendsto (fun j => ∫ κ in s, F j κ ∂zoneMeasure) atTop
      (𝓝 (∫ κ in s, G κ ∂zoneMeasure)))
    {lo hi : ℝ} (hb : ∀ j, ∀ᵐ κ ∂zoneMeasure, (F j κ).im = 0 ∧ lo ≤ (F j κ).re ∧ (F j κ).re ≤ hi) :
    ∀ᵐ κ ∂zoneMeasure, (G κ).im = 0 ∧ lo ≤ (G κ).re ∧ (G κ).re ≤ hi := by
  have hre (j : ℕ) (s : Set K) : (∫ κ in s, F j κ ∂zoneMeasure).re = ∫ κ in s, (F j κ).re ∂zoneMeasure :=
    (integral_re (hF j).integrableOn).symm
  have him (j : ℕ) (s : Set K) : (∫ κ in s, F j κ ∂zoneMeasure).im = ∫ κ in s, (F j κ).im ∂zoneMeasure :=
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

/-- The quadratic form of the limit field on a fixed finite set and coefficient vector. -/
private theorem limit_capTwo_fixed (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    (S : Finset Z) (c : Z → ℂ) :
    ∀ᵐ κ ∂zoneMeasure, CapTwoOn (fun a b => Γ a b κ) S c := by
  have hGi (a b : Z) := integrable_of_memLp_two (hΓ a b)
  have hFi (j : ℕ) (a b : Z) := integrable_entry (hmeas j a b)
  have hG : Integrable (fun κ => fourierQuadratic (fun a b => Γ a b κ) S c) zoneMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hGi a b).const_mul _
  have hF (j : ℕ) : Integrable (fun κ => fourierQuadratic (fourierEntry (γ j κ)) S c)
      zoneMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hFi j a b).const_mul _
  refine ae_window_of_weak hG hF (fun s hs => ?_)
    (fun j => .of_forall fun κ => capTwoOn_fourierEntry (γ j κ) S c)
  have hsum (f : Z → Z → K → ℂ) (hf : ∀ a b, Integrable (f a b) zoneMeasure) :
      ∫ κ in s, ∑ a ∈ S, ∑ b ∈ S, conj (c a) * c b * f a b κ ∂zoneMeasure =
        ∑ a ∈ S, ∑ b ∈ S, conj (c a) * c b *
          ∫ κ, f a b κ * s.indicator (fun _ => (1 : ℂ)) κ ∂zoneMeasure := by
    rw [integral_finsetSum _ fun a _ => (integrable_finsetSum _ fun b _ =>
      (hf a b).const_mul _).integrableOn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => ((hf a b).const_mul _).integrableOn]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_mul_indicator hs, integral_const_mul]
  simp only [fourierQuadratic]
  rw [hsum Γ hGi]
  simp only [hsum (fun a b κ => fourierEntry (γ _ κ) a b) (hFi _)]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  exact (weak a b _ (memLp_indicator_one hs)).const_mul _

/-- Extension by zero of coefficients on a finite set of modes. -/
private def extend (S : Finset Z) (c : S → ℂ) (a : Z) : ℂ := if h : a ∈ S then c ⟨a, h⟩ else 0

private theorem capTwoOn_congr {M : Z → Z → ℂ} {S : Finset Z} {c d : Z → ℂ}
    (h : ∀ a ∈ S, c a = d a) : CapTwoOn M S c ↔ CapTwoOn M S d := by
  have hq : fourierQuadratic M S c = fourierQuadratic M S d :=
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by rw [h a ha, h b hb]
  have hn : ∑ a ∈ S, ‖c a‖ ^ 2 = ∑ a ∈ S, ‖d a‖ ^ 2 :=
    Finset.sum_congr rfl fun a ha => by rw [h a ha]
  simp only [CapTwoOn, hq, hn]

private theorem isClosed_capTwoOn (M : Z → Z → ℂ) (S : Finset Z) :
    IsClosed {c : S → ℂ | CapTwoOn M S (extend S c)} := by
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
  have hset : {c : S → ℂ | CapTwoOn M S (extend S c)} =
      ({c | (fourierQuadratic M S (extend S c)).im = 0} ∩
        {c | 0 ≤ (fourierQuadratic M S (extend S c)).re}) ∩
        {c | (fourierQuadratic M S (extend S c)).re ≤ 2 * ∑ a ∈ S, ‖extend S c a‖ ^ 2} := by
    ext c
    simp only [CapTwoOn, mem_setOf_eq, mem_inter_iff, and_assoc]
  rw [hset]
  exact ((isClosed_eq (Complex.continuous_im.comp hq) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hq))).inter
      (isClosed_le (Complex.continuous_re.comp hq) hn)

/-- Almost every limit fibre is Hermitian positive semidefinite with cap two on every finite
Fourier compression, for all coefficient vectors at once. -/
theorem occupation_limit_psd (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure))) :
    ∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (c : Z → ℂ), CapTwoOn (fun a b => Γ a b κ) S c := by
  have hD (S : Finset Z) : ∃ u : ℕ → (S → ℂ), DenseRange u := TopologicalSpace.exists_dense_seq _
  choose D hD using hD
  have hall : ∀ᵐ κ ∂zoneMeasure, ∀ (S : Finset Z) (m : ℕ),
      CapTwoOn (fun a b => Γ a b κ) S (extend S (D S m)) := by
    rw [ae_all_iff]; intro S
    rw [ae_all_iff]; intro m
    exact limit_capTwo_fixed γ hmeas hΓ weak S _
  filter_upwards [hall] with κ hκ S c
  have h := (hD S).induction_on (p := fun c' => CapTwoOn (fun a b => Γ a b κ) S (extend S c'))
    (fun a : S => c a) (isClosed_capTwoOn _ S) (hκ S)
  refine (capTwoOn_congr fun a ha => ?_).mp h
  simp [extend, ha]

/-- Integrals of finite Fourier matrix sums, written with the weak-limit test `1`. -/
private theorem integral_double_sum (S : Finset Z) (w : Z → Z → ℂ) (f : Z → Z → K → ℂ)
    (hf : ∀ a b, Integrable (f a b) zoneMeasure) :
    ∫ κ, ∑ a ∈ S, ∑ b ∈ S, w a b * f a b κ ∂zoneMeasure =
      ∑ a ∈ S, ∑ b ∈ S, w a b * ∫ κ, f a b κ * (fun _ => (1 : ℂ)) κ ∂zoneMeasure := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hf a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hf a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_one, integral_const_mul]

private theorem tendsto_double_sum (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    (S : Finset Z) (w : Z → Z → ℂ) :
    Tendsto (fun j => ∫ κ, ∑ a ∈ S, ∑ b ∈ S, w a b * fourierEntry (γ j κ) b a ∂zoneMeasure)
      atTop (𝓝 (∫ κ, ∑ a ∈ S, ∑ b ∈ S, w a b * Γ b a κ ∂zoneMeasure)) := by
  rw [integral_double_sum S w (fun a b => Γ b a) fun a b => integrable_of_memLp_two (hΓ b a)]
  simp only [integral_double_sum S w (fun a b κ => fourierEntry (γ _ κ) b a)
    fun a b => integrable_entry (hmeas _ b a)]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (weak b a _ (memLp_const 1)).const_mul _

/-- The integrated retained trace of the limit field is bounded by the uniform trace bound. -/
theorem occupation_limit_trace (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    {N : ℝ} (htr : ∀ j, Integrable (fun κ => (γ j κ).trace) zoneMeasure ∧
      ∫ κ, (γ j κ).trace ∂zoneMeasure ≤ N) (S : Finset Z) :
    ∫ κ, ∑ a ∈ S, (Γ a a κ).re ∂zoneMeasure ≤ N := by
  classical
  let w : Z → Z → ℂ := fun a b => if a = b then 1 else 0
  have hdiag (M : Z → Z → ℂ) : (∑ a ∈ S, ∑ b ∈ S, w a b * M b a).re = ∑ a ∈ S, (M a a).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [w, Finset.sum_ite_eq, ha]
  have hlim := (Complex.continuous_re.tendsto _).comp (tendsto_double_sum γ hmeas hΓ weak S w)
  have hre (F : K → ℂ) (hF : Integrable F zoneMeasure) :
      (∫ κ, F κ ∂zoneMeasure).re = ∫ κ, (F κ).re ∂zoneMeasure := (integral_re hF).symm
  have hiΓ : Integrable (fun κ => ∑ a ∈ S, ∑ b ∈ S, w a b * Γ b a κ) zoneMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_of_memLp_two (hΓ b a)).const_mul _
  have hiF (j : ℕ) : Integrable (fun κ => ∑ a ∈ S, ∑ b ∈ S, w a b * fourierEntry (γ j κ) b a)
      zoneMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_entry (hmeas j b a)).const_mul _
  simp only [Function.comp_def, hre _ hiΓ, hre _ (hiF _), hdiag] at hlim
  refine le_of_tendsto' hlim fun j => ?_
  refine (integral_mono_of_nonneg (.of_forall fun κ => Finset.sum_nonneg fun a _ => ?_)
    (htr j).1 (.of_forall fun κ => ?_)).trans (htr j).2
  · rw [fourierEntry_diag]; exact (γ j κ).modeOccupation_nonneg a
  · simp only [fourierEntry_diag]
    linarith [omittedMass_nonneg (γ j κ) S, show omittedMass (γ j κ) S =
      (γ j κ).trace - ∑ a ∈ S, (γ j κ).modeOccupation a from rfl]

/-- Every bounded density test of the sequence is reproduced by the limit field up to the
Fourier compression error. -/
theorem occupation_limit_density (L : Lattice) (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    {N T : ℝ} (htr : ∀ j, Integrable (fun κ => (γ j κ).trace) zoneMeasure ∧
      ∫ κ, (γ j κ).trace ∂zoneMeasure ≤ N)
    (hfin : ∀ j, ∀ᵐ κ ∂zoneMeasure, (γ j κ).FiniteKinetic L κ)
    (hkin : ∀ j, Integrable (fun κ => ((γ j κ).kineticENN L κ).toReal) zoneMeasure ∧
      ∫ κ, ((γ j κ).kineticENN L κ).toReal ∂zoneMeasure ≤ T)
    (f : Lp ℂ ∞ μcell) {D : ℂ}
    (hpair : ∀ j, Integrable (fun κ => (γ j κ).traceFunctional (DensityMatrix.multiplication f))
      zoneMeasure ∧ ∫ κ, (γ j κ).traceFunctional (DensityMatrix.multiplication f) ∂zoneMeasure = D)
    (S : Finset Z) {k₀ : ℝ} (hk₀ : 0 < k₀) (hS : ∀ᵐ κ ∂zoneMeasure, ∀ a ∉ S, k₀ ≤ L.kin κ a)
    {t : ℝ} (ht : 0 < t) :
    ‖D - ∫ κ, ∑ a ∈ S, ∑ b ∈ S, inner ℂ (fourierVector a)
        (DensityMatrix.multiplication f (fourierVector b)) * Γ b a κ ∂zoneMeasure‖ ≤
      ‖f‖ * (t * N + T / (k₀ * t)) := by
  set B := DensityMatrix.multiplication f
  let w : Z → Z → ℂ := fun a b => inner ℂ (fourierVector a) (B (fourierVector b))
  have hlim := tendsto_double_sum γ hmeas hΓ weak S w
  refine le_of_tendsto ((continuous_const.sub continuous_id).norm.tendsto _ |>.comp hlim)
    (.of_forall fun j => ?_)
  simp only [Function.comp_def]
  have hiF : Integrable (fun κ => ∑ a ∈ S, ∑ b ∈ S, w a b * fourierEntry (γ j κ) b a)
      zoneMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (integrable_entry (hmeas j b a)).const_mul _
  have hbound : Integrable (fun κ => ‖f‖ * (t * (γ j κ).trace +
      ((γ j κ).kineticENN L κ).toReal / (k₀ * t))) zoneMeasure :=
    (((htr j).1.const_mul t).add ((hkin j).1.div_const _)).const_mul _
  have hpt : ∀ᵐ κ ∂zoneMeasure, ‖(γ j κ).traceFunctional B -
      ∑ a ∈ S, ∑ b ∈ S, w a b * fourierEntry (γ j κ) b a‖ ≤
      ‖f‖ * (t * (γ j κ).trace + ((γ j κ).kineticENN L κ).toReal / (k₀ * t)) := by
    filter_upwards [hfin j, hS] with κ hT hκ
    have h1 := traceFunctional_compress_error (γ j κ) S B ht
    rw [traceFunctional_compress] at h1
    have h2 := omitted_mass_le_kinetic (γ j κ) L κ hT S hk₀ hκ
    have hB : ‖B‖ ≤ ‖f‖ := DensityMatrix.multiplication_norm_le f
    have htr0 : 0 ≤ (γ j κ).trace := tsum_nonneg (γ j κ).occ_nonneg
    have hom : omittedMass (γ j κ) S / t ≤ ((γ j κ).kineticENN L κ).toReal / (k₀ * t) := by
      rw [div_le_div_iff₀ ht (by positivity)]
      have := (le_div_iff₀ hk₀).mp h2
      change omittedMass (γ j κ) S * k₀ ≤ ((γ j κ).kineticENN L κ).toReal at this
      nlinarith
    refine h1.trans ?_
    calc ‖B‖ * (t * (γ j κ).trace + omittedMass (γ j κ) S / t) ≤
        ‖f‖ * (t * (γ j κ).trace + omittedMass (γ j κ) S / t) := by
          gcongr
          exact add_nonneg (by positivity) (div_nonneg (omittedMass_nonneg _ _) ht.le)
      _ ≤ _ := by gcongr
  change ‖D - ∫ κ, ∑ a ∈ S, ∑ b ∈ S, w a b * fourierEntry (γ j κ) b a ∂zoneMeasure‖ ≤ _
  rw [← (hpair j).2, ← integral_sub (hpair j).1 hiF]
  refine (norm_integral_le_of_norm_le hbound hpt).trans ?_
  rw [integral_const_mul, integral_add ((htr j).1.const_mul t) ((hkin j).1.div_const _),
    integral_const_mul, integral_div]
  gcongr
  · exact (htr j).2
  · exact (hkin j).2

/-- The kinetic symbol of a fixed Fourier mode is bounded on the zone. -/
theorem memLp_kin (L : Lattice) (a : Z) :
    MemLp (fun κ => (L.kin κ a : ℂ)) 2 zoneMeasure := by
  have hc : Continuous fun κ : K => L.kin κ a := by
    unfold Lattice.kin Lattice.momentum
    fun_prop
  have hK : IsCompact (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hBZ : BZ ⊆ Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1 :=
    Set.pi_mono fun _ _ => Ico_subset_Icc_self
  refine (memLp_top_of_bound (Complex.continuous_ofReal.comp hc).aestronglyMeasurable C ?_).mono_exponent
    le_top
  filter_upwards [ae_restrict_mem measurableSet_BZ] with κ hκ
  simpa using hC κ (hBZ hκ)

/-- The integrated retained kinetic energy of the limit field is bounded by the uniform
kinetic bound. -/
theorem occupation_limit_kinetic (L : Lattice) (γ : ℕ → K → DensityMatrix)
    (hmeas : ∀ j a b, AEStronglyMeasurable (fun κ => fourierEntry (γ j κ) a b) zoneMeasure)
    {Γ : FourierField} (hΓ : ∀ a b, MemLp (Γ a b) 2 zoneMeasure)
    (weak : ∀ a b (ψ : K → ℂ), MemLp ψ 2 zoneMeasure →
      Tendsto (fun j => ∫ κ, fourierEntry (γ j κ) a b * ψ κ ∂zoneMeasure) atTop
        (𝓝 (∫ κ, Γ a b κ * ψ κ ∂zoneMeasure)))
    {T : ℝ} (hfin : ∀ j, ∀ᵐ κ ∂zoneMeasure, (γ j κ).FiniteKinetic L κ)
    (hkin : ∀ j, Integrable (fun κ => ((γ j κ).kineticENN L κ).toReal) zoneMeasure ∧
      ∫ κ, ((γ j κ).kineticENN L κ).toReal ∂zoneMeasure ≤ T) (S : Finset Z) :
    ∫ κ, ∑ a ∈ S, L.kin κ a * (Γ a a κ).re ∂zoneMeasure ≤ T := by
  have hψ (a : Z) := memLp_kin L a
  have hlim : Tendsto (fun j => ∑ a ∈ S, ∫ κ, fourierEntry (γ j κ) a a * (L.kin κ a : ℂ)
      ∂zoneMeasure) atTop (𝓝 (∑ a ∈ S, ∫ κ, Γ a a κ * (L.kin κ a : ℂ) ∂zoneMeasure)) :=
    tendsto_finsetSum _ fun a _ => weak a a _ (hψ a)
  have hre (F : Z → K → ℂ) (hF : ∀ a, MemLp (F a) 2 zoneMeasure) :
      (∑ a ∈ S, ∫ κ, F a κ * (L.kin κ a : ℂ) ∂zoneMeasure).re =
        ∫ κ, ∑ a ∈ S, L.kin κ a * (F a κ).re ∂zoneMeasure := by
    have hi (a : Z) : Integrable (fun κ => F a κ * (L.kin κ a : ℂ)) zoneMeasure :=
      (hF a).integrable_mul (hψ a)
    have hi' (a : Z) : Integrable (fun κ => L.kin κ a * (F a κ).re) zoneMeasure :=
      (hi a).re.congr (.of_forall fun κ => by simp [mul_comm])
    rw [Complex.re_sum, integral_finsetSum _ fun a _ => hi' a]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (∫ κ, F a κ * (L.kin κ a : ℂ) ∂zoneMeasure).re =
        ∫ κ, (F a κ * (L.kin κ a : ℂ)).re ∂zoneMeasure := (integral_re (hi a)).symm
    rw [e]
    congr 1
    funext κ
    simp [mul_comm]
  have hl := (Complex.continuous_re.tendsto _).comp hlim
  simp only [Function.comp_def] at hl
  rw [hre (fun a => Γ a a) fun a => hΓ a a] at hl
  simp only [hre (fun a κ => fourierEntry (γ _ κ) a a) fun a =>
    MemLp.of_bound (hmeas _ a a) 2 (.of_forall fun _ => norm_fourierEntry_le _ _ _)] at hl
  refine le_of_tendsto' hl fun j => ?_
  refine (integral_mono_of_nonneg (.of_forall fun κ => Finset.sum_nonneg fun a _ => ?_)
    (hkin j).1 ?_).trans (hkin j).2
  · rw [fourierEntry_diag]
    exact mul_nonneg (kin_nonneg L κ a) ((γ j κ).modeOccupation_nonneg a)
  · filter_upwards [hfin j] with κ hT
    simp only [fourierEntry_diag]
    have h := kineticEnergy_eq_modes (γ j κ) L κ hT
    unfold DensityMatrix.kineticEnergy at h
    rw [h]
    exact Summable.sum_le_tsum S (fun a _ => mul_nonneg (kin_nonneg L κ a)
      ((γ j κ).modeOccupation_nonneg a)) (kinetic_modes_summable (γ j κ) L κ hT)

end ThermalCrystals.Ground
