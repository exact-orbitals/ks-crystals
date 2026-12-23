module

public import ThermalCrystals.Ground.GreenAverage
public import ThermalCrystals.Ground.SelectedSecondDifference
public import ThermalCrystals.Ground.TwoHoleRadialHarnack
public import ThermalCrystals.L2Norm

/-! # Second derivatives of one particle from the energy form

Suppose that the form of the first differences of a vector in one particle is bounded below by
their squared gradient. The second difference is paired with the operator applied to the
vector. The repulsion of the particle can only help after averaging over the displacement, up
to the second moment of the displacement over the volume. This bounds the second derivatives of
the particle by the operator applied to the vector.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Measure
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport

variable {S : Lattice} {n : ℕ}

/-- The point that repels particle `i`: the hole for `k = i` and particle `k` otherwise. -/
def repeller (z : Cell) (i k : Fin n) (q : SectorConfig n) : Cell :=
  if k = i then z else (q k).1

theorem measurable_repeller (z : Cell) (i k : Fin n) : Measurable (repeller z i k) := by
  unfold repeller
  split_ifs <;> fun_prop

theorem repeller_independent (S : Lattice) (z : Cell) (i k : Fin n) :
    IndependentOf S i (repeller z i k) := by
  intro h q
  unfold repeller
  split_ifs with e
  · rfl
  · exact sectorDisplace_single_of_ne e h q

theorem quasiMeasurePreserving_sub_repeller (S : Lattice) (z : Cell) (i k : Fin n) :
    QuasiMeasurePreserving (fun q => (q i).1 - repeller z i k q) (fermionConfigMeasure S n)
      μcell := by
  unfold repeller
  split_ifs with e
  · exact qmp_eval_sub S i z
  · exact quasiMeasurePreserving_pair_difference S i k e

/-- The repulsion of particle `i` by the hole and the other particles. -/
def selectedRepulsion (G : Cell → ℝ) (z : Cell) (i : Fin n) (q : SectorConfig n) : ℝ :=
  ∑ k, G ((q i).1 - repeller z i k q)

variable {G : Cell → ℝ}

theorem memLp_selectedRepulsion_mul (hG : IsPeriodicGreen S G) (z : Cell) (i : Fin n)
    (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) :
    MemLp (fun q => (selectedRepulsion G z i q : ℂ) * u q) 2 (fermionConfigMeasure S n) := by
  have e : (fun q => (selectedRepulsion G z i q : ℂ) * u q) =
      fun q => ∑ k, (G ((q i).1 - repeller z i k q) : ℂ) * u q := by
    funext q
    simp only [selectedRepulsion, Complex.ofReal_sum, Finset.sum_mul]
  rw [e]
  refine memLp_finsetSum _ fun k _ => ?_
  unfold repeller
  split_ifs with h
  · exact memLp_green_sub_const_mul hG i z u hu
  · exact memLp_green_pair_mul hG i k h u hu

/-- The repulsion energy of particle `i` with a kernel shifted to be nonnegative. -/
def selectedEnergy (S : Lattice) (G : Cell → ℝ) (B : ℝ) (z : Cell) (i : Fin n)
    (u : SpaceSpinL2 S n) : ℝ≥0∞ :=
  ∑ k, ∫⁻ q, ENNReal.ofReal (G ((q i).1 - repeller z i k q) + B) * ‖u q‖ₑ ^ 2
    ∂fermionConfigMeasure S n

theorem selectedEnergy_eq (hG : IsPeriodicGreen S G) (hGm : Measurable G) {B : ℝ}
    (hB : ∀ᵐ θ ∂μcell, -B ≤ G θ) (z : Cell) (i : Fin n) (u : SpaceSpinL2 S n)
    (hu : sectorMemH2 S u) :
    0 ≤ (∫ q, selectedRepulsion G z i q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) + n * B * ‖u‖ ^ 2 ∧
      selectedEnergy S G B z i u = ENNReal.ofReal
        ((∫ q, selectedRepulsion G z i q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n) +
          n * B * ‖u‖ ^ 2) := by
  let μ := fermionConfigMeasure S n
  have h := memLp_selectedRepulsion_mul hG z i u hu
  have hi := (re_inner_potential (V := selectedRepulsion G z i) u (h.toLp _) h.coeFn_toLp).1
  have hu' := integrable_norm_sq_Lp u
  have total (q : SectorConfig n) : ∑ k, (G ((q i).1 - repeller z i k q) + B) * ‖u q‖ ^ 2 =
      selectedRepulsion G z i q * ‖u q‖ ^ 2 + n * B * ‖u q‖ ^ 2 := by
    rw [← Finset.sum_mul, Finset.sum_add_distrib, selectedRepulsion]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul]
  have low : ∀ᵐ q ∂μ, ∀ k, 0 ≤ (G ((q i).1 - repeller z i k q) + B) * ‖u q‖ ^ 2 := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [(quasiMeasurePreserving_sub_repeller S z i k).ae hB] with q hq
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have value : ∫ q, ∑ k, (G ((q i).1 - repeller z i k q) + B) * ‖u q‖ ^ 2 ∂μ =
      (∫ q, selectedRepulsion G z i q * ‖u q‖ ^ 2 ∂μ) + n * B * ‖u‖ ^ 2 := by
    simp only [total]
    rw [integral_add hi (hu'.const_mul _), integral_const_mul, integral_norm_sq_Lp]
  have nn : 0 ≤ᵐ[μ] fun q => ∑ k, (G ((q i).1 - repeller z i k q) + B) * ‖u q‖ ^ 2 := by
    filter_upwards [low] with q hq
    exact Finset.sum_nonneg fun k _ => hq k
  refine ⟨value ▸ integral_nonneg_of_ae nn, ?_⟩
  rw [← value, ofReal_integral_eq_lintegral_ofReal ((hi.add (hu'.const_mul _)).congr
    (ae_of_all _ fun q => (total q).symm)) nn, selectedEnergy, ← lintegral_finsetSum _ fun k _ => ?_]
  · refine lintegral_congr_ae ?_
    filter_upwards [low] with q hq
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hq k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  · have hi : Measurable fun q : SectorConfig n => (q i).1 := by fun_prop
    exact (((hGm.comp (hi.sub (measurable_repeller z i k))).add_const B).ennreal_ofReal).mul
      ((Lp.stronglyMeasurable u).measurable.eNorm.pow_const 2)

/-- Averaged over random translations of particle `i`, its repulsion energy increases by at
most the second moment of the translation times the density of particles. -/
theorem selectedEnergy_average_le (hG : IsPeriodicGreen S G) (hGm : Measurable G) {B : ℝ}
    (hB : ∀ᵐ θ ∂μcell, -B ≤ G θ) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (z : Cell)
    (i : Fin n) (v : SpaceSpinL2 S n) :
    (Measurable fun y => ENNReal.ofReal (ρ y) * selectedEnergy S G B z i (tagTranslate S i y v)) ∧
      ∫⁻ y, ENNReal.ofReal (ρ y) * selectedEnergy S G B z i (tagTranslate S i y v) ≤
        selectedEnergy S G B z i v + n * (ENNReal.ofReal
          (2 * Real.pi / 3 * (secondMoment ρ / S.vol)) * ENNReal.ofReal (‖v‖ ^ 2)) := by
  have hf : Measurable fun θ => ENNReal.ofReal (G θ + B) := (hGm.add_const B).ennreal_ofReal
  have each (k : Fin n) := lintegral_average_translate_le hρ i v hf (green_average_le hG hρ hB)
    (measurable_repeller z i k) (repeller_independent S z i k)
    (quasiMeasurePreserving_sub_repeller S z i k)
  simp only [selectedEnergy, Finset.mul_sum]
  refine ⟨Finset.measurable_fun_sum _ fun k _ => (each k).1, ?_⟩
  refine (lintegral_finsetSum _ fun k _ => (each k).1).trans_le ?_
  refine (Finset.sum_le_sum fun k _ => (each k).2).trans_eq ?_
  rw [Finset.sum_add_distrib]
  simp

/-- The energy form of a vector. -/
def energyForm (S : Lattice) (Ω : SectorConfig n → ℝ) (u : SpaceSpinL2 S n)
    (hu : sectorMemH2 S u) : ℝ :=
  (inner ℂ u (sectorKinOp S u hu)).re + ∫ q, Ω q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n

/-- The energy form changes under a translation of one particle only through the repulsion of
that particle. -/
theorem energyForm_tagTranslate (hG : IsPeriodicGreen S G) {z : Cell} {i : Fin n}
    {Ω Q : SectorConfig n → ℝ} (hΩ : ∀ q, Ω q = selectedRepulsion G z i q + Q q)
    (hQ : IndependentOf S i Q) (h : Phys) {v X : SpaceSpinL2 S n} (hv : sectorMemH2 S v)
    (hX : X =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * v q) :
    (∃ Y : SpaceSpinL2 S n,
      Y =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * tagTranslate S i h v q) ∧
    energyForm S Ω (tagTranslate S i h v) (sectorMemH2_tagTranslate i h hv) =
      energyForm S Ω v hv +
        (∫ q, selectedRepulsion G z i q * ‖tagTranslate S i h v q‖ ^ 2 ∂fermionConfigMeasure S n) -
        ∫ q, selectedRepulsion G z i q * ‖v q‖ ^ 2 ∂fermionConfigMeasure S n := by
  let μ := fermionConfigMeasure S n
  let T := tagTranslate S i h
  have rep (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) :=
    (memLp_selectedRepulsion_mul hG z i u hu).coeFn_toLp
  let R (u : SpaceSpinL2 S n) (hu : sectorMemH2 S u) : SpaceSpinL2 S n :=
    (memLp_selectedRepulsion_mul hG z i u hu).toLp _
  have hw := sectorMemH2_tagTranslate i h hv
  let Z := X - R v hv
  have hZ : Z =ᵐ[μ] fun q => (Q q : ℂ) * v q := by
    filter_upwards [hX, rep v hv, Lp.coeFn_sub X (R v hv)] with q h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, h₁, h₂, hΩ, Complex.ofReal_add]
    ring
  have hTZ : T Z =ᵐ[μ] fun q => (Q q : ℂ) * T v q := by
    filter_upwards [sectorTranslate_apply_ae S (Pi.single i h) Z,
      sectorTranslate_apply_ae S (Pi.single i h) v,
      (sectorDisplace_preserving S (Pi.single i h)).quasiMeasurePreserving.ae hZ] with q h₁ h₂ h₃
    exact h₁.trans (h₃.trans (by rw [hQ, ← h₂]; rfl))
  have split (u A : SpaceSpinL2 S n) (hu : sectorMemH2 S u)
      (hA : A =ᵐ[μ] fun q => (Q q : ℂ) * u q) :
      ∫ q, Ω q * ‖u q‖ ^ 2 ∂μ =
        (∫ q, selectedRepulsion G z i q * ‖u q‖ ^ 2 ∂μ) + (inner ℂ u A).re := by
    rw [(re_inner_potential u A hA).2, ← integral_add
      (re_inner_potential u (R u hu) (rep u hu)).1 (re_inner_potential u A hA).1]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    simp only [hΩ, add_mul]
  refine ⟨⟨R (T v) hw + T Z, ?_⟩, ?_⟩
  · filter_upwards [rep (T v) hw, hTZ, Lp.coeFn_add (R (T v) hw) (T Z)] with q h₁ h₂ h₃
    rw [h₃, Pi.add_apply, h₁, h₂, hΩ, Complex.ofReal_add]
    ring
  · unfold energyForm
    rw [split _ _ hw hTZ, split _ _ hv hZ, sectorKinOp_tagTranslate i h hv,
      LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
    ring

/-- **Second difference of one particle.** Suppose that the form of the first differences is
bounded below by half of their squared gradient, up to a multiple of the squared length. Then
the squared gradient of a first difference is bounded by the second difference of the
repulsion energy of the particle and the operator applied to the vector. -/
theorem gradient_difference_le (hG : IsPeriodicGreen S G) (hGm : Measurable G) {B : ℝ}
    (hB : ∀ᵐ θ ∂μcell, -B ≤ G θ) {z : Cell} {i : Fin n}
    {Ω Q : SectorConfig n → ℝ} (hΩ : ∀ q, Ω q = selectedRepulsion G z i q + Q q)
    (hQ : IndependentOf S i Q) {v X : SpaceSpinL2 S n} (hv : sectorMemH2 S v)
    (hX : X =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * v q) {K r₀ : ℝ}
    (low : ∀ h : Phys, ‖h‖ ≤ r₀ → ∀ hD : sectorMemH2 S (v - tagTranslate S i h v),
      (1 / 2 : ℝ) * ∑ d, ‖hardySectorGradient S (v - tagTranslate S i h v) i d‖ ^ 2 -
        K * ‖h‖ ^ 2 ≤ energyForm S Ω (v - tagTranslate S i h v) hD) {h : Phys} (hh : ‖h‖ ≤ r₀) :
    ENNReal.ofReal ((1 / 4 : ℝ) *
        ∑ d, ‖hardySectorGradient S (v - tagTranslate S i h v) i d‖ ^ 2) +
          2 * selectedEnergy S G B z i v ≤
      selectedEnergy S G B z i (tagTranslate S i h v) +
        selectedEnergy S G B z i (tagTranslate S i (-h) v) +
        ENNReal.ofReal ((2 * K + 4 * ‖sectorKinOp S v hv + X‖ ^ 2) * ‖h‖ ^ 2) := by
  let F := sectorKinOp S v hv + X
  let p (u : SpaceSpinL2 S n) := ∫ q, selectedRepulsion G z i q * ‖u q‖ ^ 2 ∂fermionConfigMeasure S n
  let D (h : Phys) := v - tagTranslate S i h v
  let H := ∑ d, ‖hardySectorGradient S (D h) i d‖ ^ 2
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have form (h : Phys) : ∃ hD : sectorMemH2 S (D h),
      energyForm S Ω (D h) hD = 2 * (inner ℂ (D h) F).re + p (tagTranslate S i h v) - p v := by
    obtain ⟨⟨Y, hY⟩, e⟩ := energyForm_tagTranslate hG hΩ hQ h hv hX
    obtain ⟨hD, f⟩ := form_sub hv (sectorMemH2_tagTranslate i h hv) hX hY
    refine ⟨hD, f.trans ?_⟩
    change _ - energyForm S Ω v hv + energyForm S Ω _ (sectorMemH2_tagTranslate i h hv) = _
    rw [e]
    ring
  obtain ⟨hD₁, f₁⟩ := form h
  obtain ⟨hD₂, f₂⟩ := form (-h)
  have l₁ := low h hh hD₁
  have l₂ := low (-h) (by rwa [norm_neg]) hD₂
  have second : D h + D (-h) = D h - tagTranslate S i (-h) (D h) := by
    change _ + (v - tagTranslate S i (-h) v) = _ - tagTranslate S i (-h) (v - tagTranslate S i h v)
    rw [map_sub, tagTranslate_neg_apply]
    abel
  have small : ‖D h + D (-h)‖ ^ 2 ≤ ‖h‖ ^ 2 * H := by
    have := norm_sub_tagTranslate_sq_le i (-h)
      (sectorCoeff_hardySectorGradient S (D h) hD₁.memH1 i)
    rwa [← second, norm_neg] at this
  have pair : (inner ℂ (D h) F).re + (inner ℂ (D (-h)) F).re ≤ ‖D h + D (-h)‖ * ‖F‖ := by
    rw [← Complex.add_re, ← inner_add_left]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have real : (1 / 4 : ℝ) * H + 2 * p v ≤ p (tagTranslate S i h v) + p (tagTranslate S i (-h) v) +
      (2 * K + 4 * ‖F‖ ^ 2) * ‖h‖ ^ 2 := by
    rw [norm_neg] at l₂
    have nn : 0 ≤ ∑ d, ‖hardySectorGradient S (D (-h)) i d‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have amgm : 2 * (‖D h + D (-h)‖ * ‖F‖) ≤ (1 / 4 : ℝ) * H + 4 * ‖F‖ ^ 2 * ‖h‖ ^ 2 := by
      have hs : ‖D h + D (-h)‖ ≤ ‖h‖ * √H := by
        rw [← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul (sq_nonneg _)]
        exact Real.le_sqrt_of_sq_le small
      have := mul_le_mul_of_nonneg_right hs (norm_nonneg F)
      nlinarith [sq_nonneg (√H / 2 - 2 * ‖h‖ * ‖F‖), Real.sq_sqrt hH]
    change (1 / 2 : ℝ) * H - _ ≤ energyForm S Ω (D h) hD₁ at l₁
    change (1 / 2 : ℝ) * ∑ d, ‖hardySectorGradient S (D (-h)) i d‖ ^ 2 - _ ≤
      energyForm S Ω (D (-h)) hD₂ at l₂
    linarith
  obtain ⟨n₀, e₀⟩ := selectedEnergy_eq hG hGm hB z i v hv
  obtain ⟨n₁, e₁⟩ := selectedEnergy_eq hG hGm hB z i _ (sectorMemH2_tagTranslate i h hv)
  obtain ⟨n₂, e₂⟩ := selectedEnergy_eq hG hGm hB z i _ (sectorMemH2_tagTranslate i (-h) hv)
  rw [e₀, e₁, e₂, ← ENNReal.ofReal_add n₁ n₂, two_mul, ← ENNReal.ofReal_add n₀ n₀,
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hH) (add_nonneg n₀ n₀)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  simp only [LinearIsometry.norm_map]
  linarith

theorem lintegral_smear_mul {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) {f : Phys → ℝ}
    (hf : Continuous f) (nn : ∀ y, 0 ≤ f y) :
    ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (f y) = ENNReal.ofReal (∫ y, ρ y * f y) := by
  have hi : Integrable fun y => ρ y * f y :=
    (hρ.smooth.continuous.mul hf).integrable_of_hasCompactSupport hρ.hasCompactSupport.mul_right
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun y => mul_nonneg (hρ.nonneg y) (nn y))]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (hρ.nonneg y)).symm

/-- **Second derivatives of one particle.** Under the lower bound for the form of the small
first differences, the second derivatives in the coordinates of the particle are bounded by
the operator applied to the vector. The repulsion enters only through the density. -/
theorem sum_second_derivatives_le (hG : IsPeriodicGreen S G) (hGm : Measurable G) {B : ℝ}
    (hB : ∀ᵐ θ ∂μcell, -B ≤ G θ) {z : Cell} {i : Fin n}
    {Ω Q : SectorConfig n → ℝ} (hΩ : ∀ q, Ω q = selectedRepulsion G z i q + Q q)
    (hQ : IndependentOf S i Q) {v X : SpaceSpinL2 S n} (hv : sectorMemH2 S v)
    (hX : X =ᵐ[fermionConfigMeasure S n] fun q => (Ω q : ℂ) * v q) {K r₀ : ℝ} (hK : 0 ≤ K)
    (hr₀ : 0 < r₀)
    (low : ∀ h : Phys, ‖h‖ ≤ r₀ → ∀ hD : sectorMemH2 S (v - tagTranslate S i h v),
      (1 / 2 : ℝ) * ∑ d, ‖hardySectorGradient S (v - tagTranslate S i h v) i d‖ ^ 2 -
        K * ‖h‖ ^ 2 ≤ energyForm S Ω (v - tagTranslate S i h v) hD)
    (A : Finset (SectorSpin n × SectorFreq n)) :
    ∑ a ∈ A, (2 * S.kin 0 (a.2 i)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 ≤
      Real.pi ^ 2 * (6 * K + 12 * ‖sectorKinOp S v hv + X‖ ^ 2 +
        4 * Real.pi * (n / S.vol) * ‖v‖ ^ 2) := by
  classical
  let κ (a : SectorSpin n × SectorFreq n) : Phys := WithLp.toLp 2 fun d => S.momentum 0 (a.2 i) d
  have angle (a : SectorSpin n × SectorFreq n) (y : Phys) :
      modeAngle S (a.2 i) y = inner ℝ (κ a) y := by
    simp only [modeAngle, κ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have size (a : SectorSpin n × SectorFreq n) : ‖κ a‖ ^ 2 = 2 * S.kin 0 (a.2 i) := by
    simp only [EuclideanSpace.norm_sq_eq, κ, Real.norm_eq_abs, sq_abs, Lattice.kin]
    ring
  let R := 1 + ∑ a ∈ A, ‖κ a‖
  have hR : 0 < R := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  let r := min r₀ (Real.pi / R)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  obtain ⟨η, hη⟩ := small_green_smear hr
  let ρ := η.profile
  let F := sectorKinOp S v hv + X
  let e := selectedEnergy S G B z i
  let L := 2 * K + 4 * ‖F‖ ^ 2
  have hL : 0 ≤ L := by positivity
  let f (y : Phys) : ℝ := (1 / 4) * ∑ a ∈ A, (2 / Real.pi) ^ 2 * modeAngle S (a.2 i) y ^ 2 *
    ((2 * S.kin 0 (a.2 i)) * ‖sectorCoeff S v a.1 a.2‖ ^ 2)
  have kin (a : SectorSpin n × SectorFreq n) : 0 ≤ 2 * S.kin 0 (a.2 i) :=
    mul_nonneg zero_le_two (kin_nonneg S 0 _)
  have hf₀ (y : Phys) : 0 ≤ f y := mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
    mul_nonneg (by positivity) (mul_nonneg (kin a) (sq_nonneg _)))
  have hfc : Continuous f := by
    simp only [f, angle]
    fun_prop
  have point (y : Phys) : ENNReal.ofReal (ρ y) * ENNReal.ofReal (f y) +
      ENNReal.ofReal (ρ y) * (2 * e v) ≤
        ENNReal.ofReal (ρ y) * e (tagTranslate S i y v) +
          ENNReal.ofReal (ρ (-y)) * e (tagTranslate S i (-y) v) +
          ENNReal.ofReal (ρ y) * ENNReal.ofReal (L * ‖y‖ ^ 2) := by
    rw [show ρ (-y) = ρ y from hη.radial (-y) y (norm_neg y), ← mul_add, ← mul_add, ← mul_add]
    by_cases h₀ : ρ y = 0
    · simp [h₀]
    have hy : ‖y‖ < r := mem_ball_zero_iff.1 (hη.support_ball h₀)
    refine mul_le_mul' le_rfl ((add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl).trans
      (gradient_difference_le hG hGm hB hΩ hQ hv hX low (hy.le.trans (min_le_left _ _))))
    refine mul_le_mul_of_nonneg_left (sum_angle_sq_le_gradient_difference i y hv A fun a ha => ?_)
      (by norm_num)
    rw [angle]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h₁ : ‖κ a‖ ≤ R := (Finset.single_le_sum (f := fun a => ‖κ a‖)
      (fun _ _ => norm_nonneg _) ha).trans (le_add_of_nonneg_left zero_le_one)
    refine (mul_le_mul h₁ (hy.le.trans (min_le_right _ _)) (norm_nonneg _) hR.le).trans_eq ?_
    field_simp
  obtain ⟨meas, avg⟩ := selectedEnergy_average_le hG hGm hB hη z i v
  have mρ : Measurable fun y => ENNReal.ofReal (ρ y) :=
    hη.smooth.continuous.measurable.ennreal_ofReal
  have mass : ∫⁻ y, ENNReal.ofReal (ρ y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hη.integrable (ae_of_all _ hη.nonneg), hη.mass_one,
      ENNReal.ofReal_one]
  have hvol : 0 < S.vol := vol_pos S
  let m := secondMoment ρ
  have hm : 0 < m := secondMoment_pos hη
  let N := n * (2 * Real.pi / 3 * (m / S.vol)) * ‖v‖ ^ 2
  have hN : 0 ≤ N := by positivity
  have avg' : ∫⁻ y, ENNReal.ofReal (ρ y) * e (tagTranslate S i y v) ≤ e v + ENNReal.ofReal N := by
    refine avg.trans_eq ?_
    have hq : 0 ≤ 2 * Real.pi / 3 * (m / S.vol) := by positivity
    rw [← ENNReal.ofReal_mul hq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← mul_assoc]
  have flip : ∫⁻ y, ENNReal.ofReal (ρ (-y)) * e (tagTranslate S i (-y) v) =
      ∫⁻ y, ENNReal.ofReal (ρ y) * e (tagTranslate S i y v) :=
    lintegral_neg_eq_self fun y => ENNReal.ofReal (ρ y) * e (tagTranslate S i y v)
  have left : ∫⁻ y, (ENNReal.ofReal (ρ y) * ENNReal.ofReal (f y) +
      ENNReal.ofReal (ρ y) * (2 * e v)) = ENNReal.ofReal (∫ y, ρ y * f y) + 2 * e v := by
    rw [lintegral_add_right _ (mρ.mul_const _), lintegral_mul_const _ mρ, mass, one_mul,
      lintegral_smear_mul hη hfc hf₀]
  have third : ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (L * ‖y‖ ^ 2) =
      ENNReal.ofReal (L * m) := by
    rw [lintegral_smear_mul hη (by fun_prop) fun y => by positivity]
    simp only [mul_left_comm _ L, integral_const_mul]
    rfl
  have total : ENNReal.ofReal (∫ y, ρ y * f y) + 2 * e v ≤
      ENNReal.ofReal (N + N + L * m) + 2 * e v := by
    rw [← left]
    refine (lintegral_mono point).trans ?_
    have mL : Measurable fun y => ENNReal.ofReal (ρ y) * ENNReal.ofReal (L * ‖y‖ ^ 2) :=
      mρ.mul (by fun_prop)
    rw [lintegral_add_right _ mL, lintegral_add_left meas, flip, third]
    refine (add_le_add (add_le_add avg' avg') le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_add (add_nonneg hN hN) (mul_nonneg hL hm.le), ENNReal.ofReal_add hN hN]
    ring
  have fin : 2 * e v ≠ ⊤ := by
    rw [show e v = _ from (selectedEnergy_eq hG hGm hB z i v hv).2]
    finiteness
  have real := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg hN hN) (mul_nonneg hL hm.le))).1
      ((ENNReal.add_le_add_iff_right fin).1 total)
  have value : ∫ y, ρ y * f y = m / (3 * Real.pi ^ 2) *
      ∑ a ∈ A, (2 * S.kin 0 (a.2 i)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2 := by
    have hi (a : SectorSpin n × SectorFreq n) :
        Integrable fun y => ρ y * inner ℝ (κ a) y ^ 2 :=
      (hη.smooth.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
        hη.hasCompactSupport.mul_right
    have e (y : Phys) : ρ y * f y = ∑ a ∈ A, (1 / Real.pi ^ 2 *
        ((2 * S.kin 0 (a.2 i)) * ‖sectorCoeff S v a.1 a.2‖ ^ 2)) *
          (ρ y * inner ℝ (κ a) y ^ 2) := by
      simp only [f, angle, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
      ring
    simp only [e]
    rw [integral_finsetSum _ fun a _ => (hi a).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_inner_sq hη, size]
    change _ * (_ * (m / 3)) = _
    field_simp
  rw [value] at real
  have goal : (∑ a ∈ A, (2 * S.kin 0 (a.2 i)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2) =
      3 * Real.pi ^ 2 / m * (m / (3 * Real.pi ^ 2) *
        ∑ a ∈ A, (2 * S.kin 0 (a.2 i)) ^ 2 * ‖sectorCoeff S v a.1 a.2‖ ^ 2) := by
    field_simp
  rw [goal]
  refine (mul_le_mul_of_nonneg_left real (by positivity)).trans_eq ?_
  simp only [N, L]
  field_simp
  ring

end ThermalCrystals.Ground
