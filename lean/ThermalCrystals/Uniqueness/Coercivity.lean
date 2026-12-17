import ThermalCrystals.Uniqueness.KatoH1
import ThermalCrystals.Uniqueness.SpectralEnergy
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness
open ThermalCrystals.Inputs

theorem inner2_self_re {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    (inner2 f f).re = ∫ x, ‖f x‖ ^ 2 ∂μcell := by
  have hi := inner2_pair_integrable hf hf
  change Complex.reCLM (∫ x, conj (f x) * f x ∂μcell) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  congr 1
  funext x
  simp only [Complex.reCLM_apply, Complex.conj_mul']
  norm_cast

theorem form_self_re (L : Lattice) (v : Cell → ℝ) (κ : Fin 3 → ℝ)
    (hv : AEStronglyMeasurable v μcell) {f : Cell → ℂ} (hf : FormDom v f) :
    Integrable (fun x => v x * ‖f x‖ ^ 2) μcell ∧
    (form L v κ f f).re = (kinForm L κ f f).re + ∫ x, v x * ‖f x‖ ^ 2 ∂μcell := by
  have hi := potential_pair_integrable hv hf hf
  have he (x : Cell) : Complex.reCLM ((v x : ℂ) * (conj (f x) * f x)) =
      v x * ‖f x‖ ^ 2 := by
    rw [Complex.conj_mul']
    simp only [Complex.reCLM_apply]
    norm_cast
  constructor
  · exact (Complex.reCLM.integrable_comp hi).congr (Eventually.of_forall he)
  · change (kinForm L κ f f).re + Complex.reCLM (∫ x, (v x : ℂ) * (conj (f x) * f x) ∂μcell) = _
    rw [← Complex.reCLM.integral_comp_comm hi]
    congr 1
    exact integral_congr_ae (Eventually.of_forall he)

/-- The free Fourier kinetic energy controls the exact H1 weight uniformly in
all reduced quasi-momenta. -/
theorem kinetic_h1_coercive (L : Lattice) {κ : Fin 3 → ℝ} (hκ : κ ∈ BZ)
    {f : Cell → ℂ} (hf : MemH1 f) :
    kinCoercConst L * (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) ≤
      (kinForm L κ f f).re + 7 * kinCoercConst L * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  have hk := hasSum_kinetic_norm_sq L κ hf
  have hm := parseval hf.1
  have hs := hk.add (hm.mul_left (7 * kinCoercConst L))
  have ht := (hf.2.mul_left (kinCoercConst L)).tsum_le_tsum
    (fun n => ?_) hs.summable
  · simpa only [tsum_mul_left, hs.tsum_eq] using ht
  · have hh := kin_ge_of_mem_BZ L hκ n
    have hn := mul_le_mul_of_nonneg_right hh (sq_nonneg ‖coeff f n‖)
    nlinarith
/-- Uniform coercivity for the actual Kato fibre form on its entire canonical
H1 domain. The constants depend on the lattice and potential, not on κ. -/
theorem kato_uniform_h1_coercivity (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) :
    ∃ a > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, MemH1 f →
      a * (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2) -
        C * (∫ x, ‖f x‖ ^ 2 ∂μcell) ≤ (form L v κ f f).re := by
  obtain ⟨D₀,hD₀⟩ := kinForm_self_le L
  let D := |D₀| + 1
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  have hD : 0 < D := by dsimp [D]; positivity
  let ε := c / (2 * (D + 1))
  have hden : 0 < 2 * (D + 1) := by positivity
  have hε : 0 < ε := div_pos hc hden
  have heq : ε * (2 * (D + 1)) = c := div_mul_cancel₀ c hden.ne'
  have hεD : ε * D ≤ c / 2 := by nlinarith
  obtain ⟨C,hC,hb⟩ := kato_h1_form_bound L hInput hv ε hε
  refine ⟨c / 2,by positivity,7*c+C,by positivity,fun κ hκ f hf => ?_⟩
  let H := ∑' n : Fin 3 → ℤ, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2
  let M := ∫ x, ‖f x‖ ^ 2 ∂μcell
  have hH : 0 ≤ H := tsum_nonneg (fun n => by positivity)
  have hM : 0 ≤ M := integral_nonneg (fun x => sq_nonneg _)
  have h0 : (0 : Fin 3 → ℝ) ∈ BZ := by intro i hi; norm_num
  have hK : (kinForm L 0 f f).re ≤ D * H := by
    refine (hD₀ 0 h0 f hf).trans ?_
    exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [le_abs_self D₀]) hH
  have hfdom := (formDom_iff_memH1_kato L hInput hv f).mpr hf
  obtain ⟨hi,hform⟩ := form_self_re L v κ hv.1 hfdom
  have hneg := integral_mono_ae hfdom.2.neg hi (Eventually.of_forall fun x => by
    change -(|v x| * ‖f x‖ ^ 2) ≤ v x * ‖f x‖ ^ 2
    nlinarith [mul_le_mul_of_nonneg_right (neg_abs_le (v x)) (sq_nonneg ‖f x‖)])
  change (∫ x, -(|v x| * ‖f x‖ ^ 2) ∂μcell) ≤ _ at hneg
  rw [integral_neg] at hneg
  have hpot := (hb f hf).2
  have hfree := kinetic_h1_coercive L hκ hf
  have hsmall : ε * (kinForm L 0 f f).re ≤ c / 2 * H :=
    (mul_le_mul_of_nonneg_left hK hε.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hεD hH])
  rw [hform]
  dsimp only [H,M,c] at *
  linarith

/-- The lower-semiboundedness premise used by the spectral form adapter is a
consequence of the proved Kato H1 bound, uniformly in the zone. -/
theorem kato_uniform_semibounded (L : Lattice)
    (hInput : ∀ U : Phys → ℝ, KatoFormBound 3 U) {v : Cell → ℝ}
    (hv : ThermalCrystals.Kato L v) :
    ∃ C ≥ (0 : ℝ), ∀ κ ∈ BZ, ∀ f : Cell → ℂ, FormDom v f →
      -C * (inner2 f f).re ≤ (form L v κ f f).re := by
  obtain ⟨a,ha,C,hC,hb⟩ := kato_uniform_h1_coercivity L hInput hv
  refine ⟨C,hC,fun κ hκ f hf => ?_⟩
  rw [inner2_self_re hf.1.1]
  have hH : 0 ≤ ∑' n : Fin 3 → ℤ, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff f n‖ ^ 2 :=
    tsum_nonneg (fun n => by positivity)
  have hh := hb κ hκ f hf.1
  nlinarith [mul_nonneg ha.le hH]
end ThermalCrystals.Uniqueness
