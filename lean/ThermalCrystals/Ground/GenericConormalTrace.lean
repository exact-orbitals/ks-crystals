import ThermalCrystals.Ground.GenericConormalTracePrimitive
import ThermalCrystals.Ground.GenericAngularFormPair

/-! # Uniform one-dimensional Sobolev trace on translated log-radius shells -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

private theorem traceCut {L : ℝ} (hL : 0 < L) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℝ,
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ioo (z-L) (z+L) ∧
      (∀ x ∈ Ioo (z-L/2) (z+L/2), χ x = 1) ∧ (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x, ‖deriv χ x‖ ≤ D) := by
  let B : ContDiffBump (0:ℝ) := ⟨L/2,3*L/4,by linarith,by linarith⟩
  have hB : ContDiff ℝ ∞ (B : ℝ → ℝ) := B.contDiff
  obtain ⟨D,hD⟩ := B.hasCompactSupport.deriv.exists_bound_of_continuous (hB.continuous_deriv (by simp))
  refine ⟨D,(norm_nonneg _).trans (hD 0),fun z => ?_⟩
  let χ := fun x : ℝ => B (x-z)
  have hs : tsupport χ ⊆ Icc (z-3*L/4) (z+3*L/4) := by
    intro x hx
    have hh := tsupport_comp_subset_preimage (B : ℝ → ℝ) (continuous_id.sub (continuous_const (y := z))) hx
    change x-z ∈ tsupport (B : ℝ → ℝ) at hh
    rw [B.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le] at hh
    change -(3*L/4) ≤ x-z ∧ x-z ≤ 3*L/4 at hh
    constructor <;> linarith
  refine ⟨χ,hB.comp (contDiff_id.sub contDiff_const),isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩),fun x hx => ?_,fun x => ?_,fun x => ?_⟩
  · apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    change -(L/2) ≤ x-z ∧ x-z ≤ L/2
    constructor <;> linarith [hx.1,hx.2]
  · simp only [χ,Real.norm_eq_abs,abs_of_nonneg B.nonneg,B.le_one]
  · have hd := ((hB.differentiable (by simp) (x-z)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const z)).deriv
    have he : deriv χ x = deriv (B : ℝ → ℝ) (x-z) := by simpa only [χ,Function.comp_def,id_eq,mul_one] using hd
    rw [he]; exact hD _


/-- Uniform trace on an interior log shell. It constructs an everywhere-continuous
representative of the section on the smaller shell and bounds it at every log radius.
The width is fixed before choosing the centre, Hilbert space or column. -/
theorem conormal_logShell_trace {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
      (z : ℝ) (u b : ℝ → H),
      let I := Ioo (z-L) (z+L)
      MemLp u 2 (volume.restrict I) → MemLp b 2 (volume.restrict I) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
        (∫ s, deriv φ s • u s) = -∫ s, φ s • b s) →
      ∃ F : ℝ → H, Continuous F ∧ u =ᵐ[volume.restrict (Ioo (z-L/2) (z+L/2))] F ∧
        ∀ s : ℝ, ‖F s‖ ≤ C*(Real.sqrt (∫ x in I, ‖u x‖^2)+Real.sqrt (∫ x in I, ‖b x‖^2)) := by
  obtain ⟨D,hD,cut⟩ := traceCut hL
  refine ⟨(1+D)*Real.sqrt (2*L),by positivity,?_⟩
  intro H _ _ _ z u b I hu hb hw
  have : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I,Real.volume_Ioo]⟩
  obtain ⟨χ,hs,hc,hI,h1,hv,hd⟩ := cut z
  have hI' : tsupport (deriv χ) ⊆ I := tsupport_deriv_subset.trans hI
  have hzero {m : ℝ → ℝ} (hm : tsupport m ⊆ I) {x : ℝ} (hx : x ∉ I) : m x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hy => hx (hm hy)
  have hInt {m : ℝ → ℝ} (hm : Continuous m) (hs : tsupport m ⊆ I) {A : ℝ} (hA : ∀ x, ‖m x‖ ≤ A)
      {f : ℝ → H} (hf : MemLp f 2 (volume.restrict I)) : Integrable (fun x => m x • f x) :=
    (IntegrableOn.integrable_of_forall_notMem_eq_zero
      ((hf.integrable (by norm_num)).bdd_smul A hm.aestronglyMeasurable (.of_forall hA))
      (fun x hx => by simp [hzero hs hx]))
  have h₂ := hInt (hs.continuous_deriv (by simp)) hI' hd hu
  have h₃ := hInt hs.continuous hI hv hb
  obtain ⟨F,hF,he,hbound⟩ := continuous_cut_of_shell_weak hw χ hs hc hI (hInt hs.continuous hI hv hu) h₂ h₃
  refine ⟨F,hF,?_,fun s => ?_⟩
  · filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_Ioo] with x hx hxI
    simpa only [h1 x hxI,one_smul] using hx
  · have hSum : (∫ t, ‖deriv χ t • u t+χ t • b t‖) ≤
        D*(∫ t in I, ‖u t‖)+∫ t in I, ‖b t‖ := by
      rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := I) (fun x hx => by simp [hzero hI hx,hzero hI' hx])]
      rw [←integral_const_mul,←integral_add ((hu.integrable (by norm_num)).norm.const_mul D)
        (hb.integrable (by norm_num)).norm]
      apply integral_mono_ae (h₂.add h₃).norm.integrableOn
        (((hu.integrable (by norm_num)).norm.const_mul D).add (hb.integrable (by norm_num)).norm)
      filter_upwards with x
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _)) (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv x) (norm_nonneg (b x)))
    have hCS {f : ℝ → H} (hf : MemLp f 2 (volume.restrict I)) :
        (∫ t in I, ‖f t‖) ≤ Real.sqrt (2*L)*Real.sqrt (∫ t in I, ‖f t‖^2) := by
      have h := angular_integral_cauchy (memLp_const (μ := volume.restrict I) (1:ℝ) : MemLp _ 2 _) hf.norm
        (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      have hm : (volume I).toReal = 2*L := by
        change (volume (Ioo (z-L) (z+L))).toReal = _
        rw [Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]; ring
      simpa only [one_mul,one_pow,integral_const,smul_eq_mul,mul_one,Measure.real,
        Measure.restrict_apply_univ,hm] using h
    apply ((hbound s).trans hSum).trans
    have h := add_le_add (mul_le_mul_of_nonneg_left (hCS hu) hD) (hCS hb)
    refine h.trans ?_
    have h₁ := mul_nonneg (Real.sqrt_nonneg (2*L)) (Real.sqrt_nonneg (∫ t in I, ‖u t‖^2))
    have h₂ := mul_nonneg hD (mul_nonneg (Real.sqrt_nonneg (2*L)) (Real.sqrt_nonneg (∫ t in I, ‖b t‖^2)))
    nlinarith

end ThermalCrystals.Ground.ColumnEngine
