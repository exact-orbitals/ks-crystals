module

public import ThermalCrystals.Ground.AngularSymbol
public import ThermalCrystals.Ground.PartialWaveLiftDomain
public import ThermalCrystals.Ground.PartialWaveRadialGradient
public import ThermalCrystals.Ground.HilbertSobolevCutoff
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # The weak form domain of an individual angular projection -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A punctured smooth angular multiplier with square-integrable product and formal gradient
preserves the global three-dimensional weak gradient, including the centre. -/
theorem angular_punctured_smul {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient f g) (χ : Phys → ℝ) (hχ : ∀ x ≠ 0, ContDiffAt ℝ ∞ χ x)
    (hF : MemLp (fun x => χ x • f x) 2 (volume : Measure Phys))
    (hG : ∀ j, MemLp (fun x => (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ))) • f x + χ x • g j x)
      2 (volume : Measure Phys)) :
    HasHilbertWeakGradient (fun x => χ x • f x)
      (fun j x => (fderiv ℝ χ x (EuclideanSpace.single j (1:ℝ))) • f x + χ x • g j x) := by
  apply hasHilbertWeakGradientN_three_iff.mp
  apply hasHilbertWeakGradientN_of_offZero (by decide : 2 ≤ 3) hF hG
  intro ψ hψ hc h0 v
  obtain ⟨d, hd, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isClosed_tsupport ψ).isOpen_compl.mem_nhds h0)
  let b : ContDiffBump (0 : Phys) := ⟨d/2, d, by linarith, by linarith⟩
  let χ' := fun x => (1-b x)*χ x
  have hdχ : ContDiff ℝ ∞ χ' := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [b.eventuallyEq_one] with x hx
      change (1-b x)*χ x = 0
      change b x = 1 at hx
      rw [hx,sub_self,zero_mul]
    · exact (contDiffAt_const.sub b.contDiffAt).mul (hχ x hx)
  have hnear (x : Phys) (hx : x ∈ tsupport ψ) : χ' =ᶠ[𝓝 x] χ := by
    have hb : x ∉ tsupport (b : Phys → ℝ) := by
      rw [b.tsupport_eq]
      exact fun h => hs h hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hb] with y hy
    simp only [χ',hy,Pi.zero_apply,sub_zero,one_mul]
  have he := ((hasHilbertWeakGradientN_three_iff.mpr hw).smooth_smul
    (hf.locallyIntegrable (by norm_num)) (fun j => (hg j).locallyIntegrable (by norm_num)) hdχ) ψ hψ hc v
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (he.trans (congrArg Neg.neg
    (integral_congr_ae (ae_of_all _ fun x => ?_))))
  · by_cases hx : x ∈ tsupport ψ
    · simp only [(hnear x hx).self_of_nhds]
    · simp only [fderiv_of_notMem_tsupport ℝ hx, zero_apply,zero_smul]
  · by_cases hx : x ∈ tsupport ψ
    · have hn := hnear x hx
      simp only [hn.fderiv_eq, hn.self_of_nhds]
    · simp only [image_eq_zero_of_notMem_tsupport hx,zero_smul]

variable [TopologicalSpace.SeparableSpace H]

private theorem radialCoefficient_memLp (k : SphIdx) {f : Phys → H} (hs : StronglyMeasurable f)
    (hf : MemLp f 2 (volume : Measure Phys)) :
    MemLp (fun x : Phys => angCoeff k f ‖x‖) 2 (volume : Measure Phys) := by
  let h := stronglyMeasurable_angCoeff k hs
  apply (memLp_two_iff_lintegral (h.comp_measurable measurable_norm).aestronglyMeasurable).mpr
  change (∫⁻ x : MixedSobolev.PartialWaveSpace 0, ‖angCoeff k f ‖x‖‖ₑ^2) < (⊤ : ℝ≥0∞)
  rw [partialWave_lintegral_radial 0 (h.eNorm.pow_const 2)]
  exact ENNReal.mul_lt_top (partialWaveArea_ne_top 0).lt_top (partialWave_coefficient_weighted_lt_top k hs hf)

private theorem invRadius_radialCoefficient_memLp (k : SphIdx) {f : Phys → H} {g : Fin 3 → Phys → H}
    (hs : StronglyMeasurable f) (hf : MemLp f 2 (volume : Measure Phys))
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys)) (hw : HasHilbertWeakGradient f g) :
    MemLp (fun x : Phys => ‖x‖⁻¹ • angCoeff k f ‖x‖) 2 (volume : Measure Phys) := by
  have hs' : StronglyMeasurable (fun r : ℝ => r⁻¹ • angCoeff k f r) :=
    measurable_id.inv.stronglyMeasurable.smul (stronglyMeasurable_angCoeff k hs)
  apply (memLp_two_iff_lintegral (hs'.comp_measurable measurable_norm).aestronglyMeasurable).mpr
  change (∫⁻ x : MixedSobolev.PartialWaveSpace 0, ‖‖x‖⁻¹ • angCoeff k f ‖x‖‖ₑ^2) < (⊤ : ℝ≥0∞)
  rw [partialWave_lintegral_radial 0 (hs'.eNorm.pow_const 2)]
  apply ENNReal.mul_lt_top (partialWaveArea_ne_top 0).lt_top
  refine (lintegral_congr_ae ?_).trans_lt (partialWave_coefficient_hardy_lt_top k hs hf hg hw)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  rw [eNorm_smul, mul_pow, ← mul_assoc]
  have hm : ‖r⁻¹‖ₑ = ENNReal.ofReal r⁻¹ := by rw [←ofReal_norm,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [hm, ←ENNReal.ofReal_pow (by positivity), ←ENNReal.ofReal_mul (by positivity)]
  simp [hr.ne']

theorem radialCoefficient_weakGradient (k : SphIdx) {f : Phys → H} {g : Fin 3 → Phys → H}
    (hs : StronglyMeasurable f) (hgS : ∀ j, StronglyMeasurable (g j))
    (hf : MemLp f 2 (volume : Measure Phys)) (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient f g) :
    HasHilbertWeakGradient (fun x : Phys => angCoeff k f ‖x‖)
      (fun j x => (x j/‖x‖) • angCoeff k (radialGradientField g) ‖x‖) := by
  apply hasHilbertWeakGradientN_three_iff.mp
  exact partialWave_hasHilbertWeakGradient 0 (radialCoefficient_memLp k hs hf)
    (radialCoefficient_memLp k (stronglyMeasurable_radialGradientField hgS) (radialGradientField_memLp hg))
    (angCoeff_radial_weak hf hg hw k)

/-- Cartesian gradient of a single separated spherical mode of a H¹ column. -/
def angularModeGradient (k : SphIdx) (f : Phys → H) (g : Fin 3 → Phys → H) (j : Fin 3) (x : Phys) : H :=
  (fderiv ℝ (unitHarmonic k) x (EuclideanSpace.single j (1:ℝ))) • angCoeff k f ‖x‖ +
    unitHarmonic k x • ((x j/‖x‖) • angCoeff k (radialGradientField g) ‖x‖)

/-- The H¹ domain contains each angular mode. Only the original Cartesian H¹
norm and the three-dimensional Hardy inequality are used near the singular angular centre. -/
theorem angularMode_memH1 (k : SphIdx) (u : Lp H 2 (volume : Measure Phys))
    (g : Fin 3 → Lp H 2 (volume : Measure Phys))
    (hw : HasHilbertWeakGradient u (fun j x => g j x)) :
    MemLp (fun x : Phys => unitHarmonic k x • angCoeff k u ‖x‖) 2 (volume : Measure Phys) ∧
    (∀ j, MemLp (angularModeGradient k u (fun i x => g i x) j) 2 (volume : Measure Phys)) ∧
    HasHilbertWeakGradient (fun x => unitHarmonic k x • angCoeff k u ‖x‖)
      (angularModeGradient k u (fun i x => g i x)) := by
  let G (j : Fin 3) (x : Phys) := g j x
  let a (x : Phys) := angCoeff k u ‖x‖
  let b (x : Phys) := angCoeff k (radialGradientField G) ‖x‖
  have ha : MemLp a 2 (volume : Measure Phys) := radialCoefficient_memLp k (Lp.stronglyMeasurable u) (Lp.memLp u)
  have hb : MemLp b 2 (volume : Measure Phys) := radialCoefficient_memLp k
    (stronglyMeasurable_radialGradientField (fun j => Lp.stronglyMeasurable (g j)))
    (radialGradientField_memLp (fun j => Lp.memLp (g j)))
  have hari : MemLp (fun x : Phys => ‖x‖⁻¹ • a x) 2 (volume : Measure Phys) :=
    invRadius_radialCoefficient_memLp k (Lp.stronglyMeasurable u) (Lp.memLp u) (fun j => Lp.memLp (g j)) hw
  obtain ⟨C,hC,hbound⟩ := unitHarmonic_bounds k
  have hmχ : MemLp (unitHarmonic k) ∞ (volume : Measure Phys) := by
    refine memLp_top_of_bound ((continuous_Yk k).measurable.comp measurable_unitDir).aestronglyMeasurable C ?_
    filter_upwards [volume.ae_ne (0 : Phys)] with x hx
    exact (hbound x hx).1
  have hmode : MemLp (fun x => unitHarmonic k x • a x) 2 (volume : Measure Phys) := hmχ.smul ha
  have hd (j : Fin 3) : MemLp (angularModeGradient k u G j) 2 (volume : Measure Phys) := by
    let v := EuclideanSpace.single j (1:ℝ)
    let z := fun x => fderiv ℝ (unitHarmonic k) x v
    have hzm : Measurable z := by
      apply measurable_of_continuousOn_compl_singleton 0
      intro x (hx : x ≠ 0)
      exact (((unitHarmonic_smooth k hx).continuousAt_fderiv (by simp)).clm_apply
        (continuousAt_const (y := v))).continuousWithinAt
    have hs : MemLp (fun x => z x • a x) 2 (volume : Measure Phys) := by
      refine hari.of_le_mul (hzm.aestronglyMeasurable.smul ha.aestronglyMeasurable) (c := C*‖v‖) ?_
      filter_upwards [volume.ae_ne (0 : Phys)] with x hx
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
      have h := mul_le_mul_of_nonneg_right ((hbound x hx).2 v) (norm_nonneg (a x))
      calc _ ≤ C*‖x‖⁻¹*‖v‖*‖a x‖ := h
           _ = _ := by ring
    exact hs.add (hmχ.smul (r := 2) (partialWave_radialGradient_memLp (n := 3) hb j))
  refine ⟨hmode,hd,?_⟩
  apply angular_punctured_smul ha (partialWave_radialGradient_memLp (n := 3) hb)
    (radialCoefficient_weakGradient k (Lp.stronglyMeasurable u) (fun j => Lp.stronglyMeasurable (g j))
      (Lp.memLp u) (fun j => Lp.memLp (g j)) hw) _ (fun _ => unitHarmonic_smooth k) hmode hd

end ThermalCrystals.Ground.ColumnRegularity
