module

public import ThermalCrystals.Ground.AngularFormPair
public import ThermalCrystals.Ground.MultiplierForms

/-! # Hardy absorption of both tag poles in the joint field test -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The product of the Lebesgue measures of the two tag coordinates. -/
abbrev pairVolume := (volume : Measure Phys).prod (volume : Measure Phys)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem tag_right_mem {f : Phys × Phys → H} (h : MemLp f 2 pairVolume) :
    ∀ᵐ x ∂(volume : Measure Phys), MemLp (fun y => f (x,y)) 2 (volume : Measure Phys) := by
  have i := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  filter_upwards [i.prod_right_ae,h.aestronglyMeasurable.prodMk_left] with x hi hm
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

private theorem right_hardy (c : Phys) {f : Phys × Phys → H} {g : Fin 3 → Phys × Phys → H}
    (hf : MemLp f 2 pairVolume) (hg : ∀ j, MemLp (g j) 2 pairVolume)
    (hw : ∀ᵐ x ∂(volume : Measure Phys), HasHilbertWeakGradient (fun y => f (x,y)) (fun j y => g j (x,y))) :
    (∫⁻ z : Phys × Phys, ENNReal.ofReal (‖f z‖^2/‖z.2-c‖^2) ∂pairVolume) ≤
      4*∫⁻ z : Phys × Phys, ∑ j, ‖g j z‖ₑ^2 ∂pairVolume := by
  have ml : AEMeasurable (fun z : Phys × Phys => ‖f z‖^2/‖z.2-c‖^2) pairVolume := (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).div
    ((measurable_snd.sub measurable_const).norm.pow_const 2).aemeasurable
  have mr := Finset.aemeasurable_fun_sum Finset.univ (fun i _ => (hg i).aestronglyMeasurable.eNorm.pow_const 2)
  rw [lintegral_prod _ ml.ennreal_ofReal,lintegral_prod _ mr,←lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [tag_right_mem hf,ae_all_iff.mpr (fun j => tag_right_mem (hg j)),hw] with x h hs w
  exact hardy_hilbert c h hs w

/-- The two inverse-square integrals are controlled separately by the
corresponding three partial gradients. Both inequalities follow by slicing the
joint volume, with no vanishing assumption at either tag. -/
theorem joint_tag_hardyAt (c R : Phys) {f : Phys × Phys → H} {gx gy : Fin 3 → Phys × Phys → H}
    (hf : MemLp f 2 (volume : Measure (Phys × Phys))) (hx : ∀ j, MemLp (gx j) 2 (volume : Measure (Phys × Phys)))
    (hy : ∀ j, MemLp (gy j) 2 (volume : Measure (Phys × Phys)))
    (wx : ∀ᵐ y ∂(volume : Measure Phys), HasHilbertWeakGradient (fun x => f (x,y)) (fun j x => gx j (x,y)))
    (wy : ∀ᵐ x ∂(volume : Measure Phys), HasHilbertWeakGradient (fun y => f (x,y)) (fun j y => gy j (x,y))) :
    (∫⁻ z : Phys × Phys, ENNReal.ofReal (‖f z‖^2/‖z.1-c‖^2)) ≤ 4*∫⁻ z : Phys × Phys, ∑ j, ‖gx j z‖ₑ^2 ∧
    (∫⁻ z : Phys × Phys, ENNReal.ofReal (‖f z‖^2/‖z.2-R‖^2)) ≤ 4*∫⁻ z : Phys × Phys, ∑ j, ‖gy j z‖ₑ^2 := by
  refine ⟨?_,right_hardy R hf hy wy⟩
  have hs : MemLp (fun z : Phys × Phys => f z.swap) 2 pairVolume := hf.comp_measurePreserving Measure.measurePreserving_swap
  have hgs (j) : MemLp (fun z : Phys × Phys => gx j z.swap) 2 pairVolume := (hx j).comp_measurePreserving Measure.measurePreserving_swap
  have h := right_hardy c hs hgs wx
  have l := lintegral_prod_swap (μ := (volume : Measure Phys)) (ν := volume) (fun z : Phys × Phys => ENNReal.ofReal (‖f z‖^2/‖z.1-c‖^2))
  have r := lintegral_prod_swap (μ := (volume : Measure Phys)) (ν := volume) (fun z : Phys × Phys => ∑ j, ‖gx j z‖ₑ^2)
  exact l ▸ r ▸ h

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem mass_pole_of_hardy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → H} {g : Fin 3 → Ω → H} (hf : MemLp f 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (r : Ω → ℝ) (hm : Measurable r) (hn : ∀ x, 0 ≤ r x)
    (hardy : (∫⁻ x, ENNReal.ofReal (‖f x‖^2/r x^2) ∂μ) ≤ 4*∫⁻ x, ∑ j, ‖g j x‖ₑ^2 ∂μ) :
    Integrable (fun x => ‖f x‖^2/r x) μ ∧
    (∫ x, ‖f x‖^2/r x ∂μ) ≤ 2*Real.sqrt (∫ x, ∑ j, ‖g j x‖^2 ∂μ)*Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  let K := ∫ x, ∑ j, ‖g j x‖^2 ∂μ
  have hK : 0 ≤ K := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ki : Integrable (fun x => ∑ j, ‖g j x‖^2) μ :=
    integrable_finsetSum _ fun j _ => (memLp_two_iff_integrable_sq_norm (hg j).aestronglyMeasurable).mp (hg j)
  have ke : (∫⁻ x, ∑ j, ‖g j x‖ₑ^2 ∂μ) = ENNReal.ofReal K := by
    rw [ofReal_integral_eq_lintegral_ofReal ki (.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    apply lintegral_congr
    intro x
    simp only [ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
  rw [ke,←ENNReal.ofReal_ofNat (n := 4),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)] at hardy
  let p := fun x => ‖f x‖/r x
  have pm : AEStronglyMeasurable p μ := (hf.aestronglyMeasurable.norm.aemeasurable.div hm.aemeasurable).aestronglyMeasurable
  have hi : (∫⁻ x, ‖p x‖ₑ^2 ∂μ) ≤ ENNReal.ofReal (4*K) := by
    convert hardy using 1
    apply lintegral_congr
    intro x
    rw [←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
    simp only [p,div_pow]
  have hp := (memLp_two_iff_lintegral pm).mpr (hi.trans_lt ENNReal.ofReal_lt_top)
  have ip : Integrable (fun x => (p x)^2) μ := (memLp_two_iff_integrable_sq pm).mp hp
  have sq : (∫ x, (p x)^2 ∂μ) ≤ 4*K := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hK)).mp
    rw [ofReal_integral_eq_lintegral_ofReal ip (.of_forall fun _ => sq_nonneg _)]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _),p,div_pow] using hardy
  have aeq (x : Ω) : p x*‖f x‖ = ‖f x‖^2/r x := by dsimp [p]; ring
  have c := angular_integral_cauchy hp hf.norm (.of_forall fun x => div_nonneg (norm_nonneg _) (hn x))
    (.of_forall fun x => norm_nonneg _)
  change (∫ x, p x*‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, p x^2 ∂μ)*Real.sqrt (∫ x, ‖f x‖^2 ∂μ) at c
  simp_rw [aeq] at c
  refine ⟨(hp.integrable_mul hf.norm).congr (.of_forall aeq),c.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt sq).trans_eq
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num [K]

/-- Real energy bound for the sum of both Coulomb poles, including zero
charges. The common mass and the full six-component gradient are those of the
same joint column. -/
theorem joint_tag_poleAt (c R : Phys) {f : Phys × Phys → H} {gx gy : Fin 3 → Phys × Phys → H}
    (hf : MemLp f 2 (volume : Measure (Phys × Phys))) (hx : ∀ j, MemLp (gx j) 2 (volume : Measure (Phys × Phys)))
    (hy : ∀ j, MemLp (gy j) 2 (volume : Measure (Phys × Phys)))
    (wx : ∀ᵐ y ∂(volume : Measure Phys), HasHilbertWeakGradient (fun x => f (x,y)) (fun j x => gx j (x,y)))
    (wy : ∀ᵐ x ∂(volume : Measure Phys), HasHilbertWeakGradient (fun y => f (x,y)) (fun j y => gy j (x,y)))
    {Z₁ Z₂ : ℝ} (h₁ : 0 ≤ Z₁) (h₂ : 0 ≤ Z₂) :
    Integrable (fun z : Phys × Phys => Z₁*(‖f z‖^2/‖z.1-c‖)+Z₂*(‖f z‖^2/‖z.2-R‖)) volume ∧
    (∫ z : Phys × Phys, Z₁*(‖f z‖^2/‖z.1-c‖)+Z₂*(‖f z‖^2/‖z.2-R‖)) ≤
      2*(Z₁+Z₂)*Real.sqrt ((∫ z, ∑ j, ‖gx j z‖^2)+(∫ z, ∑ j, ‖gy j z‖^2))*Real.sqrt (∫ z, ‖f z‖^2) := by
  obtain ⟨H₁,H₂⟩ := joint_tag_hardyAt c R hf hx hy wx wy
  obtain ⟨i₁,b₁⟩ := mass_pole_of_hardy hf hx (fun z => ‖z.1-c‖) (measurable_fst.sub measurable_const).norm (fun _ => norm_nonneg _) H₁
  obtain ⟨i₂,b₂⟩ := mass_pole_of_hardy hf hy (fun z => ‖z.2-R‖) (measurable_snd.sub measurable_const).norm (fun _ => norm_nonneg _) H₂
  refine ⟨(i₁.const_mul _).add (i₂.const_mul _),?_⟩
  rw [integral_add (i₁.const_mul Z₁) (i₂.const_mul Z₂),integral_const_mul,integral_const_mul]
  let K := (∫ z, ∑ j, ‖gx j z‖^2)+(∫ z, ∑ j, ‖gy j z‖^2)
  have A : 0 ≤ ∫ z, ∑ j, ‖gx j z‖^2 := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have B : 0 ≤ ∫ z, ∑ j, ‖gy j z‖^2 := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have up := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := ∫ z, ∑ j, ‖gx j z‖^2) B)
  have vp := Real.sqrt_le_sqrt (le_add_of_nonneg_left (a := ∫ z, ∑ j, ‖gy j z‖^2) A)
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left up (by norm_num : (0:ℝ) ≤ 2))
    (Real.sqrt_nonneg (∫ z, ‖f z‖^2))
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vp (by norm_num : (0:ℝ) ≤ 2))
    (Real.sqrt_nonneg (∫ z, ‖f z‖^2))
  exact (add_le_add (mul_le_mul_of_nonneg_left (b₁.trans h₃) h₁)
    (mul_le_mul_of_nonneg_left (b₂.trans h₄) h₂)).trans_eq (by ring)

end ThermalCrystals.Ground.ColumnRegularity
