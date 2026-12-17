import ThermalCrystals.Uniqueness.CellIntegrals
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ContDiff ComplexConjugate
noncomputable section
namespace ThermalCrystals.Uniqueness

theorem cutoff_derivative_apply {χ : Phys → ℝ} {φ : Phys → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ) (x : Phys) (j : Fin 3) :
    fderiv ℝ (fun y => χ y • φ y) x (EuclideanSpace.single j 1) =
      χ x • fderiv ℝ φ x (EuclideanSpace.single j 1) +
        (fderiv ℝ χ x (EuclideanSpace.single j 1)) • φ x := by
  have hd := ((hχ.differentiable (by simp) x).hasFDerivAt).smul
    ((hφ.differentiable (by simp) x).hasFDerivAt)
  change (fderiv ℝ (χ • φ) x) _ = _
  rw [hd.fderiv]
  simp

/-- Multiplication by a physical cutoff has the expected finite mass estimate,
with genuine global integrability and explicit cell covering multiplicity. -/
theorem cutoff_mass_le (L : Lattice) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (s : Finset (Fin 3 → ℤ)) (hcover : tsupport χ ⊆ ⋃ m ∈ s, fromCoord L '' cellCube m)
    {f : Cell → ℂ} (hfm : Measurable f) (hf : MemLp f 2 μcell)
    (hφ : ContDiff ℝ ∞ (L.lift f)) :
    Integrable (fun x => ‖χ x • L.lift f x‖ ^ 2) volume ∧
      (∫ x, ‖χ x • L.lift f x‖ ^ 2) ≤
        (s.card : ℝ) * L.vol * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  have hψ := hχ.smul hφ
  have hψc : HasCompactSupport (fun x => χ x • L.lift f x) := hc.smul_right
  have hi : Integrable (fun x => ‖χ x • L.lift f x‖ ^ 2) volume :=
    (hψ.continuous.memLp_of_hasCompactSupport hψc).integrable_norm_pow (by decide : 2 ≠ 0)
  have hK := integral_lift_cover_le L s hcover (hfm.norm.pow_const 2)
    (hf.integrable_norm_pow (by decide : 2 ≠ 0)) (fun _ => sq_nonneg _)
  change IntegrableOn (fun x => ‖L.lift f x‖ ^ 2) (tsupport χ) volume ∧
    (∫ x in tsupport χ, ‖L.lift f x‖ ^ 2) ≤ _ at hK
  have he : (∫ x in tsupport χ, ‖χ x • L.lift f x‖ ^ 2) =
      ∫ x, ‖χ x • L.lift f x‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  refine ⟨hi, ?_⟩
  rw [← he]
  refine (integral_mono_ae hi.restrict hK.1 (Eventually.of_forall fun x => ?_)).trans hK.2
  change ‖χ x • L.lift f x‖ ^ 2 ≤ ‖L.lift f x‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχb x).1, mul_pow]
  have hh : χ x ^ 2 ≤ 1 := by nlinarith [(hχb x).1,(hχb x).2]
  simpa using mul_le_mul_of_nonneg_right hh (sq_nonneg ‖L.lift f x‖)

/-- Pointwise cutoff gradient estimate with the actual physical directional
derivatives. -/
theorem cutoff_derivative_sq_le {χ : Phys → ℝ} {φ : Phys → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hφ : ContDiff ℝ ∞ φ)
    (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ χ x‖ ≤ B) (x : Phys) (j : Fin 3) :
    ‖fderiv ℝ (fun y => χ y • φ y) x (EuclideanSpace.single j 1)‖ ^ 2 ≤
      2 * ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ ^ 2 + 2 * B ^ 2 * ‖φ x‖ ^ 2 := by
  have hdχ : ‖fderiv ℝ χ x (EuclideanSpace.single j 1)‖ ≤ B := by
    have hh := (fderiv ℝ χ x).le_opNorm (EuclideanSpace.single j 1)
    have ht := hh.trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
    simpa using ht
  have haχ : ‖χ x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hχb x).1]; exact (hχb x).2
  have hn : ‖fderiv ℝ (fun y => χ y • φ y) x (EuclideanSpace.single j 1)‖ ≤
      ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ + B * ‖φ x‖ := by
    rw [cutoff_derivative_apply hχ hφ]
    calc
      _ ≤ ‖χ x • fderiv ℝ φ x (EuclideanSpace.single j 1)‖ +
          ‖(fderiv ℝ χ x (EuclideanSpace.single j 1)) • φ x‖ := norm_add_le _ _
      _ = ‖χ x‖ * ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ +
          ‖fderiv ℝ χ x (EuclideanSpace.single j 1)‖ * ‖φ x‖ := by rw [norm_smul,norm_smul]
      _ ≤ 1 * ‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ + B * ‖φ x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right haχ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hdχ (norm_nonneg _))
      _ = _ := by ring
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖fderiv ℝ φ x (EuclideanSpace.single j 1)‖ - B * ‖φ x‖)]

/-- Each physical gradient component of a cutoff periodic vector is globally
integrable, with a finite cell estimate. -/
theorem cutoff_gradient_component_le (L : Lattice) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖fderiv ℝ χ x‖ ≤ B)
    (s : Finset (Fin 3 → ℤ)) (hcover : tsupport χ ⊆ ⋃ m ∈ s, fromCoord L '' cellCube m)
    {f g : Cell → ℂ} (hfm : Measurable f) (hf : MemLp f 2 μcell)
    (hgm : Measurable g) (hg : MemLp g 2 μcell)
    (hφ : ContDiff ℝ ∞ (L.lift f)) (j : Fin 3)
    (hd : ∀ x, fderiv ℝ (L.lift f) x (EuclideanSpace.single j 1) = L.lift g x) :
    Integrable (fun x => ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2) volume ∧
      (∫ x, ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2) ≤
        2 * ((s.card : ℝ) * L.vol) * (∫ θ, ‖g θ‖ ^ 2 ∂μcell) +
          2 * B ^ 2 * ((s.card : ℝ) * L.vol) * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  have hcore := Inputs.euclideanFreeFormVector_of_core (hχ.smul hφ) hc.smul_right
  have hi : Integrable (fun x => ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2) volume :=
    (hcore.2.1 j).integrable_norm_pow (by decide : 2 ≠ 0)
  have hKf := integral_lift_cover_le L s hcover (hfm.norm.pow_const 2)
    (hf.integrable_norm_pow (by decide : 2 ≠ 0)) (fun _ => sq_nonneg _)
  have hKg := integral_lift_cover_le L s hcover (hgm.norm.pow_const 2)
    (hg.integrable_norm_pow (by decide : 2 ≠ 0)) (fun _ => sq_nonneg _)
  change IntegrableOn (fun x => ‖L.lift f x‖ ^ 2) (tsupport χ) volume ∧
    (∫ x in tsupport χ, ‖L.lift f x‖ ^ 2) ≤ _ at hKf
  change IntegrableOn (fun x => ‖L.lift g x‖ ^ 2) (tsupport χ) volume ∧
    (∫ x in tsupport χ, ‖L.lift g x‖ ^ 2) ≤ _ at hKg
  have he : (∫ x in tsupport χ,
      ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2) =
      ∫ x, ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [cutoff_derivative_apply hχ hφ, image_eq_zero_of_notMem_tsupport hx,
        fderiv_of_notMem_tsupport ℝ hx]
      simp
  have hi1 : IntegrableOn (fun x => 2 * ‖L.lift g x‖ ^ 2) (tsupport χ) volume := hKg.1.const_mul 2
  have hi2 : IntegrableOn (fun x => 2 * B ^ 2 * ‖L.lift f x‖ ^ 2) (tsupport χ) volume := hKf.1.const_mul (2*B^2)
  have hb : (∫ x in tsupport χ,
      ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2) ≤
      2 * (∫ x in tsupport χ, ‖L.lift g x‖ ^ 2) +
        2 * B ^ 2 * (∫ x in tsupport χ, ‖L.lift f x‖ ^ 2) := by
    calc
      _ ≤ ∫ x in tsupport χ, (2 * ‖L.lift g x‖ ^ 2 + 2 * B ^ 2 * ‖L.lift f x‖ ^ 2) := by
        apply integral_mono_ae hi.restrict (hi1.add hi2)
        filter_upwards with x
        have ht := cutoff_derivative_sq_le hχ hφ hχb hB x j
        rw [hd x] at ht
        exact ht
      _ = _ := by rw [integral_add hi1 hi2,integral_const_mul,integral_const_mul]
  refine ⟨hi, ?_⟩
  rw [← he]
  calc
    _ ≤ _ := hb
    _ ≤ 2 * (((s.card : ℝ) * L.vol) * (∫ θ, ‖g θ‖ ^ 2 ∂μcell)) +
        2 * B ^ 2 * (((s.card : ℝ) * L.vol) * (∫ θ, ‖f θ‖ ^ 2 ∂μcell)) :=
      add_le_add (mul_le_mul_of_nonneg_left hKg.2 (by norm_num))
        (mul_le_mul_of_nonneg_left hKf.2 (by positivity))
    _ = _ := by ring

/-- Summing the three physical cutoff components preserves the half-gradient
normalization and all global component integrability witnesses. -/
theorem cutoff_half_gradient_le (L : Lattice) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, ‖fderiv ℝ χ x‖ ≤ B)
    (s : Finset (Fin 3 → ℤ)) (hcover : tsupport χ ⊆ ⋃ m ∈ s, fromCoord L '' cellCube m)
    {f : Cell → ℂ} {g : Fin 3 → Cell → ℂ}
    (hfm : Measurable f) (hf : MemLp f 2 μcell)
    (hgm : ∀ j, Measurable (g j)) (hg : ∀ j, MemLp (g j) 2 μcell)
    (hφ : ContDiff ℝ ∞ (L.lift f))
    (hd : ∀ x j, fderiv ℝ (L.lift f) x (EuclideanSpace.single j 1) = L.lift (g j) x) :
    (∀ j, Integrable (fun x =>
      ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2) volume) ∧
      (1/2 : ℝ) * (∑ j : Fin 3, (∫ x,
        ‖fderiv ℝ (fun y => χ y • L.lift f y) x (EuclideanSpace.single j 1)‖ ^ 2)) ≤
      2 * ((s.card : ℝ) * L.vol) * ((1/2 : ℝ) * (∑ j : Fin 3, (∫ θ, ‖g j θ‖ ^ 2 ∂μcell))) +
        3 * B ^ 2 * ((s.card : ℝ) * L.vol) * (∫ θ, ‖f θ‖ ^ 2 ∂μcell) := by
  have hh := fun j => cutoff_gradient_component_le L hχ hc hχb hB0 hB s hcover
    hfm hf (hgm j) (hg j) hφ j (fun x => hd x j)
  refine ⟨fun j => (hh j).1, ?_⟩
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ => (hh j).2)
  have ht := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1/2)
  refine ht.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end ThermalCrystals.Uniqueness
