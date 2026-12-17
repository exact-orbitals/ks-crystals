import ThermalCrystals.Ground.TwoHoleDifferenceQuotientLimit
import ThermalCrystals.Ground.TwoHoleDifferenceQuotientBound
import ThermalCrystals.Ground.TwoHoleTailYShift

/-!
# Difference quotients and weak y-derivatives

The columns of the two-hole tail are `L²` functions of `x` with values in `L²_y(B)`.

`slice_diffQuot_le`: a weak y-derivative in `L²_x(L²_y)` bounds every difference quotient by its
`L²_x(L²_y)` mass.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

theorem yShift_eq_shift (c : Phys) (f : Lp B 2 μ) : TransverseDomain.yShift c f = DifferenceQuotientLimit.shift c f :=
  Lp.ext ((TransverseDomain.yShift_ae c f).trans (DifferenceQuotientLimit.shift_ae c f).symm)

/-- The pairing of a test vector `φ ⊗ b` with an `L²` vector. -/
theorem inner_tvec (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (b : B) (v : Lp B 2 μ) :
    ⟪DifferenceQuotientLimit.tvec φ hφ hc b, v⟫_ℂ = ⟪b, ∫ y, φ y • v y⟫_ℂ := by
  have hi : Integrable (fun y => φ y • v y) μ :=
    ((Lp.memLp v).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  rw [L2.inner_def, ← integral_inner hi]
  refine integral_congr_ae ?_
  filter_upwards [DifferenceQuotientLimit.tvec_ae φ hφ hc b] with y hy
  rw [hy, DifferenceQuotientLimit.inner_rsmul_left, DifferenceQuotientLimit.inner_rsmul_right]

theorem fderiv_apply_contDiff {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (e : Phys) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ φ y e) :=
  (contDiff_infty_iff_fderiv.1 hφ).2.clm_apply contDiff_const

/-- The difference quotients of a test vector `φ ⊗ b` are bounded by `‖∂_e φ ⊗ b‖` (DifferenceQuotientBound). -/
theorem tvec_diffQuot_le (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (b : B) (e : Phys)
    (h : ℝ) (hh : h ≠ 0) :
    ‖h⁻¹ • (DifferenceQuotientLimit.shift (-(h • e)) (DifferenceQuotientLimit.tvec φ hφ hc b) - DifferenceQuotientLimit.tvec φ hφ hc b)‖ ≤
      ‖DifferenceQuotientLimit.tvec (fun y => fderiv ℝ φ y e) (fderiv_apply_contDiff hφ e) (hc.fderiv_apply ℝ e) b‖ := by
  set T := DifferenceQuotientLimit.tvec φ hφ hc b
  set T' := DifferenceQuotientLimit.tvec (fun y => fderiv ℝ φ y e) (fderiv_apply_contDiff hφ e) (hc.fderiv_apply ℝ e) b
  have hu : MemLp (fun y => φ y • b) 2 μ :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hdc : Continuous (fun y => fderiv ℝ φ y e) := (fderiv_apply_contDiff hφ e).continuous
  have hg : MemLp (fun y => fderiv ℝ φ y e • b) 2 μ :=
    (hdc.smul continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.intro (hc.fderiv_apply ℝ e) fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
  have hw : ∀ ψ : Phys → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ y, fderiv ℝ ψ y e • (φ y • b) = -∫ y, ψ y • (fderiv ℝ φ y e • b) := by
    intro ψ hψ hψc
    have hdψ : Continuous (fun y => fderiv ℝ ψ y e) := (fderiv_apply_contDiff hψ e).continuous
    have dg (y : Phys) : fderiv ℝ (fun z => φ z • b) y e = fderiv ℝ φ y e • b := by
      rw [fderiv_smul_const ((hφ.differentiable (by simp)) y)]
      rfl
    have i1 : Integrable (fun y => fderiv ℝ ψ y e • (φ y • b)) μ :=
      (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hdψ (hψc.fderiv_apply ℝ e)
    have i2 : Integrable (fun y => ψ y • fderiv ℝ (fun z => φ z • b) y e) μ := by
      simp only [dg]
      exact (hg.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have i3 : Integrable (fun y => ψ y • (φ y • b)) μ :=
      (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have ibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) i1 i2 i3
      (fun y _ => hψ.differentiable (by simp) y)
      (fun y _ => ((hφ.differentiable (by simp)) y).smul_const b)
    simp only [dg] at ibp
    rw [ibp, neg_neg]
  have k7 := DifferenceQuotientBound.diffQuot_le hu (hdc.smul continuous_const).stronglyMeasurable hg e (-h) (neg_ne_zero.2 hh) hw
  have nT : ‖h⁻¹ • (DifferenceQuotientLimit.shift (-(h • e)) T - T)‖^2 =
      ∫ y, ‖(-h)⁻¹ • ((φ (y + -h • e) • b) - φ y • b)‖^2 := by
    rw [← DifferenceQuotientLimit.integral_norm_sq]
    have hq := (measurePreserving_add_right μ (-(h • e))).quasiMeasurePreserving.ae_eq_comp
      (DifferenceQuotientLimit.tvec_ae φ hφ hc b)
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul h⁻¹ (DifferenceQuotientLimit.shift (-(h • e)) T - T),
      Lp.coeFn_sub (DifferenceQuotientLimit.shift (-(h • e)) T) T, DifferenceQuotientLimit.shift_ae (-(h • e)) T, DifferenceQuotientLimit.tvec_ae φ hφ hc b, hq]
      with y h1 h2 h3 h4 h5
    rw [h1]
    simp only [Pi.smul_apply, h2, Pi.sub_apply, h3]
    have h4' : T y = φ y • b := h4
    have h5' : T (y + -(h • e)) = φ (y + -(h • e)) • b := h5
    rw [h5', h4', inv_neg, neg_smul, norm_neg, neg_smul]
  have nT' : ‖T'‖^2 = ∫ y, ‖fderiv ℝ φ y e • b‖^2 := by
    rw [← DifferenceQuotientLimit.integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [DifferenceQuotientLimit.tvec_ae (fun y => fderiv ℝ φ y e) (fderiv_apply_contDiff hφ e) (hc.fderiv_apply ℝ e) b]
      with y hy
    rw [hy]
  have sq : ‖h⁻¹ • (DifferenceQuotientLimit.shift (-(h • e)) T - T)‖^2 ≤ ‖T'‖^2 := by
    rw [nT, nT']; exact k7
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 sq

omit [CompleteSpace B] in
/-- Vectors with the same pairing against a dense sequence are equal. -/
theorem eq_of_inner_dense [TopologicalSpace.SeparableSpace B] {s : ℕ → B} (hs : DenseRange s) {v w : B}
    (h : ∀ n, ⟪s n, v⟫_ℂ = ⟪s n, w⟫_ℂ) : v = w := by
  have e : (fun b : B => ⟪b, v⟫_ℂ) = fun b => ⟪b, w⟫_ℂ :=
    Continuous.ext_on hs (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
      (by rintro _ ⟨n, rfl⟩; exact h n)
  exact ext_inner_left ℂ fun b => congrFun e b

/-- Weak convergence passes through a bounded operator. -/
theorem weak_comp_tendsto {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] (d : ℕ → X) (G : X)
    (hlim : ∀ f : X, Tendsto (fun k => ⟪d k, f⟫_ℂ) atTop (𝓝 ⟪G, f⟫_ℂ)) (a : X →L[ℂ] Y) (θ : Y) :
    Tendsto (fun k => ⟪θ, a (d k)⟫_ℂ) atTop (𝓝 ⟪θ, a G⟫_ℂ) := by
  have := (Complex.continuous_conj.tendsto _).comp (hlim (ContinuousLinearMap.adjoint a θ))
  rw [inner_conj_symm, ContinuousLinearMap.adjoint_inner_left] at this
  refine this.congr fun k => ?_
  simp only [Function.comp_apply, inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]

omit [CompleteSpace B] in
/-- Dominated convergence for the pairing of an `L²_x(L²_y)` column with a bounded, weakly
convergent sequence of `L²_y` vectors, tested against `θ ∈ L²_x`. -/
theorem pairing_tendsto (W : Lp (Lp B 2 μ) 2 μ) (θ : Lp ℂ 2 μ) (Th : ℕ → Lp B 2 μ) (T' : Lp B 2 μ) {C : ℝ}
    (hC : ∀ k, ‖Th k‖ ≤ C) (hT : ∀ v : Lp B 2 μ, Tendsto (fun k => ⟪Th k, v⟫_ℂ) atTop (𝓝 ⟪T', v⟫_ℂ)) :
    Tendsto (fun k => ∫ x, (starRingEnd ℂ) (θ x) * ⟪Th k, W x⟫_ℂ) atTop
      (𝓝 (∫ x, (starRingEnd ℂ) (θ x) * ⟪T', W x⟫_ℂ)) := by
  have bound (k : ℕ) : ∀ᵐ x ∂μ, ‖(starRingEnd ℂ) (θ x) * ⟪Th k, W x⟫_ℂ‖ ≤ ‖θ x‖ * (C * ‖W x‖) := by
    filter_upwards with x
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) (norm_nonneg _)
  have ibound : Integrable (fun x => ‖θ x‖ * (C * ‖W x‖)) μ := by
    have := ((Lp.memLp θ).norm.integrable_mul (Lp.memLp W).norm).const_mul C
    refine this.congr (.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have meas (k : ℕ) : AEStronglyMeasurable (fun x => (starRingEnd ℂ) (θ x) * ⟪Th k, W x⟫_ℂ) μ :=
    ((Lp.aestronglyMeasurable θ).star).mul
      ((innerSL ℂ (Th k)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable W))
  have point : ∀ᵐ x ∂μ, Tendsto (fun k => (starRingEnd ℂ) (θ x) * ⟪Th k, W x⟫_ℂ) atTop
      (𝓝 ((starRingEnd ℂ) (θ x) * ⟪T', W x⟫_ℂ)) :=
    .of_forall fun x => (hT (W x)).const_mul _
  exact tendsto_integral_of_dominated_convergence _ meas ibound bound point

omit [CompleteSpace B] in
/-- The pairing of an `L²_x(L²_y)` column with a fixed `L²_y` vector, as an `L²_x` function. -/
theorem exists_pairing_op (T : Lp B 2 μ) :
    ∃ a : Lp (Lp B 2 μ) 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ v, ⇑(a v) =ᵐ[μ] fun x => ⟪T, v x⟫_ℂ := by
  have hFact : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  refine ⟨(innerSL ℂ T).compLpL 2 μ, fun v => ?_⟩
  filter_upwards [(innerSL ℂ T).coeFn_compLpL (p := 2) v] with x hx
  rw [hx]; rfl

theorem inner_lp_scalar (θ g : Lp ℂ 2 μ) (f : Phys → ℂ) (hg : ⇑g =ᵐ[μ] f) :
    ⟪θ, g⟫_ℂ = ∫ x, (starRingEnd ℂ) (θ x) * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg] with x h1
  rw [h1, RCLike.inner_apply']

/-- **Difference quotients from a weak y-derivative, slice by slice (DifferenceQuotientBound on `L²_x(L²_y)`).**
If for almost every `x` the slice `G(x)` is the weak `∂_{y_j}`-derivative of `W(x)`, every
y-difference quotient of `W` in direction `j` has `L²_x(L²_y)` mass at most that of `G`. -/
theorem slice_diffQuot_le [TopologicalSpace.SeparableSpace B] (W G : Lp (Lp B 2 μ) 2 μ) (j : Fin 3)
    (hw : ∀ᵐ x ∂μ, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y, fderiv ℝ φ y (EuclideanSpace.single j 1) • W x y = -∫ y, φ y • G x y)
    (h : ℝ) (hh : h ≠ 0) :
    ∫ x, ‖h⁻¹ • (TransverseDomain.yShift (h • EuclideanSpace.single j 1) (W x) - W x)‖^2 ≤ ∫ x, ‖G x‖^2 := by
  set e : Phys := EuclideanSpace.single j (1 : ℝ) with he
  obtain ⟨D, Dapp⟩ : ∃ D : Lp B 2 μ →L[ℂ] Lp B 2 μ,
      ∀ v, D v = h⁻¹ • (TransverseDomain.yShift (h • e) v - v) := by
    refine ⟨((h⁻¹ : ℝ) : ℂ) • (TransverseDomain.yShift (h • e) - ContinuousLinearMap.id ℂ _), fun v => ?_⟩
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.id_apply, Complex.coe_smul]
    rfl
  have i1 : Integrable (fun x => ‖h⁻¹ • (TransverseDomain.yShift (h • e) (W x) - W x)‖^2) μ := by
    have m := Lp.memLp (D.compLp W)
    refine ((memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).1 m).congr ?_
    filter_upwards [D.coeFn_compLp W] with x hx
    rw [hx, Dapp]
  refine integral_mono_ae i1 ((memLp_two_iff_integrable_sq_norm (Lp.memLp G).aestronglyMeasurable).1 (Lp.memLp G)) ?_
  filter_upwards [hw] with x hx
  have k7 := differenceQuotientBound_weakDeriv_diffQuot_holds B 3 (W x) (G x) j hx h hh
  have n : ‖h⁻¹ • (TransverseDomain.yShift (h • e) (W x) - W x)‖^2 =
      ∫ y, ‖h⁻¹ • (W x (y + h • e) - W x y)‖^2 := by
    rw [← DifferenceQuotientLimit.integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul h⁻¹ (TransverseDomain.yShift (h • e) (W x) - W x),
      Lp.coeFn_sub (TransverseDomain.yShift (h • e) (W x)) (W x),
      TransverseDomain.yShift_ae (h • e) (W x)] with y h1 h2 h3
    rw [h1]
    simp only [Pi.smul_apply, h2, Pi.sub_apply, h3]
  rw [n, ← DifferenceQuotientLimit.integral_norm_sq (G x)]
  exact k7

end ThermalCrystals.Ground.ColumnEngine
