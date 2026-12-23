module

public import ThermalCrystals.Ground.LiftGraphRead
public import ThermalCrystals.Ground.LiftModeEnergyEquation
public import ThermalCrystals.Ground.ParentPoleTensor
public import ThermalCrystals.Ground.WeightedGain
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # A one-tag column as a column of two tags

A column `u` of one tag becomes the column `χ(y) u(x)` of two tags, where the cutoff `χ` is one on a
ball. On the product of two balls it does not depend on `y`, and the equation of `u` gives the
column equation without a drift. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ContDiff Convolution
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance] GraphTransport.graphInner

/-! ## Integration over the second tag -/

section Marginal

variable {φ : Phys × Phys → ℝ}

private theorem compact_slice {E : Type*} [NormedAddCommGroup E] {g : Phys × Phys → E}
    (hc : HasCompactSupport g) (x : Phys) : HasCompactSupport fun y => g (x, y) :=
  HasCompactSupport.intro (hc.image continuous_snd) fun _ hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩

/-- The derivative of the integral of a test over the second tag. -/
private theorem marginal_hasFDerivAt (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : Phys) :
    HasFDerivAt (fun x => ∫ y, φ (x, y))
      (∫ y, (fderiv ℝ φ (x, y)).comp (ContinuousLinearMap.inl ℝ Phys Phys)) x := by
  have hd : Continuous (fderiv ℝ φ) := sm.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
  let D (x y : Phys) : Phys →L[ℝ] ℝ :=
    (fderiv ℝ φ (x, y)).comp (ContinuousLinearMap.inl ℝ Phys Phys)
  have bound (x y : Phys) : ‖D x y‖ ≤ (Prod.snd '' tsupport φ).indicator (fun _ => C) y := by
    by_cases hy : y ∈ Prod.snd '' tsupport φ
    · rw [indicator_of_mem hy]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul (hC (x, y)) (ContinuousLinearMap.norm_inl_le_one ℝ Phys Phys)
        (norm_nonneg _) ((norm_nonneg _).trans (hC (x, y)))).trans_eq (mul_one C)
    · have off : fderiv ℝ φ (x, y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy ⟨(x, y), tsupport_fderiv_subset ℝ h, rfl⟩
      simp only [D, indicator_of_notMem hy, off, ContinuousLinearMap.zero_comp, norm_zero, le_refl]
  have dominated : Integrable ((Prod.snd '' tsupport φ).indicator fun _ => C)
      (volume : Measure Phys) :=
    (integrable_indicator_iff (hc.image continuous_snd).isClosed.measurableSet).2
      (integrableOn_const (hc.image continuous_snd).measure_lt_top.ne)
  have cont (x : Phys) : Continuous fun y => φ (x, y) :=
    sm.continuous.comp (Continuous.prodMk_right x)
  have cont' : Continuous (D x) :=
    (hd.comp (Continuous.prodMk_right x)).clm_comp continuous_const
  have der (y x : Phys) : HasFDerivAt (fun x => φ (x, y)) (D x y) x :=
    (sm.differentiable (by simp) (x, y)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x y => φ (x, y)) (F' := D)
    (s := univ) univ_mem (.of_forall fun x => (cont x).aestronglyMeasurable)
    ((cont x).integrable_of_hasCompactSupport (compact_slice hc x)) cont'.aestronglyMeasurable
    (.of_forall fun y x _ => bound x y) dominated (.of_forall fun y x _ => der y x)

private theorem marginal_contDiff (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ fun x => ∫ y, φ (x, y) := by
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (n := ⊤) (μ := volume)
    (ContinuousLinearMap.mul ℝ ℝ) (f := fun _ : Phys => (1:ℝ)) (g := fun x y => φ (x, -y))
    (s := univ) (k := Neg.neg '' (Prod.snd '' tsupport φ)) isOpen_univ
    ((hc.image continuous_snd).image continuous_neg)
    (fun x y _ hy => image_eq_zero_of_notMem_tsupport fun h =>
      hy ⟨-y, ⟨(x, -y), h, rfl⟩, neg_neg y⟩)
    (locallyIntegrable_const _) (sm.comp (contDiff_fst.prodMk contDiff_snd.neg)).contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h
  have e : (fun x => ∫ y, φ (x, y)) = (fun q : Phys × Phys => ((fun _ : Phys => (1:ℝ))
      ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun y => φ (q.1, -y)) q.2) ∘ fun x => (x, 0) := by
    funext x
    simp [convolution_def]
  rw [e]
  exact h.comp (contDiff_id.prodMk contDiff_const)

/-- The integral of a test over the second tag is a test of the first tag. -/
private theorem marginal_test (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) {r : ℝ}
    (sub : tsupport φ ⊆ ball 0 r ×ˢ ball 0 r) :
    HasCompactSupport (fun x => ∫ y, φ (x, y)) ∧
      tsupport (fun x => ∫ y, φ (x, y)) ⊆ ball 0 r ∧
      ∀ x v, fderiv ℝ (fun x => ∫ y, φ (x, y)) x v = ∫ y, fderiv ℝ φ (x, y) (v, 0) := by
  have compact : IsCompact (Prod.fst '' tsupport φ) := hc.image continuous_fst
  have supp : tsupport (fun x => ∫ y, φ (x, y)) ⊆ Prod.fst '' tsupport φ := by
    refine closure_minimal (fun x hx => ?_) compact.isClosed
    by_contra out
    refine hx (integral_eq_zero_of_ae (.of_forall fun y => ?_))
    exact image_eq_zero_of_notMem_tsupport fun h => out ⟨(x, y), h, rfl⟩
  refine ⟨compact.of_isClosed_subset (isClosed_tsupport _) supp, ?_, fun x v => ?_⟩
  · exact supp.trans fun x ⟨z, hz, e⟩ => e ▸ (sub hz).1
  · rw [(marginal_hasFDerivAt sm hc x).fderiv, ContinuousLinearMap.integral_apply]
    · rfl
    · refine Continuous.integrable_of_hasCompactSupport
        (((sm.continuous_fderiv (by simp)).comp (Continuous.prodMk_right x)).clm_comp
          continuous_const) (HasCompactSupport.intro (hc.image continuous_snd) fun y hy => ?_)
      have off : fderiv ℝ φ (x, y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hy ⟨(x, y), tsupport_fderiv_subset ℝ h, rfl⟩
      rw [off, ContinuousLinearMap.zero_comp]

private theorem locallyIntegrable_first {E : Type*} [NormedAddCommGroup E] {f : Phys → E}
    (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun p : Phys × Phys => f p.1) (volume.prod volume) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have K₁ := hK.image continuous_fst
  have K₂ := hK.image continuous_snd
  have : IsFiniteMeasure ((volume : Measure Phys).restrict (Prod.snd '' K)) :=
    isFiniteMeasure_restrict.mpr K₂.measure_lt_top.ne
  have h : IntegrableOn (fun p : Phys × Phys => f p.1) ((Prod.fst '' K) ×ˢ (Prod.snd '' K))
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.comp_fst (hf.integrableOn_isCompact K₁) _
  exact h.mono_set fun p hp => ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩

/-- A test of two tags against a function of the first tag. -/
private theorem marginal_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (cont : Continuous φ) (hc : HasCompactSupport φ) {f : Phys → E}
    (hf : LocallyIntegrable f volume) :
    Integrable (fun z => φ (jointTagCoords z) • f (tagX z)) ∧
      ∫ z, φ (jointTagCoords z) • f (tagX z) = ∫ x, (∫ y, φ (x, y)) • f x := by
  have int : Integrable (fun p : Phys × Phys => φ p • f p.1) (volume.prod volume) :=
    (locallyIntegrable_first hf).integrable_smul_left_of_hasCompactSupport cont hc
  have total : ∫ p, φ p • f p.1 ∂volume.prod volume = ∫ x, (∫ y, φ (x, y)) • f x := by
    rw [integral_prod _ int]
    exact integral_congr_ae (.of_forall fun x => integral_smul_const (fun y => φ (x, y)) (f x))
  have e := jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have joint := jointTagCoords_preserving.integral_comp e fun p => φ p • f p.1
  have int' := (jointTagCoords_preserving.integrable_comp_emb e (g := fun p => φ p • f p.1)).mpr int
  exact ⟨int', joint.trans total⟩

end Marginal

/-! ## The extended column -/

section Extension

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tagX_quasiMeasurePreserving : QuasiMeasurePreserving (⇑tagX) volume volume := by
  have fst : QuasiMeasurePreserving (Prod.fst : Phys × Phys → Phys) volume volume :=
    Measure.quasiMeasurePreserving_fst
  have joint := jointTagCoords_preserving.quasiMeasurePreserving
  have same : ⇑tagX = Prod.fst ∘ ⇑jointTagCoords := rfl
  rw [same]
  exact fst.comp joint

/-- A column of the first tag, cut off in both tags. -/
private theorem exists_cut_extension {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (χ : Cutoff 6) (f : Column 3 E) :
    ∃ g : Column 6 E, g =ᵐ[volume] fun z => χ z • f (tagX z) := by
  have meas : AEStronglyMeasurable (fun z : Euclid 6 => f (tagX z)) volume :=
    (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving tagX_quasiMeasurePreserving
  have sq : LocallyIntegrable (fun x => ‖f x‖ ^ 2) (volume : Measure Phys) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp
      (Lp.memLp f)).locallyIntegrable
  let φ : Phys × Phys → ℝ := fun p => χ (jointTagCoords.symm p) ^ 2
  have cont : Continuous φ := (χ.continuous.comp jointTagCoords.symm.continuous).pow 2
  have compact : HasCompactSupport φ := by
    have h := χ.hasCompactSupport.comp_homeomorph jointTagCoords.symm.toHomeomorph
    exact h.comp_left (g := fun t : ℝ => t ^ 2) (zero_pow two_ne_zero)
  have int := (marginal_integral cont compact sq).1
  have mem : MemLp (fun z => χ z • f (tagX z)) 2 (volume : Measure (Euclid 6)) := by
    refine (memLp_two_iff_integrable_sq_norm (χ.continuous.aestronglyMeasurable.smul meas)).mpr
      (int.congr (.of_forall fun z => ?_))
    change φ (jointTagCoords z) • ‖f (tagX z)‖ ^ 2 = ‖χ z • f (tagX z)‖ ^ 2
    simp only [φ, ContinuousLinearEquiv.symm_apply_apply, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, smul_eq_mul]
  exact ⟨mem.toLp _, mem.coeFn_toLp⟩

private theorem weak_const (v : H) : HasHilbertWeakGradient (fun _ => v) fun _ _ => 0 := by
  intro φ sm hc e
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ : Phys => (1:ℝ)) (g := φ) (v := e) (by simp)
    (by simpa using ((sm.continuous_fderiv (by simp)).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e))
    (by simpa using sm.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => sm.differentiable (by simp) x)
  have zero : ∫ x, fderiv ℝ φ x e = 0 := by simpa using h
  rw [integral_smul_const, zero]
  simp

/-- The gradient of a column of the first tag in the letters of two tags. -/
def firstGradient (du : Fin 3 → Column 3 H) : Fin 6 → Column 3 H :=
  Fin.addCases (m := 3) (n := 3) du fun _ => 0

private theorem extended_weakGradient {P : Column 3 H} {du : Fin 3 → Column 3 H}
    (weak : HasHilbertWeakGradientN P fun i => du i) :
    HasHilbertWeakGradientN (fun z : Euclid 6 => P (tagX z)) fun i z =>
      firstGradient du i (tagX z) := by
  have loc (f : Column 3 H) : LocallyIntegrable (fun p : Phys × Phys => f p.1) volume :=
    locallyIntegrable_first ((Lp.memLp f).locallyIntegrable (by norm_num))
  have h := jointTag_weakGradient_of_slices (f := fun p => P p.1) (dx := fun j p => du j p.1)
    (dy := fun _ p => (0 : Column 3 H) p.1) (loc P) (fun j => loc (du j)) (fun _ => loc 0)
    (.of_forall fun _ => hasHilbertWeakGradientN_three_iff.mp weak)
    ((Lp.coeFn_zero H 2 (volume : Measure Phys)).mono fun x hx => by
      simpa only [hx, Pi.zero_apply] using weak_const (P x))
  refine cast (congrArg _ ?_) h
  funext i z
  refine Fin.addCases (m := 3) (n := 3) (fun j => ?_) (fun j => ?_) i
  · rw [firstGradient, Fin.addCases_left, Fin.addCases_left]
    rfl
  · rw [firstGradient, Fin.addCases_right, Fin.addCases_right]
    rfl

/-- **The extended column.** A column of the first tag with a weak gradient is the value on the
product of two balls of a column of two tags whose second gradient vanishes there. -/
private theorem exists_extension (I : F →L[ℝ] H) (u : Column 3 F) (du : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) fun i => du i) (r : ℝ) :
    ∃ w : energyGraph 6 I,
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        energyTransverse I w z = u (tagX z)) ∧
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        energyValue I w z = I.compLpL 2 volume u (tagX z)) ∧
      ∀ i, ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        energyGradient I i w z = firstGradient du i (tagX z) := by
  obtain ⟨-, χ, -, -, one⟩ := exists_ball_cutoffs (lt_add_one r) (lt_add_one r)
  set P := I.compLpL 2 volume u
  have loc (f : Column 3 H) : LocallyIntegrable (fun z : Euclid 6 => f (tagX z)) volume := by
    have h := locallyIntegrable_first ((Lp.memLp f).locallyIntegrable (by norm_num))
    rw [locallyIntegrable_iff] at h ⊢
    intro K hK
    have e := jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    exact ((jointTagCoords_preserving.integrableOn_comp_preimage e).mpr
      (h _ (hK.image jointTagCoords.continuous))).mono_set (subset_preimage_image _ _)
  obtain ⟨q, hq⟩ := exists_cut_extension χ u
  obtain ⟨p, hp⟩ := exists_cut_extension χ P
  choose a ha using fun i => exists_cut_extension (cutDeriv i χ) P
  choose b hb using fun i => exists_cut_extension χ (firstGradient du i)
  have image : I.compLpL 2 volume q = p := by
    apply Lp.ext
    filter_upwards [I.coeFn_compLpL q, hq, hp, tagX_quasiMeasurePreserving.ae (I.coeFn_compLpL u)]
      with z h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, map_smul, ← h₄]
  have grad : HasHilbertWeakGradientN p fun i => (a i + b i : Column 6 H) := by
    refine weakGradient_congr_ae ((extended_weakGradient weak).smooth_smul (loc P)
      (fun i => loc _) χ.contDiff) hp.symm fun i => ?_
    filter_upwards [ha i, hb i, Lp.coeFn_add (a i) (b i)] with z h₁ h₂ h₃
    rw [h₃, Pi.add_apply, h₁, h₂]
    rfl
  obtain ⟨w, hw, value, gradient⟩ := energyGraph_of_rows I q p _ image grad
  refine ⟨w, ?_, ?_, fun i => ?_⟩
  · filter_upwards [hq] with z h hz
    rw [hw, h, one z hz, one_smul]
  · filter_upwards [hp] with z h hz
    rw [value, h, one z hz, one_smul]
  · filter_upwards [ha i, hb i, Lp.coeFn_add (a i) (b i)] with z h₁ h₂ h₃ hz
    have flat : cutDeriv i χ z = 0 := by
      have near : ⇑χ =ᶠ[𝓝 z] fun _ => 1 :=
        Filter.mem_of_superset ((isOpen_tagBall r r).mem_nhds hz) one
      rw [cutDeriv_apply, near.fderiv_eq, fderiv_fun_const]
      rfl
    rw [gradient, h₃, Pi.add_apply, h₁, h₂, flat, zero_smul, zero_add, one z hz, one_smul]

/-- A test of two tags against an extended column. -/
private theorem extended_test {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {r : ℝ} {f : Column 3 E} {g : Euclid 6 → E}
    (hg : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → g z = f (tagX z))
    {ψ : Phys × Phys → ℝ} (cont : Continuous ψ) (hc : HasCompactSupport ψ)
    (sub : tsupport ψ ⊆ ball 0 r ×ˢ ball 0 r) :
    ∫ z, ψ (jointTagCoords z) • g z = ∫ x, (∫ y, ψ (x, y)) • f x := by
  refine Eq.trans (integral_congr_ae ?_)
    (marginal_integral cont hc ((Lp.memLp f).locallyIntegrable (by norm_num))).2
  filter_upwards [hg] with z hz
  by_cases h : jointTagCoords z ∈ tsupport ψ
  · have mem := sub h
    rw [hz ⟨mem_ball_zero_iff.mp mem.1, mem_ball_zero_iff.mp mem.2⟩]
  · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul]


private theorem extended_law [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
    {N : H →L[ℝ] H} {r : ℝ} {u : Column 3 F} {du : Fin 3 → Column 3 H} {A : Column 3 H}
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∀ a, N (I a) = I a →
        inner ℝ (∫ x, φ x • u x) a + (1/2:ℝ) * inner ℝ (modeKinetic φ fun i => du i) (I a) =
          inner ℝ (∫ x, φ x • A x) (I a)) {q : Column 6 F} {g : Fin 6 → Column 6 H}
    {G : Column 6 H}
    (transverse : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → q z = u (tagX z))
    (gradient : ∀ i, ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      g i z = firstGradient du i (tagX z))
    (source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → G z = A (tagX z))
    {φ : Euclid 6 → ℝ} (sm : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (sub : tsupport φ ⊆ tagBall r r) {a : F} (ha : N (I a) = I a) :
    inner ℝ (∫ z, φ z • q z) a + (1/2:ℝ) * ∑ i, inner ℝ
      (∫ z, fderiv ℝ φ z (EuclideanSpace.single i (1:ℝ)) • g i z) (I a) =
        inner ℝ (∫ z, φ z • G z) (I a) := by
  set ψ : Phys × Phys → ℝ := φ ∘ jointTagCoords.symm with hψ
  have smψ : ContDiff ℝ ∞ ψ := sm.comp jointTagCoords.symm.contDiff
  have hcψ : HasCompactSupport ψ := hc.comp_homeomorph jointTagCoords.symm.toHomeomorph
  have subψ : tsupport ψ ⊆ ball 0 r ×ˢ ball 0 r := by
    intro p hp
    have h := sub (tsupport_comp_subset_preimage φ jointTagCoords.symm.continuous hp)
    have e : jointTagCoords (jointTagCoords.symm p) = p := jointTagCoords.apply_symm_apply p
    have h₁ : ‖(jointTagCoords (jointTagCoords.symm p)).1‖ < r := h.1
    have h₂ : ‖(jointTagCoords (jointTagCoords.symm p)).2‖ < r := h.2
    rw [e] at h₁ h₂
    exact ⟨mem_ball_zero_iff.mpr h₁, mem_ball_zero_iff.mpr h₂⟩
  have read (z : Euclid 6) : φ z = ψ (jointTagCoords z) := by
    rw [hψ, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  let D (i : Fin 6) (p : Phys × Phys) : ℝ :=
    fderiv ℝ ψ p (jointTagCoords (EuclideanSpace.single i (1:ℝ)))
  have readD (i : Fin 6) (z : Euclid 6) :
      fderiv ℝ φ z (EuclideanSpace.single i (1:ℝ)) = D i (jointTagCoords z) := by
    have e : φ = ψ ∘ jointTagCoords := funext read
    rw [e, ContinuousLinearEquiv.comp_right_fderiv]
    rfl
  have contD (i : Fin 6) : Continuous (D i) :=
    (smψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have testD (i : Fin 6) : ∫ z, fderiv ℝ φ z (EuclideanSpace.single i (1:ℝ)) • g i z =
      ∫ x, (∫ y, D i (x, y)) • firstGradient du i x := by
    simp_rw [readD i]
    exact extended_test (gradient i) (contD i) (hcψ.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans subψ)
  obtain ⟨compact, inside, der⟩ := marginal_test smψ hcψ subψ
  have h := law _ (marginal_contDiff smψ hcψ) compact inside a ha
  rw [kinetic_eq _ (marginal_contDiff smψ hcψ) compact] at h
  have mass : ∫ z, φ z • q z = ∫ x, (∫ y, ψ (x, y)) • u x := by
    simp_rw [read]
    exact extended_test transverse smψ.continuous hcψ subψ
  have right : ∫ z, φ z • G z = ∫ x, (∫ y, ψ (x, y)) • A x := by
    simp_rw [read]
    exact extended_test source smψ.continuous hcψ subψ
  have first (j : Fin 3) : ∫ z, fderiv ℝ φ z (EuclideanSpace.single (letterX j) (1:ℝ)) •
      g (letterX j) z = ∫ x, fderiv ℝ (fun x => ∫ y, ψ (x, y)) x
        (EuclideanSpace.single j (1:ℝ)) • du j x := by
    have e : jointTagCoords (EuclideanSpace.single (letterX j) (1:ℝ)) =
        (EuclideanSpace.single j 1, 0) :=
      Prod.ext (tagX_single_letterX j) (tagY_single_letterX j)
    rw [testD, firstGradient, Fin.addCases_left]
    simp_rw [der, D, e]
  have second (j : Fin 3) : ∫ z, fderiv ℝ φ z (EuclideanSpace.single (letterY j) (1:ℝ)) •
      g (letterY j) z = 0 := by
    rw [testD, firstGradient, Fin.addCases_right]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero H 2 (volume : Measure Phys)] with x hx
    simp only [hx, Pi.zero_apply, smul_zero]
  rw [Fin.sum_univ_add (a := 3) (b := 3), mass, right]
  simp_rw [first, second, inner_zero_left, Finset.sum_const_zero, add_zero]
  exact h

/-- The tested equation of a column of the first tag gives the energy equation of its extension
against every test with values in the range of `N`. -/
private theorem exists_extended_equation [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
    (injective : Function.Injective I) (N : H →L[ℝ] H) {r : ℝ} (u : Column 3 F)
    (du : Fin 3 → Column 3 H) (A : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) fun i => du i)
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∀ a, N (I a) = I a →
        inner ℝ (∫ x, φ x • u x) a + (1/2:ℝ) * inner ℝ (modeKinetic φ fun i => du i) (I a) =
          inner ℝ (∫ x, φ x • A x) (I a)) :
    ∃ (w : energyGraph 6 I) (G : Column 6 H),
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        energyValue I w z = I.compLpL 2 volume u (tagX z)) ∧
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → G z = A (tagX z)) ∧
      ∀ θ : energyGraph 6 I, InteriorEnergyTest I (tagBall r r) θ →
        (∀ᵐ z ∂(volume : Measure (Euclid 6)), N (energyValue I θ z) = energyValue I θ z) →
        inner ℝ w θ = inner ℝ G (energyValue I θ) := by
  obtain ⟨w, transverse, value, gradient⟩ := exists_extension I u du weak r
  obtain ⟨-, χ, -, -, one⟩ := exists_ball_cutoffs (lt_add_one r) (lt_add_one r)
  obtain ⟨G, hG⟩ := exists_cut_extension χ A
  have source : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → G z = A (tagX z) := by
    filter_upwards [hG] with z h hz
    rw [h, one z hz, one_smul]
  refine ⟨w, G, value, source, fun θ inside fixed => ?_⟩
  have key := energy_equation_of_tensor_tests I injective (fun a => N (I a) = I a) w G
    (0 : Column 6 F) (tagBall r r) (isOpen_tagBall r r) ?_ θ inside ?_
  · exact key.trans (by rw [inner_zero_left, add_zero])
  · intro φ sm hc sub a ha
    have none : ∫ z, φ z • (0 : Column 6 F) z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero F 2 (volume : Measure (Euclid 6))] with z hz
      simp only [hz, Pi.zero_apply, smul_zero]
    have k := extended_law law transverse gradient source sm hc sub ha
    refine k.trans ?_
    rw [none, inner_zero_left, add_zero]
  · filter_upwards [fixed, I.coeFn_compLpL (energyTransverse I θ)] with z h₁ h₂
    have e : energyValue I θ z = I (energyTransverse I θ z) := h₂
    rwa [e] at h₁

/-- **The equation of the extended column.** The tested equation of a column of the first tag with a
pole and a potential `V` gives a column equation without a drift. -/
theorem exists_column_equation [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}
    (injective : Function.Injective I) (N : H →L[ℝ] H) {r Z κ : ℝ} (u : Column 3 F)
    (du : Fin 3 → Column 3 H) (A : Column 3 H) (V : Phys → H →L[ℝ] H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) fun i => du i)
    (act : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r →
      A x = κ • I.compLpL 2 volume u x + V x (I.compLpL 2 volume u x))
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
      ∀ a, N (I a) = I a →
        inner ℝ (∫ x, φ x • u x) a + (1/2:ℝ) * inner ℝ (modeKinetic φ fun i => du i) (I a) =
          inner ℝ (∫ x, φ x • (parentPrimaryPole Z (I.compLpL 2 volume u) + A) x) (I a)) :
    ∃ w : energyGraph 6 I,
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        energyValue I w z = I.compLpL 2 volume u (tagX z)) ∧
      ColumnEquation I N (tagBall r r) κ 0 (fun z => (Z / ‖tagX z‖) • energyValue I w z +
        V (tagX z) (energyValue I w z)) w := by
  obtain ⟨w, G, value, source, equation⟩ := exists_extended_equation injective N u du _ weak law
  refine ⟨w, value, ⟨G, ?_, equation⟩⟩
  have total : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r →
      (parentPrimaryPole Z (I.compLpL 2 volume u) + A) x =
        (Z / ‖x‖) • I.compLpL 2 volume u x + V x (I.compLpL 2 volume u x) +
          κ • I.compLpL 2 volume u x := by
    filter_upwards [act, parentPrimaryPole_ae Z _ du weak,
      Lp.coeFn_add (parentPrimaryPole Z (I.compLpL 2 volume u)) A] with x h₁ h₂ h₃ hx
    rw [h₃, Pi.add_apply, h₂, h₁ hx, smul_smul, div_eq_mul_inv, add_assoc, add_comm (V _ _)]
  filter_upwards [value, source, tagX_quasiMeasurePreserving.ae total] with z h₁ h₂ h₃ hz
  rw [h₁ hz, h₂ hz, h₃ (mem_ball_zero_iff.mpr hz.1), zero_smul, sub_zero]

end Extension

end ThermalCrystals.Ground.LiftRegularity
