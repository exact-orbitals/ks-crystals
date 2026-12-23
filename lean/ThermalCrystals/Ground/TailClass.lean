module

public import ThermalCrystals.Ground.TwoTagTail
public import ThermalCrystals.Ground.WeightedFields

/-! # The angular tails preserve the weighted classes

The tails act on the spheres of the first tag. They are therefore local in the radius `‖x‖` and in
`y` (`twoTagTail_local`), commute with radial weights and with derivatives in `y`, and commute with
the fields `x · ∇` and `x × ∇`, which determine the gradient off the axis. Hence they preserve the
classes `Weighted` (`Weighted.tail`).
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

/-! ## Functions on a region as columns -/

section Region

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : Set (Euclid n)} {B : ℝ} {f g : Euclid n → H}

/-- The function `f` on the region `U`, extended by zero. -/
def columnOn (U : Set (Euclid n)) (f : Euclid n → H) : Column n H := jetColumn (U.indicator f)

theorem columnOn_ae (h : SquareBound U B f) (mU : MeasurableSet U) :
    ⇑(columnOn U f) =ᵐ[volume] U.indicator f :=
  jetColumn_ae ((memLp_indicator_iff_restrict mU.nullMeasurableSet).mpr h.memLp)

theorem columnOn_eq (h : SquareBound U B f) (mU : MeasurableSet U) :
    ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → columnOn U f z = f z := by
  filter_upwards [columnOn_ae h mU] with z hz hU
  rw [hz, indicator_of_mem hU]

theorem columnOn_norm_le (h : SquareBound U B f) (mU : MeasurableSet U) : ‖columnOn U f‖ ≤ B := by
  rw [Lp.norm_def, eLpNorm_congr_ae (columnOn_ae h mU)]
  refine ENNReal.toReal_le_of_le_ofReal h.1 ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict mU.nullMeasurableSet]
  exact h.2

theorem Lp.squareBound (f : Column n H) : SquareBound U ‖f‖ f := by
  refine ⟨norm_nonneg _, (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_⟩
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp f).ne]

end Region

/-! ## Regions described by the radius of the first tag and by the second tag -/

/-- A region of the form `‖x‖ ∈ X`, `y ∈ Y`. -/
def TagProduct (Ω : Set (Euclid 6)) : Prop :=
  ∃ (X : Set ℝ) (Y : Set Phys), MeasurableSet X ∧ MeasurableSet Y ∧
    Ω = {z | ‖tagX z‖ ∈ X ∧ tagY z ∈ Y}

theorem TagProduct.measurableSet {Ω : Set (Euclid 6)} (h : TagProduct Ω) : MeasurableSet Ω := by
  obtain ⟨X, Y, mX, mY, rfl⟩ := h
  exact (tagX.continuous.norm.measurable mX).inter (tagY.continuous.measurable mY)

theorem tagProduct_tagBall (ρ σ : ℝ) : TagProduct (tagBall ρ σ) :=
  ⟨Iio ρ, {y | ‖y‖ < σ}, measurableSet_Iio,
    (isOpen_lt continuous_norm continuous_const).measurableSet, rfl⟩

theorem tagProduct_punctured (ρ σ : ℝ) : TagProduct (punctured ρ σ) := by
  refine ⟨Ioo 0 ρ, {y | ‖y‖ < σ}, measurableSet_Ioo,
    (isOpen_lt continuous_norm continuous_const).measurableSet, ?_⟩
  ext z
  simp only [punctured, tagBall, mem_inter_iff, mem_ofPred_eq, mem_Ioo, norm_pos_iff]
  tauto

/-- An open region that is exhausted by products of a radial set and a set in the second tag. -/
def TagExhausted (U : Set (Euclid 6)) : Prop :=
  ∀ K : Set (Euclid 6), IsCompact K → K ⊆ U → ∃ Ω K' : Set (Euclid 6),
    TagProduct Ω ∧ K ⊆ Ω ∧ Ω ⊆ K' ∧ IsCompact K' ∧ K' ⊆ U

private theorem isCompact_box {l u τ : ℝ} :
    IsCompact {z : Euclid 6 | (l ≤ ‖tagX z‖ ∧ ‖tagX z‖ ≤ u) ∧ ‖tagY z‖ ≤ τ} := by
  have box : IsCompact (jointTagCoords ⁻¹' (closedBall (0 : Phys) u ×ˢ closedBall (0 : Phys) τ)) :=
    jointTagCoords.toHomeomorph.isCompact_preimage.mpr
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine box.of_isClosed_subset (((isClosed_le continuous_const tagX.continuous.norm).inter
    (isClosed_le tagX.continuous.norm continuous_const)).inter
      (isClosed_le tagY.continuous.norm continuous_const)) fun z hz => ?_
  exact ⟨mem_closedBall_zero_iff.mpr hz.1.2, mem_closedBall_zero_iff.mpr hz.2⟩

private theorem box_product (l u τ : ℝ) :
    TagProduct {z : Euclid 6 | (l ≤ ‖tagX z‖ ∧ ‖tagX z‖ ≤ u) ∧ ‖tagY z‖ ≤ τ} :=
  ⟨Icc l u, {y | ‖y‖ ≤ τ}, measurableSet_Icc,
    (isClosed_le continuous_norm continuous_const).measurableSet, rfl⟩

theorem tagExhausted_tagBall (ρ σ : ℝ) : TagExhausted (tagBall ρ σ) := by
  intro K compact sub
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, ∅, ⟨∅, ∅, .empty, .empty, by simp⟩, subset_rfl, subset_rfl, isCompact_empty,
      empty_subset _⟩
  obtain ⟨a, ha, maxX⟩ := compact.exists_isMaxOn ne tagX.continuous.norm.continuousOn
  obtain ⟨b, hb, maxY⟩ := compact.exists_isMaxOn ne tagY.continuous.norm.continuousOn
  refine ⟨_, _, box_product 0 ‖tagX a‖ ‖tagY b‖, fun z hz => ⟨⟨norm_nonneg _, maxX hz⟩, maxY hz⟩,
    subset_rfl, isCompact_box, fun z hz => ⟨hz.1.2.trans_lt (sub ha).1, hz.2.trans_lt (sub hb).2⟩⟩

theorem tagExhausted_punctured (ρ σ : ℝ) : TagExhausted (punctured ρ σ) := by
  intro K compact sub
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨∅, ∅, ⟨∅, ∅, .empty, .empty, by simp⟩, subset_rfl, subset_rfl, isCompact_empty,
      empty_subset _⟩
  obtain ⟨a, ha, maxX⟩ := compact.exists_isMaxOn ne tagX.continuous.norm.continuousOn
  obtain ⟨b, hb, maxY⟩ := compact.exists_isMaxOn ne tagY.continuous.norm.continuousOn
  obtain ⟨c, hc, minX⟩ := compact.exists_isMinOn ne tagX.continuous.norm.continuousOn
  refine ⟨_, _, box_product ‖tagX c‖ ‖tagX a‖ ‖tagY b‖,
    fun z hz => ⟨⟨minX hz, maxX hz⟩, maxY hz⟩, subset_rfl, isCompact_box, fun z hz => ?_⟩
  exact ⟨⟨hz.1.2.trans_lt (sub ha).1.1, hz.2.trans_lt (sub hb).1.2⟩,
    norm_pos_iff.mp ((norm_pos_iff.mpr (sub hc).2).trans_le hz.1.1)⟩

/-! ## Locality -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {U Ω : Set (Euclid 6)} {d : ℕ}

/-- Multipliers `η ‖x‖ θ(y)` with a bounded second factor. -/
theorem twoTagTail_product {η : ℝ → ℝ} (hη : Measurable η) {θ : Phys → ℝ} (hθ : Measurable θ)
    {M : ℝ} (bound : ∀ y, |θ y| ≤ M) {u v : Column 6 H}
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = (η ‖tagX z‖ * θ (tagY z)) • u z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)),
      twoTagTail d v z = (η ‖tagX z‖ * θ (tagY z)) • twoTagTail d u z := by
  set A : Phys → H →L[ℝ] H := fun y => θ y • ContinuousLinearMap.id ℝ H with hA
  have hAb (y) : ‖A y‖ ≤ M := by
    rw [hA, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (bound y)
  have hAm : StronglyMeasurable A := hθ.stronglyMeasurable.smul_const _
  have mid := fieldColumn_ae (m := fun z : Euclid 6 => A (tagY z))
    (hAm.comp_measurable tagY.continuous.measurable).aestronglyMeasurable (fun z => hAb _) u
  have first := twoTagTail_field d hAm.aestronglyMeasurable hAb mid
  have second := twoTagTail_radial d hη (u := fieldColumn (fun z : Euclid 6 => A (tagY z)) u)
    (v := v) (by
      filter_upwards [eq, mid] with z h₁ h₂
      rw [h₁, h₂, mul_smul]
      rfl)
  filter_upwards [first, second] with z h₁ h₂
  rw [h₂, h₁, mul_smul]
  rfl

/-- **Locality.** The tail on a product region depends on the column there only. -/
theorem twoTagTail_local (hΩ : TagProduct Ω) {u v : Column 6 H}
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ Ω → u z = v z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ Ω → twoTagTail d u z = twoTagTail d v z := by
  classical
  obtain ⟨X, Y, mX, mY, rfl⟩ := hΩ
  have key := twoTagTail_product (d := d) (η := X.indicator 1) (θ := Y.indicator 1) (M := 1)
    (measurable_one.indicator mX) (measurable_one.indicator mY)
    (fun y => by by_cases h : y ∈ Y <;> simp [h]) (u := u - v) (v := 0) (by
      filter_upwards [same, Lp.coeFn_sub u v, Lp.coeFn_zero H 2 (volume : Measure (Euclid 6))]
        with z h₁ h₂ h₃
      rw [h₂, h₃, Pi.zero_apply, Pi.sub_apply]
      by_cases hx : ‖tagX z‖ ∈ X
      · by_cases hy : tagY z ∈ Y
        · rw [h₁ ⟨hx, hy⟩, sub_self, smul_zero]
        · simp [hy]
      · simp [hx])
  rw [map_zero, map_sub] at key
  filter_upwards [key, Lp.coeFn_sub (twoTagTail d u) (twoTagTail d v),
    Lp.coeFn_zero H 2 (volume : Measure (Euclid 6))] with z h₁ h₂ h₃ hz
  rw [h₂, h₃, Pi.zero_apply, Pi.sub_apply, indicator_of_mem hz.1, indicator_of_mem hz.2] at h₁
  simp only [Pi.one_apply, mul_one, one_smul] at h₁
  exact (sub_eq_zero.mp h₁.symm)

/-- The tail contracts every radial weight. -/
theorem SquareBound.tail (hU : TagProduct U) {η : ℝ → ℝ} (hη : Measurable η) {B B₀ : ℝ}
    {g : Euclid 6 → H} (finite : SquareBound U B₀ g)
    (h : SquareBound U B fun z => η ‖tagX z‖ • g z) :
    SquareBound U B fun z => η ‖tagX z‖ • twoTagTail d (columnOn U g) z := by
  have mU := hU.measurableSet
  have eq := twoTagTail_radial d hη (u := columnOn U g) (v := columnOn U fun z => η ‖tagX z‖ • g z)
    (by
      filter_upwards [columnOn_ae finite mU, columnOn_ae h mU] with z h₁ h₂
      rw [h₁, h₂]
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero])
  refine ((Lp.squareBound _).mono subset_rfl
    ((norm_twoTagTail_le d _).trans (columnOn_norm_le h mU))).congr ?_
  exact ae_restrict_of_ae (eq.mono fun z hz => hz.symm)

/-! ## Derivatives -/

theorem HasWeakDerivative.of_local {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [CompleteSpace V] {U : Set (Euclid n)} {i : Fin n} {F G : Euclid n → V}
    (h : ∀ ψ : Cutoff n, tsupport (⇑ψ) ⊆ U → ∃ u g : Column n V, HasCoordinateDerivative i u g ∧
      ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ tsupport (⇑ψ) → u z = F z ∧ g z = G z) :
    HasWeakDerivative U {i} F G := by
  refine hasWeakDerivative_single.mpr fun ψ hψ => ?_
  obtain ⟨u, g, deriv, same⟩ := h ψ hψ
  have left : ∫ z, cutDeriv i ψ z • u z = ∫ z, cutDeriv i ψ z • F z := by
    refine integral_congr_ae ?_
    filter_upwards [same] with z hz
    by_cases m : z ∈ tsupport (⇑ψ)
    · rw [(hz m).1]
    · rw [image_eq_zero_of_notMem_tsupport fun h => m (tsupport_cutDeriv i ψ h), zero_smul,
        zero_smul]
  have right : ∫ z, ψ z • g z = ∫ z, ψ z • G z := by
    refine integral_congr_ae ?_
    filter_upwards [same] with z hz
    by_cases m : z ∈ tsupport (⇑ψ)
    · rw [(hz m).2]
    · rw [image_eq_zero_of_notMem_tsupport m, zero_smul, zero_smul]
  rw [← left, ← right]
  exact deriv.weak ψ

/-- A cutoff that is one on a product region around the support of a given one. -/
private theorem exists_tail_cutoff (exh : TagExhausted U) (openU : IsOpen U) {ψ : Cutoff 6}
    (hψ : tsupport (⇑ψ) ⊆ U) : ∃ (Ω : Set (Euclid 6)) (φ : Cutoff 6), TagProduct Ω ∧
      tsupport (⇑ψ) ⊆ Ω ∧ Ω ⊆ U ∧ tsupport (⇑φ) ⊆ U ∧
      ∀ z ∈ Ω, φ z = 1 ∧ ∀ i, cutDeriv i φ z = 0 := by
  obtain ⟨Ω, K, hΩ, sub, le, compact, inU⟩ := exh _ ψ.hasCompactSupport hψ
  obtain ⟨φ, hφ, -, V, openV, KV, one⟩ := Cutoff.exists_plateau compact openU inU
  refine ⟨Ω, φ, hΩ, sub, le.trans inU, hφ, fun z hz => ⟨one z (KV (le hz)), fun i => ?_⟩⟩
  have : ⇑φ =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
    filter_upwards [openV.mem_nhds (KV (le hz))] with w hw using one w hw
  rw [cutDeriv_apply, this.fderiv_eq, fderiv_fun_const]
  rfl

/-- The derivative of a cut-off function where the cutoff is one. -/
private theorem cut_value {f g : Euclid 6 → H} (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    {φ : Cutoff 6} (hφ : tsupport (⇑φ) ⊆ U)
    (one : ∀ z ∈ Ω, φ z = 1 ∧ ∀ i, cutDeriv i φ z = 0) (i : Fin 6) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ Ω → cutFunction φ f z = f z ∧
      (cutFunction (cutDeriv i φ) f + cutFunction φ g : Column 6 H) z = g z := by
  filter_upwards [cutFunction_ae hf hφ, cutFunction_ae hg hφ,
    cutFunction_ae hf ((tsupport_cutDeriv i φ).trans hφ),
    Lp.coeFn_add (cutFunction (cutDeriv i φ) f) (cutFunction φ g)] with z h₁ h₂ h₃ h₄ hz
  obtain ⟨e, e'⟩ := one z hz
  rw [h₄, Pi.add_apply, h₁, h₂, h₃, e, e', zero_smul, one_smul, one_smul, zero_add]
  exact ⟨rfl, rfl⟩

/-- The tail commutes with the derivatives in the second tag. -/
theorem HasWeakDerivative.tail_second (exh : TagExhausted U) (openU : IsOpen U) {B B' : ℝ}
    {f g : Euclid 6 → H} (hf : SquareBound U B f) (hg : SquareBound U B' g) {k : Fin 3}
    (weak : HasWeakDerivative U {letterY k} f g) :
    HasWeakDerivative U {letterY k} (twoTagTail d (columnOn U f))
        (twoTagTail d (columnOn U g)) := by
  have mU := openU.measurableSet
  refine .of_local fun ψ hψ => ?_
  obtain ⟨Ω, φ, hΩ, sub, inU, hφ, one⟩ := exists_tail_cutoff exh openU hψ
  have lf := hf.locallyL2 mU
  have lg := hg.locallyL2 mU
  have value := cut_value lf lg hφ one (letterY k)
  refine ⟨_, _, (weak.cut lf lg hφ).twoTagTail d, ?_⟩
  have e₁ := twoTagTail_local (d := d) hΩ (u := cutFunction φ f) (v := columnOn U f) (by
    filter_upwards [value, columnOn_eq hf mU] with z h₁ h₂ hz
    rw [(h₁ hz).1, h₂ (inU hz)])
  have e₂ := twoTagTail_local (d := d) hΩ
    (u := cutFunction (cutDeriv (letterY k) φ) f + cutFunction φ g) (v := columnOn U g) (by
    filter_upwards [value, columnOn_eq hg mU] with z h₁ h₂ hz
    rw [(h₁ hz).2, h₂ (inU hz)])
  filter_upwards [e₁, e₂] with z h₁ h₂ hz
  exact ⟨h₁ (sub hz), h₂ (sub hz)⟩

/-- The gradient of the tail in the first tag, off the axis. -/
theorem HasWeakDerivative.tail_first (exh : TagExhausted U) (openU : IsOpen U)
    (off : ∀ z ∈ U, tagX z ≠ 0) {B B₀ : ℝ} {B₁ : Fin 3 → ℝ}
    {f : Euclid 6 → H} {g : Fin 3 → Euclid 6 → H} (hf : SquareBound U B f)
    (hg : ∀ i, LocallyL2 U (g i)) (weak : ∀ i, HasWeakDerivative U {letterX i} f (g i))
    {R : Euclid 6 → H} {L : Fin 3 → Euclid 6 → H} (hR : SquareBound U B₀ R)
    (hL : ∀ k, SquareBound U (B₁ k) (L k))
    (eqR : ∀ z ∈ U, R z = ∑ j, tagX z j • g j z)
    (eqL : ∀ k, ∀ z ∈ U, L k z = tagX z (k + 1) • g (k + 2) z - tagX z (k + 2) • g (k + 1) z)
    (i : Fin 3) :
    HasWeakDerivative U {letterX i} (twoTagTail d (columnOn U f)) fun z => (‖tagX z‖ ^ 2)⁻¹ •
      (tagX z i • twoTagTail d (columnOn U R) z -
        (tagX z (i + 1) • twoTagTail d (columnOn U (L (i + 2))) z -
          tagX z (i + 2) • twoTagTail d (columnOn U (L (i + 1))) z)) := by
  have mU := openU.measurableSet
  refine .of_local fun ψ hψ => ?_
  obtain ⟨Ω, φ, hΩ, sub, inU, hφ, one⟩ := exists_tail_cutoff exh openU hψ
  have lf := hf.locallyL2 mU
  set G : Fin 3 → Column 6 H := fun j =>
    cutFunction (cutDeriv (letterX j) φ) f + cutFunction φ (g j) with hG
  have value (j) := cut_value lf (hg j) hφ one (letterX j)
  -- the components of `x` times the localized gradient
  have mem (j l : Fin 3) : MemLp (fun z => tagX z j • G l z) 2 volume := by
    let c (θ : Cutoff 6) : Cutoff 6 := ⟨fun z => tagX z j * θ z,
      ((EuclideanSpace.proj j : Phys →L[ℝ] ℝ).comp tagX).contDiff.mul θ.contDiff,
      θ.hasCompactSupport.mul_left, fun _ _ => trivial⟩
    have sup (θ : Cutoff 6) (hθ : tsupport (⇑θ) ⊆ U) : tsupport (⇑(c θ)) ⊆ U :=
      (tsupport_mul_subset_right (f := fun z => tagX z j) (g := θ)).trans hθ
    have hd := (tsupport_cutDeriv (letterX l) φ).trans hφ
    refine ((lf _ (sup _ hd)).add (hg l _ (sup φ hφ))).ae_eq ?_
    filter_upwards [cutFunction_ae lf hd, cutFunction_ae (hg l) hφ,
      Lp.coeFn_add (cutFunction (cutDeriv (letterX l) φ) f) (cutFunction φ (g l))] with z h₁ h₂ h₃
    rw [hG, h₃, Pi.add_apply, Pi.add_apply, h₁, h₂, smul_add, smul_smul, smul_smul]
    rfl
  have mR : MemLp (fun z => ∑ j, tagX z j • G j z) 2 volume := memLp_finsetSum _ fun j _ => mem j j
  have mL (k : Fin 3) : MemLp
      (fun z => tagX z (k + 1) • G (k + 2) z - tagX z (k + 2) • G (k + 1) z) 2 volume :=
    (mem _ _).sub (mem _ _)
  obtain ⟨h, deriv, eq⟩ := twoTagTail_gradient d
    (fun j => (weak j).cut lf (hg j) hφ) (jetColumn_ae mR) (fun k => jetColumn_ae (mL k))
  refine ⟨_, _, deriv i, ?_⟩
  have e₁ := twoTagTail_local (d := d) hΩ (u := cutFunction φ f) (v := columnOn U f) (by
    filter_upwards [value 0, columnOn_eq hf mU] with z h₁ h₂ hz
    rw [(h₁ hz).1, h₂ (inU hz)])
  have e₂ := twoTagTail_local (d := d) hΩ (v := columnOn U R) (by
    filter_upwards [ae_all_iff.mpr value, columnOn_eq hR mU, jetColumn_ae mR] with z h₁ h₂ h₃ hz
    rw [h₃, h₂ (inU hz), eqR z (inU hz)]
    exact Finset.sum_congr rfl fun j _ => by rw [(h₁ j hz).2])
  have e₃ (k : Fin 3) := twoTagTail_local (d := d) hΩ (v := columnOn U (L k)) (by
    filter_upwards [ae_all_iff.mpr value, columnOn_eq (hL k) mU, jetColumn_ae (mL k)]
      with z h₁ h₂ h₃ hz
    rw [h₃, h₂ (inU hz), eqL k z (inU hz)]
    exact congrArg₂ _ (by rw [(h₁ _ hz).2]) (by rw [(h₁ _ hz).2]))
  filter_upwards [e₁, e₂, e₃ (i + 1), e₃ (i + 2), eq i] with z h₁ h₂ h₃ h₄ h₅ hz
  have hz := sub hz
  refine ⟨h₁ hz, ?_⟩
  have ne : ‖tagX z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (off z (inU hz)))
  rw [← h₂ hz, ← h₃ hz, ← h₄ hz, ← h₅, smul_smul, inv_mul_cancel₀ ne, one_smul]

/-! ## The classes -/

namespace Weighted

variable {ρ σ B : ℝ} {q : ℤ} {p s : ℕ} {f : Euclid 6 → H}

theorem squareBound (h : Weighted ρ σ q p s B f) (hρ : ρ ≤ 1) (hq : 0 ≤ q) :
    SquareBound (punctured ρ σ) B f := by
  have := (h.bound_of (zero_mem_tagOrder p s) h.locallyL2 (.refl f)).weaken hρ (l := 0)
    (by rw [orderX_zero]; omega)
  simpa only [zpow_zero, one_smul] using this

theorem sub {B' : ℝ} {g : Euclid 6 → H} (h : Weighted ρ σ q p s B f)
    (h' : Weighted ρ σ q p s B' g) : Weighted ρ σ q p s (B + B') fun z => f z - g z := by
  have := h.add (h'.fibre (-ContinuousLinearMap.id ℝ H) zero_le_one
    (by rw [norm_neg]; exact ContinuousLinearMap.norm_id_le))
  rw [one_mul] at this
  exact this.congr (.of_forall fun z _ => sub_eq_add_neg _ _)

/-- The tail contracts the classes with derivatives in the second tag only. -/
theorem tail_zero (h : Weighted ρ σ q 0 s B f) (hρ : ρ ≤ 1) (hq : 0 ≤ q) (d : ℕ) :
    Weighted ρ σ q 0 s B (twoTagTail d (columnOn (punctured ρ σ) f)) := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  have openU := isOpen_punctured ρ σ
  have flat {c : Multiset (Fin 6)} (hc : c ∈ tagOrder 0 s) :
      SquareBound (punctured ρ σ) B (J c) := by
    have := (bound c hc).weaken hρ (l := 0) (by have := hc.1; omega)
    simpa only [zpow_zero, one_smul] using this
  refine ⟨fun c => twoTagTail d (columnOn (punctured ρ σ) (J c)),
    .of_step (isLowerSet_tagOrder 0 s) (fun c _ => Lp.locallyL2 _) fun i b hb => ?_, rfl,
    fun c hc => ?_⟩
  · have hb' := isLowerSet_tagOrder 0 s (Multiset.le_cons_self b i) hb
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
    · have := hb.1
      rw [orderX_cons_letterX] at this
      omega
    · exact (jet.step hb).tail_second (tagExhausted_punctured ρ σ) openU (flat hb') (flat hb)
  · exact SquareBound.tail (tagProduct_punctured ρ σ)
      (η := fun r => r ^ ((orderX c : ℤ) - q)) (measurable_id.pow_const _) (flat hc) (bound c hc)

end Weighted

/-- Multiplication by a coordinate of the first tag. -/
theorem exists_coordinate_bound.{u} (p s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ρ σ : ℝ} {q : ℤ} {B : ℝ} {f : Euclid 6 → H} (i : Fin 3), Weighted ρ σ q p s B f →
        Weighted ρ σ (q + 1) p s (C * B) fun z => tagX z i • f z := by
  have each (i : Fin 3) := exists_homogeneous_bound.{u} (g := fun x : Phys => x i) (a := 1)
    (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).contDiff.contDiffOn
    (fun t _ x _ => by rw [zpow_one]; rfl) p s
  choose C hC₀ hC using each
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC₀ i, ?_⟩
  intro H _ _ _ ρ σ q B f i h
  exact (hC i h).mono le_rfl le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC₀ j) (Finset.mem_univ i)) h.nonneg)

private theorem contDiffOn_inv_sq :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Phys => (‖x‖ ^ 2)⁻¹) {0}ᶜ :=
  (contDiff_norm_sq ℝ).contDiffOn.inv fun _ hx => pow_ne_zero _ (norm_ne_zero_iff.mpr hx)

private theorem inv_sq_homogeneous (t : ℝ) (x : Phys) :
    (‖t • x‖ ^ 2)⁻¹ = t ^ (-2 : ℤ) * (‖x‖ ^ 2)⁻¹ := by
  rw [norm_smul, mul_pow, mul_inv, Real.norm_eq_abs, sq_abs, zpow_neg]
  rfl

/-- **The tail preserves the classes.** For `q ≥ 0` the tail is bounded on the functions that vanish
to the order `q` on the axis, with a constant that depends on the number of derivatives only. -/
theorem exists_weighted_tail.{u} (p s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {ρ σ : ℝ} {q : ℤ} {B : ℝ} {f : Euclid 6 → H} (d : ℕ),
      ρ ≤ 1 → 0 ≤ q → Weighted ρ σ q p s B f →
        Weighted ρ σ q p s (C * B) (twoTagTail d (columnOn (punctured ρ σ) f)) := by
  induction p with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro H _ _ _ _ ρ σ q B f d hρ hq h
    rw [one_mul]
    exact h.tail_zero hρ hq d
  | succ p ih =>
    obtain ⟨C, hC₀, hC⟩ := ih
    obtain ⟨D, hD₀, hD⟩ := exists_coordinate_bound.{u} p s
    obtain ⟨E, hE₀, hE⟩ := exists_homogeneous_bound.{u} contDiffOn_inv_sq (a := -2)
      (fun t _ x _ => inv_sq_homogeneous t x) p s
    refine ⟨1 + E * (D * (C * (D * 1 + D * 1 + D * 1)) + (D * (C * (D * 1 + D * 1)) +
      D * (C * (D * 1 + D * 1)))), by positivity, ?_⟩
    intro H _ _ _ _ ρ σ q B f d hρ hq h
    have hB := h.nonneg
    have openU := isOpen_punctured ρ σ
    choose g weak hg using fun i => h.gradient i
    have prod (j l : Fin 3) : Weighted ρ σ q p s (D * B) fun z => tagX z j • g l z := by
      have := hD j (hg l)
      rwa [sub_add_cancel] at this
    have hR : Weighted ρ σ q p s (D * B + D * B + D * B) fun z => ∑ j, tagX z j • g j z := by
      refine (((prod 0 0).add (prod 1 1)).add (prod 2 2)).congr (.of_forall fun z _ => ?_)
      exact Fin.sum_univ_three _
    have hL (k : Fin 3) := (prod (k + 1) (k + 2)).sub (prod (k + 2) (k + 1))
    have low := h.mono le_rfl le_rfl (Nat.zero_le _) le_rfl le_rfl
    refine Weighted.integrate ((low.tail_zero hρ hq d).mono le_rfl le_rfl le_rfl le_rfl
      (le_mul_of_one_le_left hB (le_add_of_nonneg_right (by positivity)))) fun i => ?_
    refine ⟨_, HasWeakDerivative.tail_first (d := d) (tagExhausted_punctured ρ σ) openU
      (fun z hz => hz.2) (h.squareBound hρ hq) (fun j => (hg j).locallyL2) weak
      (hR.squareBound hρ hq) (fun k => (hL k).squareBound hρ hq) (fun _ _ => rfl)
      (fun _ _ _ => rfl) i, ?_⟩
    have main := hE ((hD i (hC d hρ hq hR)).sub ((hD (i + 1) (hC d hρ hq (hL (i + 2)))).sub
      (hD (i + 2) (hC d hρ hq (hL (i + 1))))))
    rw [show q + 1 + -2 = q - 1 by ring] at main
    refine main.mono le_rfl le_rfl le_rfl le_rfl ?_
    calc _ = E * (D * (C * (D * 1 + D * 1 + D * 1)) + (D * (C * (D * 1 + D * 1)) +
          D * (C * (D * 1 + D * 1)))) * B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB

end ThermalCrystals.Ground.LiftRegularity
