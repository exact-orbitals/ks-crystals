module

public import ThermalCrystals.Ground.TagCoordinates
public import ThermalCrystals.Ground.CoordinateDerivative
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # A column in two tags is a column in `x` with values in columns in `y`

`L²(ℝ⁶; E)` is isometric to `L²(ℝ³; L²(ℝ³; E))` by currying in the two tag positions, and the
difference quotients in the letters of the two tags become the difference quotient in `x` and the
pointwise difference quotient in `y`. The target need not be separable: compactly supported
continuous functions are dense and are curried directly.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open ThermalCrystals.Ground.ColumnRegularity
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

section Curry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Joint" => Lp E 2 (volume : Measure (Phys × Phys))
local notation "Nested" => Lp (Lp E 2 (volume : Measure Phys)) 2 (volume : Measure Phys)

/-- The slices of `q` are those of `u`. -/
private def Curried (u : Joint) (q : Nested) : Prop :=
  ∀ᵐ x ∂(volume : Measure Phys), ⇑(q x) =ᵐ[volume] fun y => u (x, y)

private theorem slices {F : Type*} {f g : Phys × Phys → F} (h : f =ᵐ[volume] g) :
    ∀ᵐ x ∂(volume : Measure Phys), (fun y => f (x, y)) =ᵐ[volume] fun y => g (x, y) :=
  Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) (p := fun z => f z = g z) h

private theorem Curried.add {u v : Joint} {p q : Nested} (hu : Curried u p) (hv : Curried v q) :
    Curried (u + v) (p + q) := by
  filter_upwards [hu, hv, Lp.coeFn_add p q, slices (Lp.coeFn_add u v)] with x h1 h2 h3 h4
  rw [h3, Pi.add_apply]
  filter_upwards [Lp.coeFn_add (p x) (q x), h1, h2, h4] with y a b c d
  rw [a, Pi.add_apply, b, c, d, Pi.add_apply]

private theorem Curried.smul {u : Joint} {p : Nested} (c : ℝ) (hu : Curried u p) :
    Curried (c • u) (c • p) := by
  filter_upwards [hu, Lp.coeFn_smul c p, slices (Lp.coeFn_smul c u)] with x h1 h2 h3
  rw [h2, Pi.smul_apply]
  filter_upwards [Lp.coeFn_smul c (p x), h1, h3] with y a b d
  rw [a, Pi.smul_apply, b, d, Pi.smul_apply]

private theorem Curried.unique {u : Joint} {p q : Nested} (hp : Curried u p) (hq : Curried u q) :
    p = q := by
  refine Lp.ext ?_
  filter_upwards [hp, hq] with x a b
  exact Lp.ext (a.trans b.symm)

private theorem norm_sq_integral {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem Curried.norm_eq {u : Joint} {p : Nested} (h : Curried u p) : ‖p‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have square : Integrable (fun z => ‖u z‖ ^ 2) (volume : Measure (Phys × Phys)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have square' : Integrable (fun z => ‖u z‖ ^ 2)
      ((volume : Measure Phys).prod (volume : Measure Phys)) := square
  rw [norm_sq_integral, norm_sq_integral]
  refine Eq.trans ?_ (integral_prod (μ := (volume : Measure Phys)) (ν := (volume : Measure Phys))
    _ square').symm
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [norm_sq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

/-- A compactly supported continuous function is curried slice by slice. -/
private theorem exists_curried_continuous {g : Phys × Phys → E} (cont : Continuous g)
    (compact : HasCompactSupport g) (mem : MemLp g 2 volume) :
    ∃ q : Nested, Curried (mem.toLp g) q := by
  set K₁ : Set Phys := Prod.fst '' tsupport g with hK₁
  set K₂ : Set Phys := Prod.snd '' tsupport g with hK₂
  have c1 : IsCompact K₁ := compact.image continuous_fst
  have c2 : IsCompact K₂ := compact.image continuous_snd
  have out₂ (x y : Phys) (hy : y ∉ K₂) : g (x, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hy ⟨(x, y), h, rfl⟩
  have out₁ (x y : Phys) (hx : x ∉ K₁) : g (x, y) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, y), h, rfl⟩
  have slice (x : Phys) : MemLp (fun y => g (x, y)) 2 volume :=
    (cont.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro c2 fun y hy => out₂ x y hy)
  let F (x : Phys) : Lp E 2 (volume : Measure Phys) := (slice x).toLp _
  set one : Lp ℝ 2 (volume : Measure Phys) :=
    indicatorConstLp 2 c2.measurableSet c2.measure_lt_top.ne (1 : ℝ) with hone
  have Fcont : Continuous F := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    set η : ℝ := ε / (‖one‖ + 1) with hη
    have ηpos : 0 < η := div_pos hε (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    obtain ⟨δ, δpos, close⟩ := Metric.uniformContinuous_iff.mp
      (compact.uniformContinuous_of_continuous cont) η ηpos
    refine ⟨δ, δpos, fun x' hx' => ?_⟩
    have bound : ‖F x' - F x‖ ≤ η * ‖one‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (F x') (F x), (slice x').coeFn_toLp, (slice x).coeFn_toLp,
        indicatorConstLp_coeFn (p := 2) (hs := c2.measurableSet) (hμs := c2.measure_lt_top.ne)
          (c := (1 : ℝ))] with y h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, hone, h4]
      by_cases hy : y ∈ K₂
      · rw [indicator_of_mem hy, norm_one, mul_one, ← dist_eq_norm]
        refine (close ?_).le
        rw [Prod.dist_eq, dist_self]
        exact max_lt hx' δpos
      · rw [out₂ x' y hy, out₂ x y hy, sub_zero, norm_zero, indicator_of_notMem hy, norm_zero,
          mul_zero]
    rw [dist_eq_norm]
    refine bound.trans_lt ?_
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  have Fsupp : HasCompactSupport F := by
    refine HasCompactSupport.intro c1 fun x hx => ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
    filter_upwards [(slice x).coeFn_toLp] with y hy
    rw [hy, out₁ x y hx, Pi.zero_apply]
  have Fmem : MemLp F 2 volume := Fcont.memLp_of_hasCompactSupport Fsupp
  refine ⟨Fmem.toLp F, ?_⟩
  filter_upwards [Fmem.coeFn_toLp, slices mem.coeFn_toLp] with x h1 h2
  rw [h1]
  exact (slice x).coeFn_toLp.trans h2.symm

private theorem exists_curried (u : Joint) : ∃ q : Nested, Curried u q := by
  -- continuous approximations
  have approx (m : ℕ) : ∃ (v : Joint) (q : Nested), Curried v q ∧ ‖v - u‖ ≤ 1 / ((m : ℝ) + 1) := by
    have pos : 0 < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
    obtain ⟨g, compact, close, cont, mem⟩ :=
      (Lp.memLp u).exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
        (ε := ENNReal.ofReal (1 / ((m : ℝ) + 1))) (by simpa using pos)
    obtain ⟨q, hq⟩ := exists_curried_continuous cont compact mem
    refine ⟨mem.toLp g, q, hq, ?_⟩
    rw [← dist_eq_norm, dist_comm, Lp.dist_def]
    refine ENNReal.toReal_le_of_le_ofReal pos.le (le_trans (le_of_eq ?_) close)
    refine eLpNorm_congr_ae ?_
    filter_upwards [mem.coeFn_toLp] with z hz
    rw [Pi.sub_apply, Pi.sub_apply, hz]
  choose v q curried close using approx
  have vlim : Tendsto v atTop (𝓝 u) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) close tendsto_one_div_add_atTop_nhds_zero_nat)
  have cauchy : CauchySeq q := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp vlim.cauchySeq ε hε
    refine ⟨N, fun a ha b hb => ?_⟩
    have difference : Curried (v a - v b) (q a - q b) := by
      simpa only [sub_eq_add_neg, neg_one_smul] using (curried a).add ((curried b).smul (-1))
    rw [dist_eq_norm, difference.norm_eq, ← dist_eq_norm]
    exact hN a ha b hb
  obtain ⟨p, plim⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨p, ?_⟩
  -- a common subsequence converging almost everywhere
  obtain ⟨s, smono, sae⟩ := (tendstoInMeasure_of_tendsto_Lp plim).exists_seq_tendsto_ae
  obtain ⟨t, tmono, tae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (vlim.comp smono.tendsto_atTop)).exists_seq_tendsto_ae
  have joint : ∀ᵐ x ∂(volume : Measure Phys), ∀ᵐ y ∂(volume : Measure Phys),
      Tendsto (fun k => v (s (t k)) (x, y)) atTop (𝓝 (u (x, y))) :=
    Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
      (p := fun z => Tendsto (fun k => v (s (t k)) z) atTop (𝓝 (u z))) tae
  have each : ∀ᵐ x ∂(volume : Measure Phys), ∀ k,
      ⇑(q (s (t k)) x) =ᵐ[volume] fun y => v (s (t k)) (x, y) :=
    ae_all_iff.mpr fun k => curried (s (t k))
  filter_upwards [sae, joint, each] with x hx hj he
  have slice : Tendsto (fun k => q (s (t k)) x) atTop (𝓝 (p x)) := hx.comp tmono.tendsto_atTop
  obtain ⟨w, wmono, wae⟩ := (tendstoInMeasure_of_tendsto_Lp slice).exists_seq_tendsto_ae
  filter_upwards [wae, hj, ae_all_iff.mpr he] with y h1 h2 h3
  refine tendsto_nhds_unique h1 ((h2.comp wmono.tendsto_atTop).congr fun k => ?_)
  exact (h3 (w k)).symm

private theorem exists_curry_isometry :
    ∃ C : Joint →ₗᵢ[ℝ] Nested, ∀ u, Curried u (C u) := by
  choose curry curry_spec using (exists_curried (E := E))
  exact ⟨{ toFun := curry
           map_add' := fun u v => (curry_spec (u + v)).unique ((curry_spec u).add (curry_spec v))
           map_smul' := fun c u => (curry_spec (c • u)).unique ((curry_spec u).smul c)
           norm_map' := fun u => (curry_spec u).norm_eq }, curry_spec⟩

private theorem curry_surjective (C : Joint →ₗᵢ[ℝ] Nested) (spec : ∀ u, Curried u (C u)) :
    Function.Surjective C := by
  have closed : IsClosed (range C) := C.isometry.isClosedEmbedding.isClosed_range
  intro p
  change p ∈ range C
  refine Lp.induction (p := 2) (by norm_num) (motive := fun p => p ∈ range C) ?_ ?_ closed p
  · intro g s hs finite
    rw [Lp.simpleFunc.coe_indicatorConst]
    set χ : Lp ℝ 2 (volume : Measure Phys) := indicatorConstLp 2 hs finite.ne (1 : ℝ) with hχ
    have gsq : Integrable (fun y => ‖g y‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have χsq : Integrable (fun x => ‖χ x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable χ)).mp (Lp.memLp χ)
    have meas : AEStronglyMeasurable (fun z : Phys × Phys => χ z.1 • g z.2) volume := by
      rw [Measure.volume_eq_prod]
      exact (Lp.aestronglyMeasurable χ).comp_fst.smul (Lp.aestronglyMeasurable g).comp_snd
    have mem : MemLp (fun z : Phys × Phys => χ z.1 • g z.2) 2 volume := by
      refine (memLp_two_iff_integrable_sq_norm meas).mpr ?_
      simp only [norm_smul, mul_pow]
      rw [Measure.volume_eq_prod]
      exact χsq.mul_prod gsq
    refine ⟨mem.toLp _, (spec _).unique ?_⟩
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := finite.ne) (c := g),
      indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := finite.ne) (c := (1 : ℝ)),
      slices mem.coeFn_toLp] with x h1 h2 h3
    rw [h1]
    have value : (s.indicator (fun _ => g) x : Lp E 2 (volume : Measure Phys)) = χ x • g := by
      rw [hχ, h2]
      by_cases hx : x ∈ s <;> simp [hx]
    rw [value]
    filter_upwards [Lp.coeFn_smul (χ x) g, h3] with y a b
    rw [a, b, Pi.smul_apply]
  · rintro f g hf hg - ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, (C.map_add a b).trans (congrArg₂ (· + ·) ha hb)⟩

end Curry

private theorem exists_equiv_comp {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (C : B →ₗᵢ[ℝ] D) (T : A →ₗᵢ[ℝ] B) (hC : Function.Surjective C) (hT : Function.Surjective T) :
    ∃ Φ : A ≃ₗᵢ[ℝ] D, ∀ u, Φ u = C (T u) :=
  ⟨LinearIsometryEquiv.ofSurjective (C.comp T) (hC.comp hT), fun _ => rfl⟩

/-- An isometry which intertwines two translations intertwines the difference quotients. -/
private theorem map_difference {n m : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (Φ : Column n E ≃ₗᵢ[ℝ] Column m F) (a : Fin n) (b : Fin m) (h : ℝ)
    (step : ∀ u, Φ (translate (h • EuclideanSpace.single a (1:ℝ)) u) =
      translate (h • EuclideanSpace.single b (1:ℝ)) (Φ u)) (u : Column n E) :
    Φ (coordinateDifference a h u) = coordinateDifference b h (Φ u) := by
  simp only [coordinateDifference_apply, difference, map_smul, map_sub, step]

/-- The same when the translation acts on the values. -/
private theorem map_difference_pointwise {n : ℕ} {E F X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace X] {μ : Measure X} (Φ : Column n E ≃ₗᵢ[ℝ] Lp F 2 μ) (a : Fin n) (h : ℝ)
    (T : F →L[ℝ] F)
    (step : ∀ u, Φ (translate (h • EuclideanSpace.single a (1:ℝ)) u) = T.compLpL 2 μ (Φ u))
    (u : Column n E) :
    Φ (coordinateDifference a h u) =
      (h⁻¹ • (T - ContinuousLinearMap.id ℝ F)).compLpL 2 μ (Φ u) := by
  have value : (h⁻¹ • (T - ContinuousLinearMap.id ℝ F)).compLpL 2 μ (Φ u) =
      h⁻¹ • (T.compLpL 2 μ (Φ u) - Φ u) := by
    refine Lp.ext ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ)
        (h⁻¹ • (T - ContinuousLinearMap.id ℝ F)) (Φ u),
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) T (Φ u),
      Lp.coeFn_smul h⁻¹ (T.compLpL 2 μ (Φ u) - Φ u),
      Lp.coeFn_sub (T.compLpL 2 μ (Φ u)) (Φ u)] with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h4, Pi.sub_apply, h2]
    rfl
  rw [value, coordinateDifference_apply]
  simp only [difference, map_smul, map_sub, step]

/-- The currying isometry, read on slices. -/
private theorem exists_slicing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ∃ Φ : Column 6 E ≃ₗᵢ[ℝ] Column 3 (Column 3 E),
      ∀ u : Column 6 E, ∀ᵐ x ∂(volume : Measure Phys),
        ⇑(Φ u x) =ᵐ[volume] fun y => u (jointTagCoords.symm (x, y)) := by
  have forward : MeasurePreserving (⇑jointTagCoords) volume volume := jointTagCoords_preserving
  have backward : MeasurePreserving (⇑jointTagCoords.symm) volume volume :=
    MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv forward
  -- read a column in the joint coordinates
  have joint : ∃ T : Column 6 E →ₗᵢ[ℝ] Lp E 2 (volume : Measure (Phys × Phys)),
      (∀ u : Column 6 E, ⇑(T u) =ᵐ[volume] fun z => u (jointTagCoords.symm z)) ∧
        Function.Surjective T := by
    refine ⟨Lp.compMeasurePreservingₗᵢ ℝ (⇑jointTagCoords.symm) backward,
      fun u => Lp.coeFn_compMeasurePreserving u backward, fun f => ?_⟩
    refine ⟨Lp.compMeasurePreserving (⇑jointTagCoords) forward f, Lp.ext ?_⟩
    have back := backward.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f forward)
    filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving (⇑jointTagCoords) forward f) backward, back] with z a b
    refine a.trans (b.trans ?_)
    change f (jointTagCoords (jointTagCoords.symm z)) = f z
    rw [jointTagCoords.apply_symm_apply]
  obtain ⟨T, T_ae, T_surj⟩ := joint
  obtain ⟨C, hC⟩ := exists_curry_isometry (E := E)
  obtain ⟨Φ, hΦ⟩ := exists_equiv_comp C T (curry_surjective C hC) T_surj
  refine ⟨Φ, fun u => ?_⟩
  have value : Φ u = C (T u) := hΦ u
  rw [value]
  filter_upwards [hC (T u), slices (T_ae u)] with x a b
  exact a.trans b

/-! Currying and coordinate difference quotients -/
theorem exists_tagCurry (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ∃ Φ : Column 6 E ≃ₗᵢ[ℝ] Column 3 (Column 3 E),
      (∀ u : Column 6 E, ∀ᵐ x ∂(volume : Measure Phys),
        ⇑(Φ u x) =ᵐ[volume] fun y => u (jointTagCoords.symm (x, y))) ∧
      (∀ i h u, Φ (coordinateDifference (letterX i) h u) = coordinateDifference i h (Φ u)) ∧
      ∀ i h u, Φ (coordinateDifference (letterY i) h u) =
        (coordinateDifference i h).compLpL 2 volume (Φ u) := by
  refine (exists_slicing E).elim fun Φ spec => ?_
  have backward : MeasurePreserving (⇑jointTagCoords.symm) volume volume :=
    MeasurePreserving.symm jointTagCoords.toHomeomorph.toMeasurableEquiv jointTagCoords_preserving
  have shifted (a : Euclid 6) (u : Column 6 E) : ∀ᵐ x ∂(volume : Measure Phys),
      ⇑(Φ (translate a u) x) =ᵐ[volume] fun y => u (jointTagCoords.symm (x, y) + a) := by
    have moved : (fun z => (translate a u : Column 6 E) (jointTagCoords.symm z)) =ᵐ[volume]
        fun z => u (jointTagCoords.symm z + a) :=
      backward.quasiMeasurePreserving.ae_eq_comp (translate_ae a u)
    filter_upwards [spec (translate a u), slices moved] with x h1 h2
    exact h1.trans h2
  have split (x y : Phys) (a : Euclid 6) :
      jointTagCoords.symm (x, y) + a =
        jointTagCoords.symm (x + tagX a, y + tagY a) := by
    apply jointTagCoords.injective
    rw [map_add, jointTagCoords.apply_symm_apply, jointTagCoords.apply_symm_apply]
    rfl
  have letterX_step (i : Fin 3) (h : ℝ) (u : Column 6 E) :
      Φ (translate (h • EuclideanSpace.single (letterX i) (1:ℝ)) u) =
        translate (h • EuclideanSpace.single i (1:ℝ)) (Φ u) := by
    refine Lp.ext ?_
    have source := (measurePreserving_add_right (volume : Measure Phys)
      (h • EuclideanSpace.single i (1:ℝ))).quasiMeasurePreserving.ae (spec u)
    filter_upwards [shifted (h • EuclideanSpace.single (letterX i) (1:ℝ)) u, source,
      translate_ae (h • EuclideanSpace.single i (1:ℝ)) (Φ u)] with x h1 h2 h3
    refine Lp.ext ?_
    rw [h3]
    refine h1.trans (Filter.EventuallyEq.trans (Eventually.of_forall fun y => ?_) h2.symm)
    change u (_ + _) = u _
    rw [split, map_smul, map_smul, tagX_single_letterX, tagY_single_letterX, smul_zero, add_zero]
  have letterY_step (i : Fin 3) (h : ℝ) (u : Column 6 E) :
      Φ (translate (h • EuclideanSpace.single (letterY i) (1:ℝ)) u) =
        (translate (h • EuclideanSpace.single i (1:ℝ))).toContinuousLinearMap.compLpL 2 volume
          (Φ u) := by
    refine Lp.ext ?_
    filter_upwards [shifted (h • EuclideanSpace.single (letterY i) (1:ℝ)) u, spec u,
      ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (volume : Measure Phys))
        (translate (h • EuclideanSpace.single i (1:ℝ))).toContinuousLinearMap (Φ u)] with x h1 h2 h3
    refine Lp.ext ?_
    rw [h3]
    have inner := (measurePreserving_add_right (volume : Measure Phys)
      (h • EuclideanSpace.single i (1:ℝ))).quasiMeasurePreserving.ae_eq_comp h2
    refine h1.trans (Filter.EventuallyEq.trans ?_
      (translate_ae (h • EuclideanSpace.single i (1:ℝ)) (Φ u x)).symm)
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun y => ?_) inner.symm
    change u (_ + _) = u _
    rw [split, map_smul, map_smul, tagX_single_letterY, tagY_single_letterY, smul_zero, add_zero]
  refine ⟨Φ, spec, fun i h u => ?_, fun i h u => ?_⟩
  · exact map_difference Φ (letterX i) i h (letterX_step i h) u
  · exact map_difference_pointwise Φ (letterY i) h
      (translate (h • EuclideanSpace.single i (1:ℝ))).toContinuousLinearMap (letterY_step i h) u

end ThermalCrystals.Ground.LiftRegularity
