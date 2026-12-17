import ThermalCrystals.Ground.G1OperatorLeibnizStatements

/-! # Testwise Leibniz rule for operator-valued physical conormal rows -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

universe u v

namespace ThermalCrystals.Ground.ColumnEngine

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [TopologicalSpace.SeparableSpace H]
variable [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem g1_indicator_weak_on {V : ConormalGenerator} {U O B : Set Phys}
    {u v : Phys → H} (d : V.WeakDerivativeOn U u v) (hOU : O ⊆ U) (hOB : O ⊆ B) :
    V.WeakDerivativeOn O (B.indicator u) (B.indicator v) := by
  intro φ hs hc hφ
  change (∫ x, V.adjointTest φ x • B.indicator u x) = -∫ x, φ x • B.indicator v x
  have hD : tsupport (V.adjointTest φ) ⊆ B := (V.adjointTest_support φ).trans (hφ.trans hOB)
  have hφB : tsupport φ ⊆ B := hφ.trans hOB
  have hEq (f : Phys → H) {ψ : Phys → ℝ} (hψ : tsupport ψ ⊆ B) :
      (fun x => ψ x • B.indicator f x) = fun x => ψ x • f x := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hψ hy))
      simp only [hz, zero_smul]
  rw [hEq u hD, hEq v hφB]
  exact d φ hs hc (hφ.trans hOU)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [CompleteSpace K] in
/-- Compactly supported tests only require measurability of the product on
that test's support. The bounds use the local input norm and not any global
integrability or a topology on the space of multipliers. -/
private theorem g1_test_apply_integrable {U : Set Phys} {u : Phys → H}
    (hu : LocallyIntegrableOn u U volume) {T : Phys → H →L[ℝ] K}
    (hm : AEStronglyMeasurable (fun x => T x (u x)) (volume.restrict U))
    {φ : Phys → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    {C : ℝ} (hC : ∀ x ∈ tsupport φ, ‖T x‖ ≤ C) :
    Integrable (fun x => φ x • T x (u x)) := by
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hφ
  have hK : IsCompact (tsupport φ) := hc
  have hIn := hu.integrableOn_compact_subset hs hK
  have hμ : (volume : Measure Phys).restrict (tsupport φ) ≤ volume.restrict U :=
    Measure.restrict_mono hs le_rfl
  have hbounded : IntegrableOn (fun x => φ x • T x (u x)) (tsupport φ) := by
    refine (hIn.norm.const_mul (A * C)).mono' (hφ.aestronglyMeasurable.smul (hm.mono_measure hμ)) ?_
    filter_upwards [ae_restrict_mem₀ hK.measurableSet.nullMeasurableSet] with x hx
    have hp : ‖T x (u x)‖ ≤ C * ‖u x‖ :=
      ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))
    have hprod := mul_le_mul (hA x) hp (norm_nonneg _) ((norm_nonneg _).trans (hA x))
    simpa only [norm_smul, mul_assoc] using hprod
  have hi := (integrable_indicator_iff hK.measurableSet).2 hbounded
  refine hi.congr (.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport φ
  · rw [indicator_of_mem hx]
  · simp only [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- One conormal product step on an open shell. Only the scalar matrix rows
of `T` have to be smooth, and only their derivative in the generator's
actual direction is identified. There is no operator-norm differentiability
or strong measurability of the family as an operator-valued function. The
three measurability hypotheses name just the products used by this row. -/
private theorem g1_conormal_operator_product_on {V : ConormalGenerator} {U : Set Phys} (ho : IsOpen U)
    {u v : Phys → H} (d : V.WeakDerivativeOn U u v)
    (hu : LocallyIntegrableOn u U volume) (hv : LocallyIntegrableOn v U volume)
    (T G : Phys → H →L[ℝ] K)
    (hs : ∀ (a : K) (b : H), ContDiffOn ℝ ∞ (fun x => (⟪a, T x b⟫_ℂ).re) U)
    (hd : ∀ x ∈ U, ∀ (a : K) (b : H), (⟪a, G x b⟫_ℂ).re =
      fderiv ℝ (fun y => (⟪a, T y b⟫_ℂ).re) x (V.generatorMap x))
    (cap : ∀ C : Set Phys, IsCompact C → C ⊆ U →
      ∃ A B : ℝ, ∀ x ∈ C, ‖T x‖ ≤ A ∧ ‖G x‖ ≤ B)
    (hTu : AEStronglyMeasurable (fun x => T x (u x)) (volume.restrict U))
    (hTv : AEStronglyMeasurable (fun x => T x (v x)) (volume.restrict U))
    (hGu : AEStronglyMeasurable (fun x => G x (u x)) (volume.restrict U)) :
    V.WeakDerivativeOn U (fun x => T x (u x)) (fun x => T x (v x) + G x (u x)) := by
  intro φ hφ hc hU
  change (∫ x, V.adjointTest φ x • T x (u x)) = -∫ x, φ x • (T x (v x) + G x (u x))
  have hdφ := V.adjointTest_smooth hφ
  have hsφ := V.adjointTest_support φ
  have hcφ := hc.of_isClosed_subset (isClosed_tsupport _) hsφ
  obtain ⟨C, D, hCD⟩ := cap (tsupport φ) hc hU
  have i₁ := g1_test_apply_integrable hu hTu hdφ.continuous hcφ (hsφ.trans hU)
    (fun x hx => (hCD x (hsφ hx)).1)
  have i₂ := g1_test_apply_integrable hu hGu hφ.continuous hc hU (fun x hx => (hCD x hx).2)
  have i₃ := g1_test_apply_integrable hv hTv hφ.continuous hc hU (fun x hx => (hCD x hx).1)
  obtain ⟨e, he, hBU⟩ := hc.exists_cthickening_subset_open ho hU
  let B := cthickening e (tsupport φ)
  let O := thickening e (tsupport φ)
  have hBO : O ⊆ B := thickening_subset_cthickening _ _
  have hO : IsOpen O := isOpen_thickening
  have hOU : O ⊆ U := hBO.trans hBU
  have hφO : tsupport φ ⊆ O := self_subset_thickening he _
  have hφB : tsupport φ ⊆ B := hφO.trans hBO
  have hB : IsCompact B := hc.cthickening
  have hu₀ : LocallyIntegrable (B.indicator u) (volume : Measure Phys) :=
    ((integrable_indicator_iff hB.measurableSet).2 (hu.integrableOn_compact_subset hBU hB)).locallyIntegrable
  have hv₀ : LocallyIntegrable (B.indicator v) (volume : Measure Phys) :=
    ((integrable_indicator_iff hB.measurableSet).2 (hv.integrableOn_compact_subset hBU hB)).locallyIntegrable
  have d₀ := g1_indicator_weak_on d hOU hBO
  let : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  apply ext_inner_left ℝ
  intro a
  let L : K →L[ℝ] ℝ := innerSL ℝ a
  let A : Phys → H →L[ℝ] ℝ := fun x => L.comp (T x)
  let D' : Phys → H →L[ℝ] ℝ := fun x => L.comp (G x)
  have cap' (x : Phys) (hx : x ∈ tsupport φ) : ‖A x‖ ≤ ‖L‖ * C ∧ ‖D' x‖ ≤ ‖L‖ * D := by
    constructor
    · exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hCD x hx).1 (norm_nonneg _))
    · exact (L.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hCD x hx).2 (norm_nonneg _))
  have row := d₀.multiplier_row hO hu₀ hv₀ A D'
    (fun b => (hs a b).mono hOU) (fun x hx b => hd x (hOU hx) a b) φ hφ hc hφO cap'
  have cut (f : Phys → H) (R : Phys → H →L[ℝ] ℝ) {ψ : Phys → ℝ}
      (hψ : tsupport ψ ⊆ B) :
      (fun x => ψ x * R x (B.indicator f x)) = fun x => ψ x * R x (f x) := by
    funext x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · have hz : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h))
      simp [hz]
  have erow : (∫ x, V.adjointTest φ x * A x (u x) + φ x * D' x (u x)) =
      -(∫ x, φ x * A x (v x)) := by
    have el : (fun x => V.adjointTest φ x * A x (B.indicator u x) + φ x * D' x (B.indicator u x)) =
        fun x => V.adjointTest φ x * A x (u x) + φ x * D' x (u x) := by
      funext x
      rw [congrFun (cut u A (hsφ.trans hφB)) x, congrFun (cut u D' hφB) x]
    rwa [el, cut v A hφB] at row
  change L (∫ x, V.adjointTest φ x • T x (u x)) = L (-∫ x, φ x • (T x (v x) + G x (u x)))
  simp only [smul_add]
  rw [map_neg, integral_add i₃ i₂, map_add, ← L.integral_comp_comm i₁,
    ← L.integral_comp_comm i₃, ← L.integral_comp_comm i₂]
  have j₁ := L.integrable_comp i₁
  have j₂ := L.integrable_comp i₂
  change Integrable (fun x => L (V.adjointTest φ x • T x (u x))) volume at j₁
  change Integrable (fun x => L (φ x • G x (u x))) volume at j₂
  simp only [map_smul, smul_eq_mul] at j₁ j₂
  change Integrable (fun x => V.adjointTest φ x * A x (u x)) volume at j₁
  change Integrable (fun x => φ x * D' x (u x)) volume at j₂
  rw [integral_add j₁ j₂] at erow
  simp only [map_smul, smul_eq_mul]
  change (∫ x, V.adjointTest φ x * A x (u x)) = -((∫ x, φ x * A x (v x)) + ∫ x, φ x * D' x (u x))
  linarith



section SeparableOutput

variable [TopologicalSpace.SeparableSpace K]

omit [CompleteSpace H] in
/-- A.e. measurability of all scalar matrix entries evaluated at the actual
column suffices for a.e. strong measurability of that action. This uses only
the separability of the fibres, not measurability in an operator norm. -/
private theorem g1_aestronglyMeasurable_action_on {U : Set Phys} (ho : IsOpen U)
    {u : Phys → H} (hu : AEStronglyMeasurable u (volume.restrict U))
    (T : Phys → H →L[ℝ] K)
    (hT : ∀ (a : K) (b : H), ContinuousOn (fun x => (⟪a, T x b⟫_ℂ).re) U) :
    AEStronglyMeasurable (fun x => T x (u x)) (volume.restrict U) := by
  classical
  let : InnerProductSpace ℝ K := InnerProductSpace.rclikeToReal ℂ K
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  have hm (a : K) : AEStronglyMeasurable (fun x => ⟪a, T x (u x)⟫_ℝ) (volume.restrict U) := by
    let f : H → Phys → ℝ := fun b => U.indicator (fun x => (⟪a, T x b⟫_ℂ).re)
    have hcont (x : Phys) : Continuous (fun b => f b x) := by
      by_cases hx : x ∈ U
      · simp only [f, indicator_of_mem hx]
        change Continuous (fun b => ((innerSL ℝ a).comp (T x)) b)
        exact ((innerSL ℝ a).comp (T x)).continuous
      · simp only [f, indicator_of_notMem hx, continuous_const]
    have hmeas (b : H) : Measurable (f b) :=
      (hT a b).measurable_piecewise continuousOn_const ho.measurableSet
    have hpair := measurable_uncurry_of_continuous_of_measurable hcont hmeas
    refine ((hpair.comp_aemeasurable (hu.aemeasurable.prodMk aemeasurable_id)).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem₀ ho.measurableSet.nullMeasurableSet] with x hx
    change U.indicator (fun t => (⟪a, T t (u x)⟫_ℂ).re) x = (⟪a, T x (u x)⟫_ℂ).re
    exact indicator_of_mem hx _
  obtain ⟨ι, basis, _⟩ := _root_.exists_hilbertBasis ℝ K
  have : Countable ι := by
    apply Pairwise.countable_of_isOpen_disjoint (s := fun j : ι => ball (basis j) (1 / 2))
      _ (fun _ => isOpen_ball) (fun j => ⟨basis j, mem_ball_self (by norm_num)⟩)
    intro i j hij
    apply Set.disjoint_left.2
    intro z hi hj
    have li : dist (basis i) z < 1/2 := (dist_comm _ _).trans_lt hi
    have lj : dist z (basis j) < 1/2 := hj
    have d0 := dist_triangle (basis i) z (basis j)
    rw [dist_eq_norm] at d0
    have he := norm_sub_sq_real (basis i) (basis j)
    rw [basis.orthonormal.1 i, basis.orthonormal.1 j, basis.orthonormal.2 hij] at he
    nlinarith [norm_nonneg (basis i - basis j)]
  obtain ⟨E, hE⟩ := exists_surjective_nat (Finset ι)
  let s (n : ℕ) : Finset ι := (Finset.range (n+1)).biUnion E
  have hst : Tendsto s atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun t => ?_
    obtain ⟨n, hn⟩ := hE t
    refine ⟨n, fun m hm => ?_⟩
    rw [← hn]
    exact Finset.subset_biUnion_of_mem E (Finset.mem_range.mpr (by omega))
  let f (n : ℕ) (x : Phys) : K := ∑ i ∈ s n, ⟪basis i, T x (u x)⟫_ℝ • basis i
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := f)
    (fun n => (s n).aestronglyMeasurable_fun_sum fun i _ => (hm (basis i)).smul aestronglyMeasurable_const)
    (.of_forall fun x => ?_)
  have ht : HasSum (fun i => ⟪basis i, T x (u x)⟫_ℝ • basis i) (T x (u x)) := by
    simpa only [HilbertBasis.repr_apply_apply] using basis.hasSum_repr (T x (u x))
  exact ht.comp hst

/-- On separable physical fibres the tested matrix hypotheses themselves
supply all three needed product measurabilities. There is still no
operator-valued measurability or differentiability requirement. -/
theorem g1_conormal_operator_product_holds : g1_conormal_operator_product_statement.{u,v} := by
  intro H _ _ _ _ K _ _ _ _ V U ho u v d hu hv T G hs hd cap
  have hT (a : K) (b : H) := (hs a b).continuousOn
  have hG (a : K) (b : H) : ContinuousOn (fun x => (⟪a, G x b⟫_ℂ).re) U :=
    ((((hs a b).fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply
      V.generatorMap.contDiff.contDiffOn).continuousOn).congr (fun x hx => hd x hx a b)
  exact g1_conormal_operator_product_on ho d hu hv T G hs hd cap
    (g1_aestronglyMeasurable_action_on ho hu.aestronglyMeasurable T hT)
    (g1_aestronglyMeasurable_action_on ho hv.aestronglyMeasurable T hT)
    (g1_aestronglyMeasurable_action_on ho hu.aestronglyMeasurable G hG)

end SeparableOutput


end ThermalCrystals.Ground.ColumnEngine
