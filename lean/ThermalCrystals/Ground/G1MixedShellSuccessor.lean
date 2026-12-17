import ThermalCrystals.Ground.G1MixedShellSuccessorStatements
import ThermalCrystals.Ground.TheoremJBSourceMultiplier
import ThermalCrystals.Ground.G1PhysicalT2Band
import ThermalCrystals.Ground.G1OperatorLeibniz

/-! # A mixed shell successor from the actual input rows and symbol bounds -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem g1_T2_slice_memLp_local (O Y : Set Phys) (f : Phys × Phys → H)
    (hf : MemLp f 2 (volume.restrict (O ×ˢ Y))) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict Y, MemLp (fun x => f (x,y)) 2 (volume.restrict O) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hf
  filter_upwards [(hf.integrable_norm_pow (by norm_num)).prod_left_ae,
    hf.aestronglyMeasurable.prodMk_right] with y hy₁ hy₂
  exact (memLp_two_iff_integrable_sq_norm hy₂).2 hy₁

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem g1_l2_add_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x + g x‖ ^ 2 ∂μ) ≤
      2 * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have iFg : Integrable (fun x => ‖f x + g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hf.add hg).aestronglyMeasurable).1 (hf.add hg)
  have iF : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have iG : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have iSum : Integrable (fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2) μ := iF.add iG
  calc
    _ ≤ ∫ x, 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) ∂μ := by
      apply integral_mono iFg (iSum.const_mul _)
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]
    _ = _ := by rw [integral_const_mul, integral_add iF iG]

/-- A measurable real scalar matrix field on the joint chart acts measurably
on a strongly measurable physical column. There is no measurable operator-space
valued map in this statement. -/
private theorem g1_joint_asm_action {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} {A : Set X} (hA : MeasurableSet A) {u : X → H}
    (hu : AEStronglyMeasurable u (μ₀.restrict A)) (T : X → H →L[ℝ] H)
    (hT : ∀ a b : H, Measurable (A.indicator (fun x => (⟪a, T x b⟫_ℂ).re))) :
    AEStronglyMeasurable (fun x => T x (u x)) (μ₀.restrict A) := by
  classical
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hm (a : H) : AEStronglyMeasurable (fun x => ⟪a, T x (u x)⟫_ℝ) (μ₀.restrict A) := by
    let f : H → X → ℝ := fun b => A.indicator (fun x => (⟪a, T x b⟫_ℂ).re)
    have hcont (x : X) : Continuous (fun b => f b x) := by
      by_cases hx : x ∈ A
      · simp only [f, indicator_of_mem hx]
        change Continuous (fun b => ((innerSL ℝ a).comp (T x)) b)
        exact ((innerSL ℝ a).comp (T x)).continuous
      · simp only [f, indicator_of_notMem hx, continuous_const]
    have hpair := measurable_uncurry_of_continuous_of_measurable hcont (fun b => hT a b)
    refine ((hpair.comp_aemeasurable (hu.aemeasurable.prodMk aemeasurable_id)).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem₀ hA.nullMeasurableSet] with x hx
    change A.indicator (fun t => (⟪a, T t (u x)⟫_ℂ).re) x = (⟪a, T x (u x)⟫_ℂ).re
    exact indicator_of_mem hx _
  obtain ⟨ι, basis, _⟩ := _root_.exists_hilbertBasis ℝ H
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
  let f (n : ℕ) (x : X) : H := ∑ i ∈ s n, ⟪basis i, T x (u x)⟫_ℝ • basis i
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := f)
    (fun n => (s n).aestronglyMeasurable_fun_sum fun i _ => (hm (basis i)).smul aestronglyMeasurable_const)
    (.of_forall fun x => ?_)
  have ht : HasSum (fun i => ⟪basis i, T x (u x)⟫_ℝ • basis i) (T x (u x)) := by
    simpa only [HilbertBasis.repr_apply_apply] using basis.hasSum_repr (T x (u x))
  exact ht.comp hst

/-- Read one source successor in the dilation/receiver array on a fixed
physical shell. The two input functions must be the value and successor
of the same weak row. A symbol cap at the full drop k-d is used for both
terms of the weak product. The joint mass and slice weak row are obtained
for exactly the same output, not separate representatives. -/
private theorem g1_mixed_shell_operator_successor (V : ConormalGenerator)
    {t B D ε : ℝ} (ht : 0 < t) (d k : ℕ)
    {Y : Set Phys} (hY : MeasurableSet Y)
    (u v : Phys × Phys → H) (T G : Phys × Phys → H →L[ℝ] H) :
    let O : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
    let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
    MemLp u 2 μ → MemLp v 2 μ →
    t ^ (-(3 : ℝ)) * (∫ z, ‖u z‖ ^ 2 ∂μ) ≤ (B * t ^ ((d : ℝ) - ε)) ^ 2 →
    t ^ (-(3 : ℝ)) * (∫ z, ‖v z‖ ^ 2 ∂μ) ≤ (B * t ^ ((d : ℝ) - ε)) ^ 2 →
    (∀ a b : H, Measurable ((O ×ˢ Y).indicator (fun z => (⟪a, T z b⟫_ℂ).re))) →
    (∀ a b : H, Measurable ((O ×ˢ Y).indicator (fun z => (⟪a, G z b⟫_ℂ).re))) →
    (∀ z ∈ O ×ˢ Y, ‖T z‖ ≤ D * t ^ ((k : ℝ) - d) ∧ ‖G z‖ ≤ D * t ^ ((k : ℝ) - d)) →
    (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => u (x, y)) (fun x => v (x, y)) ∧
      (∀ (a b : H), ContDiffOn ℝ ∞ (fun x => (⟪a, T (x, y) b⟫_ℂ).re) O) ∧
      (∀ x ∈ O, ∀ (a b : H), (⟪a, G (x, y) b⟫_ℂ).re =
        fderiv ℝ (fun q => (⟪a, T (q, y) b⟫_ℂ).re) x (V.generatorMap x))) →
    let f := fun z => T z (u z)
    let g := fun z => T z (v z) + G z (u z)
    (MemLp f 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤
      ((D * B) * t ^ ((k : ℝ) - ε)) ^ 2) ∧
    (MemLp g 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖g z‖ ^ 2 ∂μ) ≤
      ((2 * (D * B)) * t ^ ((k : ℝ) - ε)) ^ 2) ∧
    (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => f (x, y)) (fun x => g (x, y))) := by
  intro O μ hu hv huBudget hvBudget hTm hGm hcap hweak f g
  let C := D * t ^ ((k : ℝ) - d)
  let L := B * t ^ ((d : ℝ) - ε)
  let K := (D * B) * t ^ ((k : ℝ) - ε)
  have hCL : C * L = K := by
    dsimp only [C, L, K]
    rw [show D * t ^ ((k : ℝ) - d) * (B * t ^ ((d : ℝ) - ε)) =
        (D * B) * (t ^ ((k : ℝ) - d) * t ^ ((d : ℝ) - ε)) by ring, ← Real.rpow_add ht]
    rw [show ((k : ℝ) - d) + ((d : ℝ) - ε) = (k : ℝ) - ε by ring]
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hA : MeasurableSet (O ×ˢ Y) := hO.measurableSet.prod hY
  have hTu := g1_joint_asm_action hA hu.aestronglyMeasurable T hTm
  have hTv := g1_joint_asm_action hA hv.aestronglyMeasurable T hTm
  have hGu := g1_joint_asm_action hA hu.aestronglyMeasurable G hGm
  have hmass3 : 0 ≤ t ^ (-(3 : ℝ)) := Real.rpow_nonneg ht.le _
  have hCp : ∀ᵐ z ∂μ, z ∈ O ×ˢ Y := ae_restrict_mem₀ hA.nullMeasurableSet
  have hp (W : Phys × Phys → H →L[ℝ] H) (w : Phys × Phys → H)
      (hw : MemLp w 2 μ) (hwB : t ^ (-(3 : ℝ)) * (∫ z, ‖w z‖ ^ 2 ∂μ) ≤ L ^ 2)
      (hm : AEStronglyMeasurable (fun z => W z (w z)) μ)
      (hW : ∀ z ∈ O ×ˢ Y, ‖W z‖ ≤ C) :
      MemLp (fun z => W z (w z)) 2 μ ∧
      t ^ (-(3 : ℝ)) * (∫ z, ‖W z (w z)‖ ^ 2 ∂μ) ≤ K ^ 2 := by
    have hdom : ∀ᵐ z ∂μ, ‖W z (w z)‖ ≤ C * ‖w z‖ :=
      hCp.mono fun z hz => ((W z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hW z hz) (norm_nonneg _))
    have hLp := (hw.norm.const_mul C).mono' hm hdom
    have iW := (memLp_two_iff_integrable_sq_norm hm).mp hLp
    have iw := (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mp hw
    have hmW : (∫ z, ‖W z (w z)‖ ^ 2 ∂μ) ≤ C ^ 2 * ∫ z, ‖w z‖ ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_ae iW (iw.const_mul _) (hdom.mono fun z hz => ?_)
      exact (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq (mul_pow _ _ _)
    refine ⟨hLp, ?_⟩
    calc
      _ ≤ t ^ (-(3 : ℝ)) * (C^2 * ∫ z, ‖w z‖ ^ 2 ∂μ) := mul_le_mul_of_nonneg_left hmW hmass3
      _ = C^2 * (t ^ (-(3 : ℝ)) * ∫ z, ‖w z‖ ^ 2 ∂μ) := by ring
      _ ≤ C^2 * L^2 := mul_le_mul_of_nonneg_left hwB (sq_nonneg _)
      _ = K^2 := by rw [← mul_pow, hCL]
  have hf := hp T u hu huBudget hTu fun z hz => (hcap z hz).1
  have hg₁ := hp T v hv hvBudget hTv fun z hz => (hcap z hz).1
  have hg₂ := hp G u hu huBudget hGu fun z hz => (hcap z hz).2
  have hg : MemLp g 2 μ := hg₁.1.add hg₂.1
  refine ⟨hf, ⟨hg, ?_⟩, ?_⟩
  · have hmass' := g1_l2_add_mass hg₁.1 hg₂.1
    calc
      _ ≤ t ^ (-(3 : ℝ)) * _ := mul_le_mul_of_nonneg_left hmass' hmass3
      _ = 2 * ((t ^ (-(3 : ℝ)) * ∫ z, ‖T z (v z)‖^2 ∂μ) +
          (t ^ (-(3 : ℝ)) * ∫ z, ‖G z (u z)‖^2 ∂μ)) := by ring
      _ ≤ 2 * (K^2 + K^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hg₁.2 hg₂.2) (by norm_num)
      _ = _ := by
        dsimp only [K]
        ring
  · have hu' := g1_T2_slice_memLp_local O Y u hu
    have hv' := g1_T2_slice_memLp_local O Y v hv
    filter_upwards [hweak, ae_restrict_mem₀ hY.nullMeasurableSet, hu', hv']
      with y hyw hy hu' hv'
    apply g1_conormal_operator_product_holds hO hyw.1
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hu'.locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hv'.locallyIntegrable (by norm_num)))
      (fun x => T (x,y)) (fun x => G (x,y)) hyw.2.1 hyw.2.2
    intro L hL hLO
    exact ⟨C, C, fun x hx => hcap (x,y) ⟨hLO hx, hy⟩⟩

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.ColumnEngine

private theorem g1_spectator_matrix_indicator_measurable
    {X : Type*} [MeasurableSpace X] {S : Lattice} {n : ℕ} {A : Set X}
    (m : X → ColumnIndex' n → ℝ)
    (hm : Measurable (fun z : X × ColumnIndex' n => A.indicator (fun x => m x z.2) z.1))
    (hB : ∀ x ∈ A, BddSymbol (m x)) (a b : ColumnSpace' S n) :
    Measurable (A.indicator (fun x => (⟪a, spectatorMul' S n (m x) b⟫_ℂ).re)) := by
  let μ := columnMeasure' S n
  let w (p : ColumnIndex' n) := (⟪a p, b p⟫_ℂ).re
  let f (z : X × ColumnIndex' n) := A.indicator (fun x => m x z.2) z.1 * w z.2
  have hμ : StronglyMeasurable f := by
    have hW : Measurable w :=
      Complex.continuous_re.measurable.comp ((Lp.stronglyMeasurable a).measurable.inner (Lp.stronglyMeasurable b).measurable)
    exact (hm.mul (hW.comp measurable_snd)).stronglyMeasurable
  have e : A.indicator (fun x => (⟪a, spectatorMul' S n (m x) b⟫_ℂ).re) =
      fun x => ∫ p, f (x,p) ∂μ := by
    funext x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, L2.inner_def]
      change Complex.reCLM (∫ p, ⟪a p, (spectatorMul' S n (m x) b) p⟫_ℂ ∂μ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner a (spectatorMul' S n (m x) b))]
      apply integral_congr_ae
      obtain ⟨C,hC⟩ := (hB x hx).bdd
      filter_upwards [spectatorMul'_coe (hB x hx).meas hC b] with p hp
      rw [hp]
      change (⟪a p, (m x p : ℂ) • b p⟫_ℂ).re = A.indicator (fun x => m x p) x * w p
      rw [indicator_of_mem hx, inner_smul_right, Complex.mul_re]
      simp [w]
    · simp [f, indicator_of_notMem hx]
  rw [e]
  exact hμ.integral_prod_right'.measurable

end ThermalCrystals.Ground.ColumnEngine

namespace ThermalCrystals.Ground.ColumnEngine

/-- A single physical source successor on a T2 shell. The two symbols are
the normalized multiplier and its conormal successor. The scalar
pointwise bound on each pays for its action on the padded 2B (`twoHole_conormal_tail_2B_statement`) column.
Measurability is required only of the scalar symbols, and the joint jet
probing uses no operator-norm smoothness. -/
private theorem g1_mixed_shell_spectator_successor {S : Lattice} {n : ℕ}
    [TopologicalSpace.SeparableSpace (ColumnSpace' S n)]
    (V : ConormalGenerator) {t B D ε : ℝ} (ht : 0 < t) (hD : 0 ≤ D) (d k : ℕ)
    {Y : Set Phys} (hY : MeasurableSet Y)
    (u v : Phys × Phys → ColumnSpace' S n)
    (m q : Phys × Phys → ColumnIndex' n → ℝ) :
    let O : Set Phys := {x | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t}
    let A := O ×ˢ Y
    let μ := (volume : Measure (Phys × Phys)).restrict A
    MemLp u 2 μ → MemLp v 2 μ →
    t ^ (-(3 : ℝ)) * (∫ z, ‖u z‖ ^ 2 ∂μ) ≤ (B * t ^ ((d : ℝ) - ε)) ^ 2 →
    t ^ (-(3 : ℝ)) * (∫ z, ‖v z‖ ^ 2 ∂μ) ≤ (B * t ^ ((d : ℝ) - ε)) ^ 2 →
    Measurable (fun z : (Phys × Phys) × ColumnIndex' n => A.indicator (fun x => m x z.2) z.1) →
    Measurable (fun z : (Phys × Phys) × ColumnIndex' n => A.indicator (fun x => q x z.2) z.1) →
    (∀ z ∈ A, BddSymbol (m z) ∧ BddSymbol (q z)) →
    (∀ z ∈ A, ∀ p, |m z p| ≤ D * t ^ ((k : ℝ) - d) ∧ |q z p| ≤ D * t ^ ((k : ℝ) - d)) →
    (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => u (x,y)) (fun x => v (x,y)) ∧
      (∀ (a b : ColumnSpace' S n),
        ContDiffOn ℝ ∞ (fun x => (⟪a, spectatorMul' S n (m (x,y)) b⟫_ℂ).re) O) ∧
      (∀ x ∈ O, ∀ (a b : ColumnSpace' S n), (⟪a, spectatorMul' S n (q (x,y)) b⟫_ℂ).re =
        fderiv ℝ (fun z => (⟪a, spectatorMul' S n (m (z,y)) b⟫_ℂ).re) x (V.generatorMap x))) →
    let f := fun z => spectatorMul' S n (m z) (u z)
    let g := fun z => spectatorMul' S n (m z) (v z) + spectatorMul' S n (q z) (u z)
    (MemLp f 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖f z‖ ^ 2 ∂μ) ≤ ((D * B) * t ^ ((k : ℝ) - ε)) ^ 2) ∧
    (MemLp g 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖g z‖ ^ 2 ∂μ) ≤
      ((2 * (D * B)) * t ^ ((k : ℝ) - ε)) ^ 2) ∧
    (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
      V.WeakDerivativeOn O (fun x => f (x,y)) (fun x => g (x,y))) := by
  intro O A μ hu hv huB hvB hm hq hbdd hcap hweak f g
  let M₀ (z : Phys × Phys) := spectatorMul' S n (m z)
  let Q₀ (z : Phys × Phys) := spectatorMul' S n (q z)
  have hC : 0 ≤ D * t ^ ((k : ℝ) - d) := mul_nonneg hD (Real.rpow_nonneg ht.le _)
  have hOp (z : Phys × Phys) (hz : z ∈ A) :
      ‖(M₀ z).restrictScalars ℝ‖ ≤ D * t ^ ((k : ℝ) - d) ∧
        ‖(Q₀ z).restrictScalars ℝ‖ ≤ D * t ^ ((k : ℝ) - d) := by
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_restrictScalars]
    exact ⟨norm_spectatorMul'_le (hbdd z hz).1.meas hC (fun p => (hcap z hz p).1),
      norm_spectatorMul'_le (hbdd z hz).2.meas hC (fun p => (hcap z hz p).2)⟩
  exact g1_mixed_shell_operator_successor V ht d k hY u v
    (fun z => (M₀ z).restrictScalars ℝ) (fun z => (Q₀ z).restrictScalars ℝ)
    hu hv huB hvB (g1_spectator_matrix_indicator_measurable m hm fun z hz => (hbdd z hz).1)
    (g1_spectator_matrix_indicator_measurable q hq fun z hz => (hbdd z hz).2) hOp hweak

/-- Read the source and its weak successor on the same physical shell. -/
theorem g1_mixed_shell_spectator_successor_holds : g1_mixed_shell_spectator_successor_statement :=
  g1_mixed_shell_spectator_successor

end ThermalCrystals.Ground.ColumnEngine
