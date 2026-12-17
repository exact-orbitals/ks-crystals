import ThermalCrystals.Ground.GenericProductChartCoreAtoms
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Compact smooth chart jets are limits of finite sums of product jets -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine

variable {n : ℕ} {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

omit [CompleteSpace Q] in
private theorem compact_project {S : Set Q} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Submodule ℂ Q, ∃ _ : FiniteDimensional ℂ V, ∀ z ∈ S, ‖V.starProjection z-z‖ ≤ δ := by
  obtain ⟨T,_,fin,cover⟩ := finite_cover_balls_of_compact hS hδ
  let V := Submodule.span ℂ T
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ fin
  refine ⟨V,inferInstance,?_⟩
  intro z hz
  obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp (cover hz)
  rw [←dist_eq_norm,dist_comm,V.dist_starProjection_eq_infDist]
  exact (infDist_le_dist_of_mem (show v ∈ V from Submodule.subset_span hv)).trans h.le

omit [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedSpace ℂ K] in
private theorem coeFn_graph_sum {ι : Type*} [Fintype ι] (T : ι → ProductChartGraph n Q K)
    (f : ι → ProductChartSpace n → Q) (g : ι → Fin n → ProductChartSpace n → K)
    (spec : ∀ i, ⇑(T i).1 =ᵐ[volume] f i ∧ ∀ j, ⇑((T i).2 j) =ᵐ[volume] g i j) :
    (⇑(∑ i, T i).1 =ᵐ[volume] fun x => ∑ i, f i x) ∧
      ∀ j, ⇑((∑ i, T i).2 j) =ᵐ[volume] fun x => ∑ i, g i j x := by
  constructor
  · rw [Prod.fst_sum]
    exact (Lp.coeFn_fun_finsetSum ..).trans ((ae_all_iff.mpr (fun i => (spec i).1)).mono
      fun x h => Finset.sum_congr rfl (fun i _ => h i))
  · intro j
    rw [Prod.snd_sum,Finset.sum_apply]
    exact (Lp.coeFn_fun_finsetSum ..).trans ((ae_all_iff.mpr (fun i => (spec i).2 j)).mono
      fun x h => Finset.sum_congr rfl (fun i _ => h i))

omit [CompleteSpace Q] in
/-- Orthogonal projection of the finite-dimensional part of a smooth Q-valued
first jet is a finite sum of genuine admissible product atoms in the closed core. -/
private theorem projected_jet_in_core (E : Q →L[ℂ] K) {U : Set (ProductChartSpace n)} {D : Q → Prop}
    (dense : Dense {z | D z}) {w : ProductChartSpace n → Q} (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (inc : tsupport w ⊆ U) (V : Submodule ℂ Q) [FiniteDimensional ℂ V] :
    ∃ p ∈ productChartCore E U D, (⇑p.1 =ᵐ[volume] fun x => V.starProjection (w x)) ∧
      ∀ j, ⇑(p.2 j) =ᵐ[volume] fun x => E (V.starProjection (fderiv ℝ w x (EuclideanSpace.single j 1))) := by
  classical
  let b := stdOrthonormalBasis ℂ V
  let a := fun i => (b i : Q)
  let C := fun i => (innerSL ℂ (a i)).restrictScalars ℝ
  let φ := fun i => C i ∘ w
  have hs (i) : ContDiff ℝ ∞ (φ i) := (C i).contDiff.comp hw
  have hcc (i) : HasCompactSupport (φ i) := hc.comp_left (C i).map_zero
  have hU (i) : tsupport (φ i) ⊆ U := by
    apply Subset.trans _ inc
    apply closure_mono
    intro x hx hzero
    exact hx (by change C i (w x) = 0; rw [hzero,map_zero])
  let T := fun i => productChartTensor E (hs i) (hcc i) (a i)
  have hm (i) : T i ∈ productChartCore E U D := productChartTensor_mem_core E dense (hs i) (hcc i) (hU i) _
  have sum (z : Q) : (∑ i, C i z • a i) = V.starProjection z := by
    have eq := congrArg ((↑) : V → Q) (b.orthogonalProjectionOnto_apply_eq_sum z)
    simpa [C,a,Submodule.coe_sum,Submodule.coe_smul_of_tower] using eq.symm
  obtain ⟨hv,hg⟩ := coeFn_graph_sum T _ _ (fun i => productChartTensor_spec E (hs i) (hcc i) (a i))
  refine ⟨∑ i, T i,(productChartCore E U D).sum_mem (fun i _ => hm i),?_,?_⟩
  · exact hv.trans (ae_of_all _ fun x => sum (w x))
  · intro j
    apply (hg j).trans (ae_of_all _ _)
    intro x
    rw [←sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    have der := ((C i).hasFDerivAt.comp x ((hw.differentiable (by simp)) x).hasFDerivAt).fderiv
    rw [show fderiv ℝ (φ i) x = (C i).comp (fderiv ℝ w x) from der]
    rfl

private theorem component_limit {B : Type*} [NormedAddCommGroup B]
    {p : ℕ → Lp B 2 (volume : Measure (ProductChartSpace n))} {q : Lp B 2 volume}
    {T : Set (ProductChartSpace n)} (hT : IsCompact T) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (bound : ∀ m, ∀ᵐ x ∂(volume : Measure (ProductChartSpace n)),
      ‖p m x-q x‖ ≤ c m*T.indicator (fun _ => (1:ℝ)) x) : Tendsto p atTop (𝓝 q) := by
  let χ : Lp ℝ 2 (volume : Measure (ProductChartSpace n)) :=
    indicatorConstLp 2 hT.measurableSet hT.measure_lt_top.ne 1
  have hχ : ⇑χ =ᵐ[volume] T.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun m => norm_nonneg _)
  · intro m
    apply Lp.norm_le_mul_norm_of_ae_le_mul (c := c m) (g := χ)
    filter_upwards [bound m,Lp.coeFn_sub (p m) q,hχ] with x hx h1 h2
    rw [h1,h2,Pi.sub_apply,Real.norm_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)]
    exact hx
  · simpa using hc.mul_const ‖χ‖

omit [CompleteSpace Q] in
/-- A compact smooth form-valued chart function and all its embedded first derivatives
belong to the energy closure of the common scalar-test, spectator-vector products. -/
theorem productChartCore_smooth (E : Q →L[ℂ] K) {U : Set (ProductChartSpace n)} {D : Q → Prop}
    (dense : Dense {z | D z}) {w : ProductChartSpace n → Q} (hw : ContDiff ℝ ∞ w)
    (compact : HasCompactSupport w) (inc : tsupport w ⊆ U) (p : ProductChartGraph n Q K)
    (val : ⇑p.1 =ᵐ[volume] w)
    (grad : ∀ j, ⇑(p.2 j) =ᵐ[volume] fun x => E (fderiv ℝ w x (EuclideanSpace.single j 1))) :
    p ∈ productChartCore E U D := by
  classical
  let d := fun (j : Fin n) x => fderiv ℝ w x (EuclideanSpace.single j 1)
  let S := range w ∪ ⋃ j, range (d j)
  have hs : IsCompact S := (compact.isCompact_range hw.continuous).union (isCompact_iUnion fun j =>
    (compact.fderiv_apply ℝ _).isCompact_range ((hw.continuous_fderiv (by simp)).clm_apply continuous_const))
  let δ := fun m : ℕ => 1/((m:ℝ)+1)
  have hz : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have aprox (m : ℕ) : ∃ a ∈ productChartCore E U D,
      (∀ᵐ x ∂volume, ‖a.1 x-p.1 x‖ ≤ δ m*(tsupport w).indicator (fun _ => (1:ℝ)) x) ∧
      ∀ j, ∀ᵐ x ∂volume, ‖a.2 j x-p.2 j x‖ ≤ (‖E‖*δ m)*(tsupport w).indicator (fun _ => (1:ℝ)) x := by
    obtain ⟨V,hfin,hV⟩ := compact_project hs (show 0 < δ m by dsimp [δ]; positivity)
    obtain ⟨a,ha,av,ag⟩ := projected_jet_in_core E dense hw compact inc V
    refine ⟨a,ha,?_,?_⟩
    · filter_upwards [av,val] with x hx hy
      rw [hx,hy]
      by_cases h : x ∈ tsupport w
      · simpa [indicator_of_mem h] using hV (w x) (Or.inl (mem_range_self _))
      · simp [indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h]
    · intro j
      filter_upwards [ag j,grad j] with x hx hy
      rw [hx,hy,←map_sub]
      change ‖E (V.starProjection (d j x)-d j x)‖ ≤ _
      by_cases h : x ∈ tsupport w
      · rw [indicator_of_mem h,mul_one]
        exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (hV _ (Or.inr (mem_iUnion.mpr ⟨j,mem_range_self x⟩))) (norm_nonneg _))
      · have z : d j x = 0 := image_eq_zero_of_notMem_tsupport
          (fun hx => h (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) hx))
        simp [indicator_of_notMem h,z]
  choose a ha value derivative using aprox
  have H : Tendsto a atTop (𝓝 p) := by
    rw [nhds_prod_eq]
    exact tendsto_prod_iff'.mpr ⟨component_limit compact hz value,
      tendsto_pi_nhds.mpr fun j => component_limit compact (by simpa using hz.const_mul ‖E‖) (fun m => derivative m j)⟩
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto H (.of_forall ha)

end ThermalCrystals.Ground.ColumnEngine
