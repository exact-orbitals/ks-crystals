import ThermalCrystals.Ground.GenericProductChartCoreSmooth
import ThermalCrystals.Ground.GenericProductChartCoreMollifier
import Mathlib.Topology.MetricSpace.Thickening

/-! # Density of compact product tests in the physical chart energy graph -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Convolution Pointwise Topology ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine

variable {n : ℕ} {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem chartBumps (δ : ℝ) (hδ : 0 < δ) :
    ∃ b : ℕ → ContDiffBump (0 : ProductChartSpace n), (∀ m, (b m).rOut ≤ 1) ∧
      (∀ m, (b m).rOut ≤ δ) ∧ Tendsto (fun m => (b m).rOut) atTop (𝓝 0) := by
  let c := min δ 1
  have hp : 0 < c := lt_min hδ zero_lt_one
  let r := fun m : ℕ => c * (1 / ((m:ℝ)+1))
  have hr (m : ℕ) : 0 < r m := mul_pos hp (by positivity)
  let b := fun m : ℕ => (⟨r m/2,r m,by positivity,by linarith [hr m]⟩ : ContDiffBump (0 : ProductChartSpace n))
  have hb (m : ℕ) : (b m).rOut ≤ c := mul_le_of_le_one_right hp.le
    ((div_le_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m]))
  refine ⟨b,fun m => (hb m).trans (min_le_right _ _),fun m => (hb m).trans (min_le_left _ _),?_⟩
  simpa [b,r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c

private theorem chart_mollifier_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : ContDiffBump (0 : ProductChartSpace n)) {δ : ℝ} (hr : b.rOut ≤ δ)
    {S : Set (ProductChartSpace n)} (hc : IsCompact S) {w : ProductChartSpace n → F}
    (hw : ∀ᵐ x ∂volume, x ∉ S → w x = 0) :
    tsupport (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] w) ⊆ closedBall 0 δ + S := by
  have eq : S.indicator w =ᵐ[volume] w := by
    filter_upwards [hw] with x hx
    by_cases h : x ∈ S <;> simp [h,hx]
  rw [←convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) (EventuallyEq.rfl) eq]
  apply closure_minimal _ ((isCompact_closedBall (0 : ProductChartSpace n) δ).add hc).isClosed
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
  rw [b.support_normed_eq] at hy
  exact ⟨y,(mem_ball.mp hy).le.trans hr,z,support_indicator_subset hz,rfl⟩

private theorem chart_mollifier_tendsto {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (b : ℕ → ContDiffBump (0 : ProductChartSpace n)) (h1 : ∀ m, (b m).rOut ≤ 1)
    (h0 : Tendsto (fun m => (b m).rOut) atTop (𝓝 0)) (f : Lp F 2 (volume : Measure (ProductChartSpace n)))
    (a : ℕ → Lp F 2 (volume : Measure (ProductChartSpace n)))
    (appl : ∀ m, ⇑(a m) =ᵐ[volume] (b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (⇑f)) :
    Tendsto a atTop (𝓝 f) := by
  have ht := productChart_mollify_L2_tendsto b h1 h0 (Lp.memLp f)
  have eq (m : ℕ) : eLpNorm (⇑(a m) - ⇑f) 2 volume =
      eLpNorm ((b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (⇑f) - ⇑f) 2 volume :=
    eLpNorm_congr_ae ((appl m).sub EventuallyEq.rfl)
  have h := Lp.tendsto_Lp_of_tendsto_eLpNorm (f := a) (⇑f) (Lp.memLp f) (by simpa only [eq] using ht)
  simpa only [Lp.toLp_coeFn] using h

/-- A physical first-derivative graph supported almost everywhere in a compact subset
of an open chart is in the energy closure of finite sums of smooth compact scalar tests
times admissible spectator vectors. Only the embedded function has weak derivatives. -/
theorem productChartCore_of_weakGradient (E : Q →L[ℂ] K) {U : Set (ProductChartSpace n)}
    (openU : IsOpen U) {D : Q → Prop} (dense : Dense {v | D v}) (p : ProductChartGraph n Q K)
    (weak : HasHilbertWeakGradientN (fun x => E (p.1 x)) (fun j => p.2 j))
    {S : Set (ProductChartSpace n)} (compact : IsCompact S) (inside : S ⊆ U)
    (support : ∀ᵐ x ∂volume, x ∉ S → p.1 x = 0) :
    p ∈ closure (Submodule.span ℂ (productChartJetAtoms E U D) : Set (ProductChartGraph n Q K)) := by
  let _ : InnerProductSpace ℝ Q := InnerProductSpace.complexToReal
  let _ : InnerProductSpace ℝ K := InnerProductSpace.complexToReal
  obtain ⟨δ,hδ,enlarge⟩ := compact.exists_cthickening_subset_open openU inside
  obtain ⟨b,h1,hr,h0⟩ := chartBumps (n := n) δ hδ
  let W := fun m => (b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (⇑p.1)
  let G := fun m (j : Fin n) => (b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (⇑(p.2 j))
  have wmem (m) : MemLp (W m) 2 volume := (productChart_mollify_memLp_and_energy (b m) (Lp.memLp p.1)).1
  have gmem (m j) : MemLp (G m j) 2 volume := (productChart_mollify_memLp_and_energy (b m) (Lp.memLp (p.2 j))).1
  let a : ℕ → ProductChartGraph n Q K := fun m => ⟨(wmem m).toLp _,fun j => (gmem m j).toLp _⟩
  have sm (m) : ContDiff ℝ ∞ (W m) := (b m).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (b m).contDiff_normed ((Lp.memLp p.1).locallyIntegrable (by norm_num))
  have EW (m) : (fun x => E (W m x)) =
      (b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun x => E (p.1 x)) := by
    funext x
    let L := E.restrictScalars ℝ
    have hi : Integrable (fun y => (b m).normed volume y • p.1 (x-y)) volume :=
      ((b m).hasCompactSupport_normed (μ := volume)).convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (b m).continuous_normed ((Lp.memLp p.1).locallyIntegrable (by norm_num)) x
    change L (∫ y, (b m).normed volume y • p.1 (x-y)) = ∫ y, (b m).normed volume y • L (p.1 (x-y))
    rw [←L.integral_comp_comm hi]
    exact integral_congr_ae (.of_forall fun y => L.map_smul ..)
  have gradient (m j x) : E (fderiv ℝ (W m) x (EuclideanSpace.single j 1)) = G m j x := by
    let L := E.restrictScalars ℝ
    have chain := (L.hasFDerivAt.comp x (((sm m).differentiable (by simp)) x).hasFDerivAt).fderiv
    have eq : (L ∘ W m) = _ := EW m
    rw [eq] at chain
    have native := weak.partial_convolution ((E.comp_memLp p.1).locallyIntegrable (by norm_num))
      ((b m).contDiff_normed (μ := volume)) ((b m).hasCompactSupport_normed (μ := volume)) x j
    rw [chain] at native
    exact native
  have mem (m) : a m ∈ productChartCore E U D := by
    have incl := chart_mollifier_support (b m) (hr m) compact support
    have comp : IsCompact (closedBall (0:ProductChartSpace n) δ + S) := (isCompact_closedBall _ _).add compact
    have inU : closedBall (0:ProductChartSpace n) δ + S ⊆ U := by
      rintro _ ⟨y,hy,z,hz,rfl⟩
      apply enlarge
      apply mem_cthickening_of_dist_le _ z _ _ hz
      simpa using hy
    exact productChartCore_smooth E dense (sm m) (comp.of_isClosed_subset (isClosed_tsupport _) incl)
      (incl.trans inU) (a m) (wmem m).coeFn_toLp
      (fun j => (gmem m j).coeFn_toLp.trans (.of_forall fun x => (gradient m j x).symm))
  have conv : Tendsto a atTop (𝓝 p) := by
    rw [nhds_prod_eq]
    exact tendsto_prod_iff'.mpr ⟨chart_mollifier_tendsto b h1 h0 p.1 _ (fun m => (wmem m).coeFn_toLp),
      tendsto_pi_nhds.mpr fun j => chart_mollifier_tendsto b h1 h0 (p.2 j) _ (fun m => (gmem m j).coeFn_toLp)⟩
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto conv (.of_forall mem)

end ThermalCrystals.Ground.ColumnEngine
