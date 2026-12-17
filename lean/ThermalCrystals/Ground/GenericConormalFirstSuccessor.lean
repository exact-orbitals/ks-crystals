import ThermalCrystals.Ground.GenericConormalMaskedLimit

/-! # The actual once differentiated conormal column in the fixed-volume form graph -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private flow_norm from ThermalCrystals.Ground.GenericConormalQuotientBudget
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

/-- A fixed strictly smaller chart remains inside the padded chart along a sequence
of nonzero unit flow steps tending to zero, for dilations and rotations alike. -/
private theorem overlap_steps (V : ConormalGenerator) {U O : Set Phys} {r R : ℝ} (gap : r<R)
    (inner : O⊆closedBall (0:Phys) r) (outer : closedBall (0:Phys) R⊆U) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝[≠] 0) ∧ ∀ n, |t n|≤1 ∧ O⊆(U∩V.flow (t n) ⁻¹' U)∩closedBall (0:Phys) R := by
  let s := fun n : ℕ => (1:ℝ)/(n+1)
  have lim : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos (n : ℕ) : 0<s n := by dsimp [s]; positivity
  have slopes : Tendsto s atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨lim,.of_forall fun n => (pos n).ne'⟩
  have hs : Tendsto (fun n => V.scale (s n)) atTop (𝓝 1) := by
    cases V with
    | rotation j => exact tendsto_const_nhds
    | dilation => simpa only [scale,Real.exp_zero,Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp lim
  have lt : ∀ᶠ n in atTop, V.scale (s n)*r<R := (show Tendsto (fun n => V.scale (s n)*r) atTop (𝓝 r) by simpa only [one_mul] using hs.mul_const r).eventually_lt_const gap
  obtain ⟨N,hN⟩ := eventually_atTop.mp lt
  refine ⟨fun n => s (n+N),slopes.comp (tendsto_add_atTop_nat N),fun n => ⟨?_,?_⟩⟩
  · rw [abs_of_pos (pos _)]
    dsimp [s]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · intro x hx
    have small := mem_closedBall_zero_iff.mp (inner hx)
    have big := mem_closedBall_zero_iff.mpr (small.trans gap.le)
    refine ⟨⟨outer big,outer (mem_closedBall_zero_iff.mpr ?_)⟩,big⟩
    rw [flow_norm]
    exact (mul_le_mul_of_nonneg_left small (V.scale_pos _).le).trans (hN _ (Nat.le_add_left _ _)).le

/-- Local graph gain when the compact support can extend beyond the chart of the
equation. Only the smaller chart and its flow images must stay inside that equation. -/
theorem conormal_in_graph_of_source_with_support (V : ConormalGenerator) {n m : ℕ} (G : AngularChartDomain F Q H n)
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2) (J : G.Mask) (vel : J.Velocity)
    {U O : Set Phys} (openU : IsOpen U) (convex : Convex ℝ U) (openO : IsOpen O)
    {R r : ℝ} (hR : 0≤R) {b : ℝ} (gap : b<R) (padded : O⊆closedBall (0:Phys) b) (outer : closedBall (0:Phys) R⊆U) (hr : 0≤r) (inner : closedBall (0:Phys) r⊆O)
    {Z ζ κ σ C₁ C₂ : ℝ} (hZ : 0≤Z) (hζ : 0≤ζ) (hκ : 0≤κ) (hσ : 0≤σ) (h₁ : 0≤C₁) (h₂ : 0≤C₂)
    (A : J.ChartForm O 0 m σ C₁ C₂) (F₀ : ConormalChartForm F U) (same : ∀ x∈O, F₀.val x=A.full x)
    (cost : ∀ i, ∃ c : ℝ, 0≤c ∧ ∀ f, ‖A.derivative i f‖≤c*‖G.embed f‖)
    (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (outside : ∀ s>r, χ s=0) (diff : ∀ s>0, DifferentiableAt ℝ χ s)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j))
    (R₀ : ℝ) (support : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R₀ → G.kinetic.compLp u x=0)
    (S : (Phys → ℝ) → F → ℂ) (transport : V.SourceTransportBound G.kinetic U O R (fun f => f∈Set.range (J.full.comp J.full)) S)
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f,
      tagFormRow G.kinetic Z (F₀.addConstant openU (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val u φ (J.full (J.full f))=S φ (J.full (J.full f))) :
    ∃ z : TransverseDomain.graph (G.kinetic.compLpL 2 μ),
      ⇑(G.kinetic.compLp z.val.fst) =ᵐ[μ] fun x => χ ‖x‖ • J.value (V.ofGradient (fun i => du i) x) := by
  obtain ⟨t,lim,steps⟩ := overlap_steps V gap padded outer
  let R' := max R R₀
  have hR' : 0≤R' := hR.trans (le_max_left ..)
  have outerSupport : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R' → G.kinetic.compLp u x=0 :=
    support.mono fun x hx out => hx (fun mem => out (closedBall_subset_closedBall (le_max_right R R₀) mem))
  have moved : V.SourceTransportBound G.kinetic U O R' (fun f => f∈Set.range (J.full.comp J.full)) S := by
    obtain ⟨M,hM,ready⟩ := transport
    refine ⟨M,hM,fun ht sub => ready ht (fun x hx => ⟨(sub hx).1,closedBall_subset_closedBall gap.le (padded hx)⟩)⟩
  obtain ⟨M,_,quot⟩ := V.localized_quotient_energy_of_source G norming J vel openU convex openO hR' hr inner hZ hζ hκ hσ h₁ h₂
    A F₀ same cost χ smooth compact outside diff u du weak outerSupport S moved law
  choose z bound val using fun i => quot (steps i).1 (fun x hx => ⟨((steps i).2 hx).1,closedBall_subset_closedBall (le_max_left R R₀) (((steps i).2 hx).2)⟩)
  let B := G.kinetic.compLpL 2 μ
  let sp := G.embed_inj.comp G.spec_inj
  have inj : Function.Injective B := by
    intro f h eq
    apply Lp.ext
    filter_upwards [G.kinetic.coeFn_compLp f,G.kinetic.coeFn_compLp h,Lp.ext_iff.mp eq] with x hf hh he
    exact sp (hf.symm.trans (he.trans hh))
  let X := TransverseDomain.graph B
  let jet := (TransverseDomain.chart B inj).spectator
  let e : X →L[ℂ] Lp H 2 μ := B.comp jet
  have : Fact ((2 : ℝ≥0∞)≠⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : TopologicalSpace.SeparableSpace X := TransverseDomain.separable_of_embedding e (inj.comp (TransverseDomain.chart B inj).spec_inj)
  have mχ := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  let obs := TransverseDomain.observe J.value (fun x : Phys => χ ‖x‖) mχ
  have rep (i : ℕ) : e (z i)=obs (((t i:ℂ)⁻¹) • (V.pullColumn (t i) (G.kinetic.compLp u)-G.kinetic.compLp u)) := by
    let q := ((t i:ℂ)⁻¹) • (V.pullColumn (t i) u-u)
    have link : B q=((t i:ℂ)⁻¹) • (V.pullColumn (t i) (G.kinetic.compLp u)-G.kinetic.compLp u) := by
      rw [show B q=((t i:ℂ)⁻¹) • (G.kinetic.compLp (V.pullColumn (t i) u)-G.kinetic.compLp u) from
        (B.map_smul _ _).trans (congrArg (((t i:ℂ)⁻¹) • ·) (B.map_sub _ _)),V.pullColumn_comp]
    rw [←link]
    apply Lp.ext
    filter_upwards [G.kinetic.coeFn_compLp (z i).val.fst,val i,G.kinetic.coeFn_compLp q,
      TransverseDomain.observe_ae J.value _ mχ (B q)] with x h₁ h₂ h₃ h₄
    change G.kinetic.compLp (z i).val.fst x=_
    rw [h₁,h₂,G.kinetic.map_smul_of_tower,J.kinetic,h₄,show B q x=G.kinetic (q x) from h₃]
  obtain ⟨w,_,out⟩ := V.masked_energy_domain e J.value smooth mχ (G.kinetic.compLp u) du weak hR' outerSupport t lim z bound rep
  exact ⟨w,out⟩

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
