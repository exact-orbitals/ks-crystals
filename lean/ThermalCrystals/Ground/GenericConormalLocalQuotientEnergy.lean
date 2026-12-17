import ThermalCrystals.Ground.GenericConormalSquaredJet

/-! # Fixed-volume energy bound for the first true conormal quotient -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private tail_zero from ThermalCrystals.Ground.GenericConormalUnweightedCosts
local notation "μ" => (volume : Measure Phys)
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

private theorem absorb {x a b : ℝ} (hb : 0≤b) (h : x^2≤a*x+b) : x≤Real.sqrt (a^2+2*b) := by
  have b₀ : 0≤a^2+2*b := by positivity
  nlinarith only [h,sq_nonneg (x-a),Real.sq_sqrt b₀,Real.sqrt_nonneg (a^2+2*b)]

/-- Boundedness of the transported original forcing on a common inner chart.
The norm is the usual product of the L² form value and all three kinetic gradients. -/
def SourceTransportBound (V : ConormalGenerator) (E : F →L[ℂ] H) (U O : Set Phys) (R : ℝ)
    (D : F → Prop) (S : (Phys → ℝ) → F → ℂ) : Prop :=
  ∃ T₀ : ℝ, 0≤T₀ ∧ ∀ {t : ℝ}, |t|≤1 → O⊆(U∩V.flow t ⁻¹' U)∩closedBall (0:Phys) R →
    ∃ T : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ w∈productChartCore E O D, (∀ᵐ x ∂μ, x∉O → w.1 x=0) → ‖T w‖≤T₀*‖w‖) ∧
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆O → ∀ f, D f →
        T (realChartTensor E hs hc f)=t⁻¹ • ((V.scale t)⁻¹ • S (φ ∘ V.flow (-t)) f-S φ f)

omit [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem SourceTransportBound.zero (V : ConormalGenerator) (E : F →L[ℂ] H) (U O : Set Phys) (R : ℝ) (D : F → Prop) :
    V.SourceTransportBound E U O R D (fun _ _ => 0) := by
  refine ⟨0,le_rfl,?_⟩
  intro t ht sub
  exact ⟨0,fun _ _ _ => by simp,fun _ _ _ _ _ _ => by simp⟩

set_option maxHeartbeats 1200000 in
/-- The true masked quotient family is bounded in the full fixed-volume weak
x/form/y Hilbert graph. Its equation input is the original inhomogeneous
product law on the inner twice-masked vectors. The outer state need only have
its ordinary x-gradient, and the step may have either sign. -/
theorem localized_quotient_energy_of_source (V : ConormalGenerator) {n m : ℕ} (G : AngularChartDomain F Q H n)
    (norming : ∀ f, ‖f‖^2=‖G.spectator f‖^2+∑ i, ‖G.dy i f‖^2) (J : G.Mask) (vel : J.Velocity)
    {U O : Set Phys} (openU : IsOpen U) (convex : Convex ℝ U) (openO : IsOpen O)
    {R r : ℝ} (hR : 0≤R) (hr : 0≤r) (inner : closedBall (0:Phys) r⊆O)
    {Z ζ κ σ C₁ C₂ : ℝ} (hZ : 0≤Z) (hζ : 0≤ζ) (hκ : 0≤κ) (hσ : 0≤σ) (h₁ : 0≤C₁) (h₂ : 0≤C₂)
    (A : J.ChartForm O 0 m σ C₁ C₂) (F₀ : ConormalChartForm F U) (same : ∀ x∈O, F₀.val x=A.full x)
    (cost : ∀ i, ∃ c : ℝ, 0≤c ∧ ∀ f, ‖A.derivative i f‖≤c*‖G.embed f‖)
    (χ : ℝ → ℝ) (smooth : ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖)) (compact : HasCompactSupport (fun x : Phys => χ ‖x‖))
    (outside : ∀ s>r, χ s=0) (diff : ∀ s>0, DifferentiableAt ℝ χ s)
    (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ) (weak : HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j))
    (support : ∀ᵐ x ∂μ, x∉closedBall (0:Phys) R → G.kinetic.compLp u x=0)
    (S : (Phys → ℝ) → F → ℂ) (transported : V.SourceTransportBound G.kinetic U O R (fun f => f∈Set.range (J.full.comp J.full)) S)
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ f,
      tagFormRow G.kinetic Z (F₀.addConstant openU (angularTransverseForm G.kinetic G.dy vel.derivative ζ κ)).val u φ (J.full (J.full f))=S φ (J.full (J.full f))) :
    ∃ M : ℝ, 0≤M ∧ ∀ {t : ℝ}, |t|≤1 → O⊆(U∩V.flow t ⁻¹' U)∩closedBall (0:Phys) R →
      let q := ((t:ℂ)⁻¹) • (V.pullColumn t u-u)
      ∃ z : TransverseDomain.graph (G.kinetic.compLpL 2 μ), ‖z‖≤M ∧
        ⇑z.val.fst =ᵐ[μ] fun x => χ ‖x‖ • J.full (q x) := by
  let D := fun f => f∈Set.range (J.full.comp J.full)
  obtain ⟨C,hC,quot⟩ := V.quotient_graph_equation openU convex G.kinetic F₀ G.dy vel.derivative Z ζ κ R hR u du weak support D
    S (fun φ hs hc hu _ ⟨v,e⟩ => e ▸ law φ hs hc hu v)
  obtain ⟨ρ,K,hρ,_,hK,go⟩ := angular_energy_of_masked_equation (a:=0) (ε:=0) (Zmax:=Z) (ζmax:=ζ)
    (κmax:=κ) (σmax:=σ) (C₁:=C₁) (C₂:=C₂) 0 (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl) hZ hζ hκ hσ h₁ h₂
  obtain ⟨B,P,hB,hP,cap,cut⟩ := fixed_unweighted_costs G J A χ smooth compact cost
  obtain ⟨T₀,hT₀,src⟩ := transported
  obtain ⟨B₁,hB₁,ret⟩ := masked_graph_retest G.kinetic J.full J.value J.kinetic smooth compact
  let mass := Real.sqrt ((Real.exp 1)^3)*R*(∑ j, ‖V.coeff j‖*‖du j‖)
  let X := K*(T₀*B₁+C*(B*‖J.full‖))
  let Y := K*(P*mass^2)
  refine ⟨Real.sqrt (X^2+2*Y),Real.sqrt_nonneg _,?_⟩
  intro t ht Oin q
  obtain ⟨dq,L,wq,hq,lc,row⟩ := quot ht openO Oin
  obtain ⟨T,tn,act⟩ := src ht Oin
  let rhs : ProductChartGraph 3 F H →L⋆[ℂ] ℂ := T+L.comp (ContinuousLinearMap.fst ℂ _ _)
  have rhsOn (w : ProductChartGraph 3 F H) (mem : w∈productChartCore G.kinetic O D) (off : ∀ᵐ x ∂μ, x∉O → w.1 x=0) :
      angularPhysicalAction A.full G.kinetic G.dy vel.derivative q dq Z ζ κ w=rhs w := by
    change angularPhysicalAction A.full G.kinetic G.dy vel.derivative q dq Z ζ κ w=T w+L w.1
    have agree : (∫ x : Phys, A.full x (w.1 x) (q x))=(∫ x : Phys, F₀.val x (w.1 x) (q x)) := by
      apply integral_congr_ae
      filter_upwards [off] with x out
      by_cases yes : x∈O
      · rw [same x yes]
      · simp [out yes]
    have matchAction : angularPhysicalAction A.full G.kinetic G.dy vel.derivative q dq Z ζ κ w=
        angularPhysicalAction F₀.val G.kinetic G.dy vel.derivative q dq Z ζ κ w := by
      simp only [angularPhysicalAction,agree]
    apply matchAction.trans
    exact row T act w mem off
  have atom (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ⊆O) (f : F) :
      let w := productChartTensor G.kinetic hs hc (J.full (J.full f))
      angularPhysicalAction A.full G.kinetic G.dy vel.derivative q dq Z ζ κ w=rhs w := by
    let w := productChartTensor G.kinetic hs hc (J.full (J.full f))
    have val := productChartTensor_spec G.kinetic hs hc (J.full (J.full f))
    have wc : w∈productChartCore G.kinetic O D := Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨φ,hs,hc,hu,J.full (J.full f),⟨f,rfl⟩,val.1,val.2⟩)
    apply rhsOn w wc
    filter_upwards [val.1] with x hx out
    rw [show w.1 x=_ from hx,image_eq_zero_of_notMem_tsupport (fun h => out (hu h)),zero_smul]
  obtain ⟨s,w,urep,chi,mask,form,mem,val,raw,est⟩ := go hZ le_rfl hζ le_rfl hκ le_rfl hσ le_rfl G J vel openO hr inner A χ smooth compact outside diff q dq wq rhs atom (δ:=1) (by norm_num)
  have wt (x : Phys) : angularWeight 0 1 ‖x‖*χ ‖x‖=χ ‖x‖ := by simp [angularWeight]
  simp only [angularWeight,neg_zero,zero_div,Real.rpow_zero,one_mul,tail_zero] at val form
  obtain ⟨z,zval,_,normVal,normJet,test⟩ := s.graph_witness G J norming q (fun x => χ ‖x‖)
    (smooth.continuous.memLp_top_of_hasCompactSupport compact volume) form w.1 val hB (.of_forall cap)
  refine ⟨z,?_,zval⟩
  have woff : ∀ᵐ x ∂μ, x∉O → w.1 x=0 := by
    filter_upwards [val] with x hx out
    simp [hx,outside _ (lt_of_not_ge fun h => out (inner (mem_closedBall_zero_iff.mpr h)))]
  have xpos : 0≤ s.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have ipos : 0≤ s.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have zj : ‖z.val.fst‖≤‖z‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [normVal,normJet,xpos])
  have len : ‖z‖^2≤ s.energy := by unfold AngularEnergySection.energy;linarith only [normJet,ipos]
  have wval : ⇑w.1 =ᵐ[μ] fun x => χ ‖x‖ • J.full (z.val.fst x) := by
    filter_upwards [val,zval] with x hw hz
    rw [hw,hz,J.full.map_smul_of_tower,smul_smul,pow_two]
  have tested : ‖w‖≤B₁*‖z‖ := ret z w mem wval
  have one := (tn w mem woff).trans (mul_le_mul_of_nonneg_left tested hT₀)
  have two := (lc _ woff).trans (mul_le_mul_of_nonneg_left (test.trans (mul_le_mul_of_nonneg_left zj (mul_nonneg hB (norm_nonneg _)))) hC)
  have srcBd : |(rhs w).re|≤(T₀*B₁+C*(B*‖J.full‖))*‖z‖ := by
    apply (Complex.abs_re_le_norm _).trans ((norm_add_le (T w) (L w.1)).trans _)
    exact (add_le_add one two).trans_eq (by ring)
  have loss := cut q s urep chi mask ρ
  have mc : P*‖G.kinetic.compLp q‖^2≤P*mass^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq 2) hP
  have rem : AngularChartDomain.Mask.ChartForm.lower (J:=J) 0 q χ 0 1=0 := by simp [AngularChartDomain.Mask.ChartForm.lower]
  simp only [angularWeight,neg_zero,zero_div,Real.rpow_zero,one_mul,tail_zero,rem,add_zero] at est
  norm_num only [Nat.cast_zero,zero_add,sub_zero,div_self (by norm_num : (1/2:ℝ)≠0),one_mul] at est
  apply absorb (show 0≤Y from mul_nonneg hK (mul_nonneg hP (sq_nonneg _)))
  apply len.trans (est.trans _)
  change _≤X*‖z‖+Y
  calc _ ≤ K*((T₀*B₁+C*(B*‖J.full‖))*‖z‖+P*mass^2) := by
            apply mul_le_mul_of_nonneg_left _ hK
            linarith only [srcBd,loss,mc]
         _ = _ := by dsimp [X,Y];ring

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
