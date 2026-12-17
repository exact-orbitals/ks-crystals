import ThermalCrystals.Ground.GenericAngularMaskedCore
import ThermalCrystals.Ground.GenericAngularPhysicalEstimate

/-! # The physical angular estimate from spectator-masked tensor tests -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
local notation "μ" => (volume : Measure Phys)

/-- The fully regularized four-energy estimate only uses the product equation on
twice-masked spectator vectors. The original column belongs to the outer form graph,
and the resulting squared test belongs to the closed span of the inner masked atoms. -/
theorem angular_energy_of_masked_equation (k : ℕ) {a ε Zmax ζmax κmax σmax C₁ C₂ : ℝ}
    (ha : 0≤a) (hab : a<(k:ℝ)+1/2) (he : ε<1/4) (stage : k=0 ∨ a=angularExponent k ε)
    (_hZmax : 0≤Zmax) (_hζmax : 0≤ζmax) (hκmax : 0≤κmax) (hσmax : 0≤σmax) (hc₁ : 0≤C₁) (hc₂ : 0≤C₂) :
    ∃ ρ C : ℝ, 0<ρ ∧ ρ≤1 ∧ 0≤C ∧
    ∀ {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [TopologicalSpace.SeparableSpace F]
      [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [TopologicalSpace.SeparableSpace Q]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {n m : ℕ} {Z ζ κ σ : ℝ}, 0≤Z → Z≤Zmax → 0≤ζ → ζ≤ζmax → 0≤κ → κ≤κmax → 0≤σ → σ≤σmax →
      ∀ (G : AngularChartDomain F Q H n) (J : G.Mask) (vel : J.Velocity)
      {U : Set Phys} (_openU : IsOpen U) {radius : ℝ} (_hr : 0≤radius)
      (_ballU : closedBall (0:Phys) radius ⊆ U) (A : J.ChartForm U k m σ C₁ C₂)
      (χ : ℝ → ℝ),
      ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) → HasCompactSupport (fun x : Phys => χ ‖x‖) →
      (∀ r>radius, χ r=0) → (∀ r>0, DifferentiableAt ℝ χ r) →
      ∀ (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ), HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j) →
      ∀ source : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U →
        ∀ f, let t := productChartTensor G.kinetic hs hc (J.full (J.full f))
        angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ t=source t) →
      ∀ {δ : ℝ}, 0<δ →
      let g := fun r => angularWeight a δ r*χ r
      let v := angularTail k u
      ∃ (D : AngularEnergySection G.fibre k a δ) (t : ProductChartGraph 3 F H),
        D.u=G.kinetic.compLp u ∧ D.χ=χ ∧ D.J=J.value ∧
        (D.formRep =ᵐ[μ] fun x => g ‖x‖ • J.form (G.spectator (v x))) ∧
        t∈productChartCore G.kinetic U (fun f => f∈Set.range (J.full.comp J.full)) ∧
        (⇑t.1 =ᵐ[μ] fun x => (g ‖x‖)^2 • J.full (J.full (v x))) ∧
        angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ t=source t ∧
        D.energy ≤ C*(|(source t).re| + A.loss k u g/2 +
          (((k:ℝ)+1/2)/((k:ℝ)+1/2-a))*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 +
          angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative + D.outerMass ρ +
          AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,estimate⟩ := angular_energy_of_original_equation k ha hab he stage
    _hZmax _hζmax hκmax hσmax hc₁ hc₂
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n m Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel U openU radius hr ballU A χ smooth compact vanishes diff u du weak source eq δ hδ g v
  have inside : tsupport (fun x : Phys => χ ‖x‖) ⊆ U := by
    apply Subset.trans _ ballU
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    exact mem_closedBall_zero_iff.mpr (le_of_not_gt fun h => hx (vanishes _ h))
  have smoothA := fun p q => A.continuous (G.spectator p) (G.spectator q)
  obtain ⟨L,action⟩ := exists_angular_physical_action A.full openU.measurableSet smoothA
    (C:=(‖A.frozen‖+C₁+C₂)*‖G.spectator‖^2) (by positivity) (A.full_cap hc₁ hc₂)
    G.kinetic G.dy vel.derivative u du weak Z ζ κ
  have dense : Dense {f : F | True} := by simp
  have primitive (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ ⊆ U) (f : F) (_ : True) : angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ (productChartTensor G.kinetic hs hc f)=L (productChartTensor G.kinetic hs hc f) := by
    apply Eq.symm (action (productChartTensor G.kinetic hs hc f) ?_)
    filter_upwards [(productChartTensor_spec G.kinetic hs hc f).1] with x hx out
    rw [hx,image_eq_zero_of_notMem_tsupport (fun h => out (hu h)),zero_smul]
  obtain ⟨D,t,uD,cD,jD,form,mem,wt,_,bound⟩ := estimate hZ zmax hζ vmax hκ kmax hσ smax G J vel openU hr ballU A dense χ smooth compact vanishes diff u du weak L primitive hδ
  have masked := angularChart_squared_mem_masked_core G.kinetic (J.full.comp J.full) (J.value.adjoint.comp J.value)
    J.squared_kinetic openU ((contDiff_physicalAngularWeight a hδ).mul smooth) compact.mul_left
    (tsupport_mul_subset_right.trans inside) k u ⟨du,weak⟩ t mem wt
  have off : ∀ᵐ x ∂μ, x∉U → t.1 x=0 := by
    filter_upwards [wt] with x hx out
    rw [hx]
    have zero := vanishes _ (lt_of_not_ge fun h => out (ballU (mem_closedBall_zero_iff.mpr h)))
    simp only [zero,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_smul]
  have eqt := angularPhysicalAction_on_core A.full openU.measurableSet smoothA
    (C:=(‖A.frozen‖+C₁+C₂)*‖G.spectator‖^2) (by positivity) (A.full_cap hc₁ hc₂)
    G.kinetic G.dy vel.derivative u du weak Z ζ κ source _ (fun φ hs hc hu _ ⟨f,hf⟩ => hf ▸ eq φ hs hc hu f) t masked off
  rw [action t off,eqt] at bound
  exact ⟨D,t,uD,cD,jD,form,masked,wt,eqt,bound⟩

end ThermalCrystals.Ground.ColumnEngine
