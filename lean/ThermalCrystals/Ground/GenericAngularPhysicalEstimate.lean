import ThermalCrystals.Ground.GenericAngularPhysicalForm
import ThermalCrystals.Ground.GenericAngularPhysicalDrift
import ThermalCrystals.Ground.GenericAngularMassTest
import ThermalCrystals.Ground.GenericAngularActionReal

/-! # The uniform angular energy estimate from the original physical product equation -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
local notation "μ" => (volume : Measure Phys)

/-- Lemma E for a Hilbert-valued physical graph column. Starting with its ordinary
unweighted x gradient and L² transverse/spectator graph representative, the original
product equation produces the four regularized energies and the tested source bound.
All constants and the entire outer-mass region are chosen before the supercell
fibres, cutoffs, regularization, original state, source and test. The alternative
k=0 includes the ordinary unweighted Hardy base. -/
theorem angular_energy_of_original_equation (k : ℕ) {a ε Zmax ζmax κmax σmax C₁ C₂ : ℝ}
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
      {domain : F → Prop} (_dense : Dense {f | domain f}) (χ : ℝ → ℝ),
      ContDiff ℝ ∞ (fun x : Phys => χ ‖x‖) → HasCompactSupport (fun x : Phys => χ ‖x‖) →
      (∀ r>radius, χ r=0) → (∀ r>0, DifferentiableAt ℝ χ r) →
      ∀ (u : Lp F 2 μ) (du : Fin 3 → Lp H 2 μ), HasHilbertWeakGradient (G.kinetic.compLp u) (fun j => du j) →
      ∀ source : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ (φ : Phys → ℂ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U →
        ∀ f, domain f → let t := productChartTensor G.kinetic hs hc f
        angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ t=source t) →
      ∀ {δ : ℝ}, 0<δ →
      let g := fun r => angularWeight a δ r*χ r
      let v := angularTail k u
      ∃ (D : AngularEnergySection G.fibre k a δ) (t : ProductChartGraph 3 F H),
        D.u=G.kinetic.compLp u ∧ D.χ=χ ∧ D.J=J.value ∧
        (D.formRep =ᵐ[μ] fun x => g ‖x‖ • J.form (G.spectator (v x))) ∧
        t∈productChartCore G.kinetic U domain ∧
        (⇑t.1 =ᵐ[μ] fun x => (g ‖x‖)^2 • J.full (J.full (v x))) ∧
        angularPhysicalAction A.full G.kinetic G.dy vel.derivative u du Z ζ κ t=source t ∧
        D.energy ≤ C*(|(source t).re| + A.loss k u g/2 +
          (((k:ℝ)+1/2)/((k:ℝ)+1/2-a))*radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ χ/2 +
          angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative + D.outerMass ρ +
          AngularChartDomain.Mask.ChartForm.lower (J:=J) k u χ ε δ) := by
  let b := (k:ℝ)+1/2
  let L := (k:ℝ)*(C₁+C₂)
  obtain ⟨ρ,C,hρ,hρ1,hC,solve⟩ := angularEnergy_coercive (b:=b) ha (by dsimp [b];positivity) hab Zmax ζmax
    (σmax+κmax+ζmax^2/2) L (by positivity)
  refine ⟨ρ,C,hρ,hρ1,hC,?_⟩
  intro F Q H _ _ _ _ _ _ _ _ _ _ _ _ n m Z ζ κ σ hZ zmax hζ vmax hκ kmax hσ smax G J vel U openU radius hr ballU A domain dense χ smooth compact vanishes diff u du weak source eq δ hδ g v
  have inside : tsupport (fun x : Phys => χ ‖x‖)⊆U := by
    apply Subset.trans _ ballU
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    exact le_of_not_gt fun h => hx (vanishes _ h)
  obtain ⟨D,uD,jD,cD,form,dyD⟩ := J.exists_section k (a:=a) hδ χ openU dense smooth compact inside u du weak
  subst χ
  have hweak : HasHilbertWeakGradient D.u (fun i => du i) := by rw [uD];exact weak
  have pres (f : F) : G.kinetic ((J.full.comp J.full) f)=D.J.adjoint (D.J (G.kinetic f)) := by rw [jD];exact J.squared_kinetic f
  obtain ⟨t,mem,wt,val,_,xpair,rad⟩ := D.original_x_test ha hab hδ G.kinetic (J.full.comp J.full) pres openU dense smooth compact inside diff u uD.symm du hweak
  have sg : ContDiff ℝ ∞ (fun x : Phys => g ‖x‖) := (contDiff_physicalAngularWeight a hδ).mul smooth
  have cg : HasCompactSupport (fun x : Phys => g ‖x‖) := compact.mul_left
  have hg := sg.continuous.memLp_top_of_hasCompactSupport cg volume
  have hχ := smooth.continuous.memLp_top_of_hasCompactSupport compact volume
  have off : ∀ᵐ x ∂μ, x∉U → t.1 x=0 := by
    filter_upwards [wt] with x hx out
    have zero := vanishes _ (lt_of_not_ge fun h => out (ballU (mem_closedBall_zero_iff.mpr h)))
    simp [hx,zero]
  have action := angularPhysicalAction_on_core A.full openU.measurableSet
    (fun p q => A.continuous (G.spectator p) (G.spectator q)) (C:=(‖A.frozen‖+C₁+C₂)*‖G.spectator‖^2)
    (by positivity) (A.full_cap hc₁ hc₂) G.kinetic G.dy vel.derivative u du weak Z ζ κ source domain eq t mem off
  refine ⟨D,t,uD,rfl,jD,form,mem,wt,action,?_⟩
  have yp := (D.original_y_test G.kinetic G.dy (J.full.comp J.full) J.derivative
    (fun i f => by rw [jD];exact J.squared_derivative i f)
    (fun i f => by rw [jD];exact J.derivative_mem i f) G.derivative_singleValued u t.1 uD.symm hg wt).2
  have dr := vel.original_drift D u (G.kinetic.compLp t.1) uD.symm jD hg val dyD hζ
  have sp := A.original_bound openU hr ballU he hδ stage hc₁ hc₂ D u t.1 vanishes hχ hg form wt
  have pole := (D.original_pole_test Z hZ _ hg val).2.2
  have mass := D.original_mass_test _ val
  rw [uD] at mass pole
  have re := angularPhysicalAction_real A.full G.kinetic G.dy vel.derivative u du weak Z ζ κ t
  rw [action,mass] at re
  let xcost := radialTransitionCost (fun x => D.J (angularTail k D.u x)) a δ D.χ
  let ycost := angularTransverseCost (fun x => G.kinetic (v x)) g J.derivative
  let loss := A.loss k u g
  let lower := AngularChartDomain.Mask.ChartForm.lower (J:=J) k u D.χ ε δ
  let cost := |(source t).re| + loss/2 + (b/(b-a))*xcost/2 + ycost
  have hp : 0≤D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hy : 0≤D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0≤D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  have hm : 0≤D.mass := integral_nonneg fun _ => sq_nonneg _
  have ho : 0≤D.outerMass ρ := integral_nonneg fun _ => sq_nonneg _
  have hl : 0≤lower := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hxc : 0≤xcost := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hyc : 0≤ycost := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hsc : 0≤loss := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _
  have hcost : 0≤cost := by dsimp only [cost];positivity [show 0<b-a from sub_pos.mpr hab,show 0<b from by dsimp [b];positivity]
  change D.energy ≤ C*(cost+D.outerMass ρ+lower)
  apply solve D.xEnergy D.invEnergy D.yEnergy D.formEnergy D.mass (D.outerMass ρ) lower cost
    hp hy hq hm ho hl hcost D.hardy (D.mass_split ha hδ hρ)
  have poleCap : Z*Real.sqrt D.invEnergy*Real.sqrt D.mass ≤ Zmax*Real.sqrt D.invEnergy*Real.sqrt D.mass := by gcongr
  have driftCap : ζ*Real.sqrt D.yEnergy*Real.sqrt D.mass ≤ ζmax*Real.sqrt D.yEnergy*Real.sqrt D.mass := by gcongr
  have shiftCap : (σ+κ+ζ^2/2)*D.mass ≤ (σmax+κmax+ζmax^2/2)*D.mass := by gcongr
  dsimp only [cost,xcost,ycost,lower,loss,L,b,v,g]
  dsimp only at rad xpair yp dr sp
  linarith only [xpair,rad,yp,dr,sp,pole,re,le_abs_self (source t).re,poleCap,driftCap,shiftCap]

end ThermalCrystals.Ground.ColumnEngine
