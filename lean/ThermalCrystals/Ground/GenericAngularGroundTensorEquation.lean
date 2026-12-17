import ThermalCrystals.Ground.GenericAngularTensorKinetic
import ThermalCrystals.Ground.GenericAngularGaugedPlateau
import ThermalCrystals.Ground.TwoHoleDomainLinear

/-! # The physical two-tag variational equation on the narrow squared tensor core -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary GateKinetic
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
open private chartWeak_map from ThermalCrystals.Ground.GenericProductChartMultiplier
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => M.q*l^3-2
local notation "K" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure P)

/-- The y-gauged physical Γ solves the original variational equation on the
narrow squared tensor core. All six derivatives are the actual physical tag
derivatives. The full regular form is evaluated at independent x and y, the
x pole remains bare, and the y drift and negative shift have their physical
coefficients. The spatial cutoffs are required to be one only near nonzero
values of the tested factors. -/
theorem twoColumn_gauged_tensor_equation (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (Z ζ δ : ℝ)
    (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    {b : Rep ns} (B : FirstDerivatives S b) (sym : ∀ (π : Equiv.Perm (Fin ns)) q, b (q ∘ π)=b q)
    (plateau : ∀ q, twoHoleSmoothRep ns (greenProjection S c) (greenProjection S R) δ q*b q=b q)
    {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    {v : Phys → K} {dv : Fin 3 → Phys → K} (mv : MemLp v 2 volY) (mdv : ∀ i, MemLp (dv i) 2 volY)
    (wv : HasHilbertWeakGradient v dv) {s : Set Phys} (cs : IsCompact s) (sv : ∀ᵐ y ∂volY, y∉s → v y=0)
    (dom : ∀ᵐ y ∂volY, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (v y))
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ᵐ y ∂volY, v y≠0 → cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S ns X Y δ
    let J := twoHoleColumnMult S b
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun z : P => Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
    let ux := fun (i : Fin 3) (z : P) => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let w := fun z : P => φ z.1 • J (J (v z.2))
    let wx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • J (J (v z.2))
    let wy := fun (i : Fin 3) (z : P) => φ z.1 • J (J (dv i z.2))
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z)) (w z))
    let drift := fun z : P => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    let pole := fun z : P => (Z/‖z.1‖) • u z
    let mass := fun z : P => (ζ^2/2) • u z
    (∀ i, Integrable (fun z => ⟪wx i z,ux i z⟫_ℂ) volP ∧ Integrable (fun z => ⟪wy i z,uy i z⟫_ℂ) volP) ∧
    Integrable q volP ∧ Integrable (fun z => ⟪w z,drift z⟫_ℂ) volP ∧
    Integrable (fun z => ⟪w z,pole z⟫_ℂ) volP ∧ Integrable (fun z => ⟪w z,mass z⟫_ℂ) volP ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ) + (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ) +
      (∫ z, q z) + (∫ z, ⟪w z,drift z⟫_ℂ) - (∫ z, ⟪w z,pole z⟫_ℂ) - (∫ z, ⟪w z,mass z⟫_ℂ) = 0 := by
  classical
  intro X Y T J m F f dy u ux uy w wx wy q drift pole mass
  let A := J.comp J
  let a := fun y => A (v y)
  have ma := A.comp_memLp' mv
  have mad i := A.comp_memLp' (mdv i)
  have wa := chartWeak_map A mv mdv wv
  have sa : ∀ᵐ y ∂volY, y∉s → a y=0 := sv.mono fun y h o => (congrArg A (h o)).trans (map_zero A)
  have ps : ∀ᵐ y ∂volY, a y≠0 → cut.η =ᶠ[𝓝 (y+R)] fun _ => 1 :=
    py.mono fun y h nz => h fun z => nz ((congrArg A z).trans (map_zero A))
  have kin := Γ.twoColumn_yGauge_tensor_kinetic hn c R ζ cut T sφ cφ ma mad wa cs sa px ps
  let k := Γ.gaugedTaggedKinetics hn c R ζ cut T
  have norms := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  have tw := jointTensor_test sφ cφ ma mad wa
  have tw₀ := jointTensor_test sφ cφ mv mdv wv
  let t := fun z : P => φ z.1 • v z.2
  have wd : ∀ᵐ z ∂volP, TwoHoleFormDomain X Y δ (t z) :=
    (Measure.quasiMeasurePreserving_snd.ae dom).mono fun z h => h.smul (φ z.1)
  have ext := Γ.twoColumn_yGauge_squared_form hn c R Z ζ δ green cut ix iy B sym plateau t tw₀.1 wd
  have we (z : P) : J (J (t z))=w z := by simp only [t,w,map_smul]
  let rest := fun z : P => m z • T (cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z)
  have qe : q =ᵐ[volP] fun z => ⟪w z,rest z⟫_ℂ := by
    filter_upwards [ext.1] with z h
    simpa only [q,←we] using h
  have prod := Γ.twoColumn_yGauge_product_integrable hn c R Z ζ cut T w tw.1
  let d₀ := fun (x : Phys) (i : Fin 3) (y : Phys) => Γ.twoColumnGradSecond hn i (X+greenProjection S x,Y+greenProjection S y)
  let f₀ := fun (x y : Phys) => F (x,y)
  let dr₀ := fun z : P => m z • T (ζ • ∑ i : Fin 3, cuspDirection i z.2 • cuspGaugeD ζ (f₀ z.1) (d₀ z.1) i z.2)
  let po₀ := fun z : P => m z • T (cuspGauge ζ z.2 • ((Z/‖z.1‖) • F z))
  let mu₀ := fun z : P => m z • T (cuspGauge ζ z.2 • ((ζ^2/2) • F z))
  have value (z : P) : f (z.1+c) z.2 = m z • T (F z) := by
    have eqn : ((Λ.supercell l hl).lift id (z.1+c),(Λ.supercell l hl).lift id (z.2+R)) =
        (X+greenProjection S z.1,Y+greenProjection S z.2) := by
      change (greenProjection S (z.1+c),greenProjection S (z.2+R))=_
      simp only [X,Y,greenProjection_add,add_comm]
    simp only [f,chartYSlice,twoTagChartLift,T.map_smul_of_tower,m,F,Γ.twoColumn_eq_twoLevelColumn hn,eqn]
  have ep (z : P) : pole z=po₀ z := by
    simp only [pole,po₀,u,value,T.map_smul_of_tower]
    module
  have em (z : P) : mass z=mu₀ z := by
    simp only [mass,mu₀,u,value,T.map_smul_of_tower]
    module
  have ed : (fun z : P => ⟪w z,drift z⟫_ℂ) =ᵐ[volP] fun z => ⟪w z,dr₀ z⟫_ℂ := by
    filter_upwards [Γ.twoColumn_gauged_plateau_jets hn c R,Measure.quasiMeasurePreserving_snd.ae py] with z hj hp
    by_cases hx : φ z.1=0
    · simp [w,hx]
    by_cases hy : v z.2=0
    · simp [w,hy]
    let χ := px z.1 hx
    let η := hp hy
    have e : m z=1 := by simp only [m,χ.self_of_nhds,η.self_of_nhds,mul_one]
    have hs := (hj cut T ζ χ η).2.1
    apply congrArg (inner ℂ (w z))
    simp only [drift,dr₀,e,one_smul,T.map_smul_of_tower,map_sum]
    apply congrArg (ζ • ·)
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (cuspDirection i z.2 • ·) (hs i)
  have gp : Integrable (fun z => ⟪w z,po₀ z⟫_ℂ) volP := (prod.1 _ (Or.inr (Or.inl rfl))).2
  have gm : Integrable (fun z => ⟪w z,mu₀ z⟫_ℂ) volP := (prod.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))).2
  have gd : Integrable (fun z => ⟪w z,dr₀ z⟫_ℂ) volP := (prod.1 _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).2
  have gr : Integrable (fun z => ⟪w z,rest z⟫_ℂ) volP := (prod.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).2
  refine ⟨fun i => ⟨jointPair_integrable (tw.2.1 i) (norms.2.1 i),jointPair_integrable (tw.2.2.1 i) (norms.2.2 i)⟩,
    gr.congr (Filter.EventuallyEq.symm qe),gd.congr (Filter.EventuallyEq.symm ed),?_,?_,?_⟩
  · simpa only [ep] using gp
  · simpa only [em] using gm
  have kx : (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ)=∫ z, ⟪w z,(k z).1⟫_ℂ := kin.1
  have ky : (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ)=∫ z, ⟪w z,(k z).2⟫_ℂ := kin.2
  rw [kx,ky,integral_congr_ae qe,integral_congr_ae ed]
  simp only [ep,em]
  have h : (∫ z, ⟪w z,(k z).1⟫_ℂ) - (∫ z, ⟪w z,po₀ z⟫_ℂ) + (∫ z, ⟪w z,(k z).2⟫_ℂ) +
    (∫ z, ⟪w z,dr₀ z⟫_ℂ) - (∫ z, ⟪w z,mu₀ z⟫_ℂ) + (∫ z, ⟪w z,rest z⟫_ℂ) = 0 := prod.2
  linear_combination h

end GroundCell
end ThermalCrystals.Ground
