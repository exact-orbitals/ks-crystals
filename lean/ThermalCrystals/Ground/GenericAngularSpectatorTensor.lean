import ThermalCrystals.Ground.GenericAngularTensorKinetic
import ThermalCrystals.Ground.GenericAngularSpectatorSource
import ThermalCrystals.Ground.TwoHoleDomainLinear
import ThermalCrystals.Ground.GenericAngularTransverseDomain
import ThermalCrystals.Ground.GenericAngularSupportedFibre

/-! # The physical two-tag variational equation with its exterior source -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine PhysicalBoundary GateKinetic
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative
namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => M.q*l^3-2
local notation "K" => ColumnSpace' S ns
local notation "P" => Phys × Phys
local notation "volY" => (volume : Measure Phys)
local notation "volP" => (volume : Measure P)

/-- On an arbitrary compact transverse H¹ form test, the outer-masked y-gauged
Γ obeys the two-tag equation with the signed kinetic commutator as source.
Each term is absolutely integrable before reordering the pairings. -/
theorem twoColumn_gauged_tensor_with_source (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys) (Z ζ δ : ℝ)
    (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    {v : Phys → K} {dv : Fin 3 → Phys → K} (mv : MemLp v 2 volY) (mdv : ∀ i, MemLp (dv i) 2 volY)
    (wv : HasHilbertWeakGradient v dv) {s : Set Phys} (cs : IsCompact s) (sv : ∀ᵐ y ∂volY, y∉s → v y=0)
    (dom : ∀ᵐ y ∂volY, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (v y))
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ᵐ y ∂volY, v y≠0 → cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S ns X Y δ
    let D := twoHoleSmoothDerivatives S ns X Y δ
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun z : P => Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
    let ux := fun (i : Fin 3) (z : P) => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let w := fun z : P => φ z.1 • v z.2
    let wx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • v z.2
    let wy := fun (i : Fin 3) (z : P) => φ z.1 • dv i z.2
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z)) (w z))
    let drift := fun z : P => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    let pole := fun z : P => (Z/‖z.1‖) • u z
    let mass := fun z : P => (ζ^2/2) • u z
    let source := fun z : P => (m z*cuspGauge ζ z.2) • spectatorCommutator D
      (Γ.twoColumnSpectatorJet hn (X+greenProjection S z.1,Y+greenProjection S z.2))
    MemLp source 2 volP ∧ Integrable (fun z => ⟪w z,source z⟫_ℂ) volP ∧
    (∀ i, Integrable (fun z => ⟪wx i z,ux i z⟫_ℂ) volP ∧ Integrable (fun z => ⟪wy i z,uy i z⟫_ℂ) volP) ∧
    Integrable q volP ∧ Integrable (fun z => ⟪w z,drift z⟫_ℂ) volP ∧
    Integrable (fun z => ⟪w z,pole z⟫_ℂ) volP ∧ Integrable (fun z => ⟪w z,mass z⟫_ℂ) volP ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ) + (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ) +
      (∫ z, q z) + (∫ z, ⟪w z,drift z⟫_ℂ) - (∫ z, ⟪w z,pole z⟫_ℂ) - (∫ z, ⟪w z,mass z⟫_ℂ) = ∫ z, ⟪w z,source z⟫_ℂ := by
  classical
  intro X Y T D m F f dy u ux uy w wx wy q drift pole mass source
  have kin := Γ.twoColumn_yGauge_tensor_kinetic hn c R ζ cut T sφ cφ mv mdv wv cs sv px py
  let k := Γ.gaugedTaggedKinetics hn c R ζ cut T
  have norms := Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut
  have tw := jointTensor_test sφ cφ mv mdv wv
  have wd : ∀ᵐ z ∂volP, TwoHoleFormDomain X Y δ (w z) :=
    (Measure.quasiMeasurePreserving_snd.ae dom).mono fun z h => h.smul (φ z.1)
  have ext := Γ.twoColumn_yGauge_source_form hn c R Z ζ δ green cut ix iy w tw.1 wd
  let rest := fun z : P => m z • T (cuspGauge ζ z.2 • Γ.twoHoleRestGraph hn X Y Z ζ z)
  have qe : q =ᵐ[volP] fun z => ⟪w z,rest z⟫_ℂ + ⟪w z,source z⟫_ℂ := ext.2.2.2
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
  refine ⟨ext.1,ext.2.1,fun i => ⟨jointPair_integrable (tw.2.1 i) (norms.2.1 i),jointPair_integrable (tw.2.2.1 i) (norms.2.2 i)⟩,
    ext.2.2.1,gd.congr (Filter.EventuallyEq.symm ed),?_,?_,?_⟩
  · simpa only [ep] using gp
  · simpa only [em] using gm
  have kx : (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ)=∫ z, ⟪w z,(k z).1⟫_ℂ := kin.1
  have ky : (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ)=∫ z, ⟪w z,(k z).2⟫_ℂ := kin.2
  rw [kx,ky,integral_congr_ae qe,integral_add gr ext.2.1,integral_congr_ae ed]
  simp only [ep,em]
  have h : (∫ z, ⟪w z,(k z).1⟫_ℂ) - (∫ z, ⟪w z,po₀ z⟫_ℂ) + (∫ z, ⟪w z,(k z).2⟫_ℂ) +
    (∫ z, ⟪w z,dr₀ z⟫_ℂ) - (∫ z, ⟪w z,mu₀ z⟫_ℂ) + (∫ z, ⟪w z,rest z⟫_ℂ) = 0 := prod.2
  linear_combination h

open ColumnEngine.TransverseDomain

/-- On a bounded supported transverse form graph, every vector is a test of
the inhomogeneous two-tag equation. No spectator multiplier is applied to the
test and the source is the kinetic correction of the original ground column. -/
theorem twoColumn_gauged_graph_tensor_with_source (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys)
    (Z ζ δ : ℝ) (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (E : Q →L[ℂ] K) (dom : ∀ q, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (E q))
    {V U : Set Phys} (mV : MeasurableSet V) (sub : V ⊆ U) (compact : IsCompact U)
    (t : graph (embed E mV)) {φ : Phys → ℂ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ)
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ y∈V, cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    let v := fun y : Phys => embed E mV t.val.fst y
    let dv := fun (i : Fin 3) (y : Phys) => (t.val.snd i : Lp K 2 volY) y
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S ns X Y δ
    let D := twoHoleSmoothDerivatives S ns X Y δ
    let m := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)
    let F := fun z : P => Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2)
    let f := Γ.chartYSlice hn T R cut.χ cut.η Γ.cell.ψ
    let dy := Γ.chartYSliceD hn T R cut.χ cut.η Γ.cell.ψ
    let u := fun z : P => cuspGauge ζ z.2 • f (z.1+c) z.2
    let ux := fun (i : Fin 3) (z : P) => cuspGauge ζ z.2 • Γ.chartXSliceD hn T c R cut.χ cut.η Γ.cell.ψ z.2 i z.1
    let uy := fun (i : Fin 3) (z : P) => cuspGaugeD ζ (f (z.1+c)) (dy (z.1+c)) i z.2
    let w := fun z : P => φ z.1 • v z.2
    let wx := fun (i : Fin 3) (z : P) => fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • v z.2
    let wy := fun (i : Fin 3) (z : P) => φ z.1 • dv i z.2
    let q := fun z : P => (m z*cuspGauge ζ z.2 : ℝ) • conj
      (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (T (F z)) (w z))
    let drift := fun z : P => ζ • ∑ i : Fin 3, cuspDirection i z.2 • uy i z
    let pole := fun z : P => (Z/‖z.1‖) • u z
    let mass := fun z : P => (ζ^2/2) • u z
    let source := fun z : P => (m z*cuspGauge ζ z.2) • spectatorCommutator D
      (Γ.twoColumnSpectatorJet hn (X+greenProjection S z.1,Y+greenProjection S z.2))
    MemLp source 2 volP ∧ Integrable (fun z => ⟪w z,source z⟫_ℂ) volP ∧
    (∀ i, Integrable (fun z => ⟪wx i z,ux i z⟫_ℂ) volP ∧ Integrable (fun z => ⟪wy i z,uy i z⟫_ℂ) volP) ∧
    Integrable q volP ∧ Integrable (fun z => ⟪w z,drift z⟫_ℂ) volP ∧
    Integrable (fun z => ⟪w z,pole z⟫_ℂ) volP ∧ Integrable (fun z => ⟪w z,mass z⟫_ℂ) volP ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,ux i z⟫_ℂ) + (2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,uy i z⟫_ℂ) +
      (∫ z, q z) + (∫ z, ⟪w z,drift z⟫_ℂ) - (∫ z, ⟪w z,pole z⟫_ℂ) - (∫ z, ⟪w z,mass z⟫_ℂ) = ∫ z, ⟪w z,source z⟫_ℂ := by
  intro v dv
  have val := embed_ae E mV t.val.fst
  have supp := (mem_supported_iff mV t.val.fst.val).mp t.val.fst.property
  have hs : ∀ᵐ y ∂volY, y∉V → v y=0 := by
    filter_upwards [val,supp] with y e h
    exact fun o => e.trans ((congrArg E (h o)).trans (map_zero E))
  apply Γ.twoColumn_gauged_tensor_with_source hn c R Z ζ δ green cut ix iy sφ cφ
    (Lp.memLp (embed E mV t.val.fst)) (fun i => Lp.memLp (t.val.snd i))
    ((mem_graph_iff (embed E mV) t.val).mp t.property) compact
    (hs.mono fun _ h hit => h (fun x => hit (sub x))) (val.mono fun y e => e.symm ▸ dom _) px
  exact hs.mono fun y h nz => py y (not_not.mp (fun o => nz (h o)))

end GroundCell
end ThermalCrystals.Ground
