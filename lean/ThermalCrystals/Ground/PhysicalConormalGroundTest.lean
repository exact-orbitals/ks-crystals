import ThermalCrystals.Ground.PhysicalConormalGroundColumn
import ThermalCrystals.Ground.PhysicalConormalOriginalPair
import ThermalCrystals.Ground.PhysicalConormalMaskReadout
import ThermalCrystals.Ground.GenericAngularTensorIntegrals
import ThermalCrystals.Ground.GenericAngularGaugedFirstNorm
import ThermalCrystals.Ground.PhysicalRealProductTests

/-! # The signed ground-state equation on the squared conormal test -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace ComplexConjugate Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain
open private column_real_scalar from ThermalCrystals.Ground.PhysicalConormalOriginalPair
open private compact_sq from ThermalCrystals.Ground.GenericAngularGroundGraphTest
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1≤l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "ns" => N-2
local notation "K" => ColumnSpace' S ns
local notation "μ" => (volume : Measure Phys)
local notation "P" => Phys × Phys

/-- The signed complex tensor equation with the unweighted mass interpreted
as an actual integrable pairing, including at zero cusp charge. -/
def ConormalGaugedJet.Tested {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u : ConormalGaugedJet V) (Z ζ : ℝ) (φ : Phys → ℝ) (p : Phys → V) (dp : Fin 3 → Phys → V) (q : P → ℂ) : Prop :=
  let w := fun z : P => φ z.1 • p z.2
  let X := fun (i : Fin 3) (z : P) => inner ℂ (fderiv ℝ φ z.1 (EuclideanSpace.single i 1) • p z.2) (u.dx i z)
  let Y := fun (i : Fin 3) (z : P) => inner ℂ (φ z.1 • dp i z.2) (u.dy i z)
  let B := fun z : P => inner ℂ (w z) (ζ • ∑ i : Fin 3, cuspDirection i z.2 • u.dy i z)
  let V₀ := fun z : P => inner ℂ (w z) ((Z/‖z.1‖) • u.value z)
  let ms := fun z : P => inner ℂ (w z) ((ζ^2/2) • u.value z)
  (∀ i, Integrable (X i) volume ∧ Integrable (Y i) volume) ∧ Integrable q volume ∧ Integrable B volume ∧
    Integrable V₀ volume ∧ Integrable (fun z => inner ℂ (w z) (u.value z)) volume ∧ Integrable ms volume ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, X i z)+(2:ℂ)⁻¹*(∑ i, ∫ z, Y i z)+(∫ z, q z)+(∫ z, B z)-(∫ z, V₀ z)-(∫ z, ms z)=0

section
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  {S₀ : Lattice} {n : ℕ}
local notation "V" => ColumnSpace' S₀ n
attribute [local irreducible] graph supported embed

/-- The value and three Cartesian test derivatives after the genuine square
of the spectral multiplier. -/
def conormalSquaredProbe (E : A →L[ℂ] V) {Y : Set Phys} (mY : MeasurableSet Y)
    (g : Rep n) (η : Phys → ℝ) (v : graph (embed E mY)) :
    (Phys → V) × (Fin 3 → Phys → V) :=
  let e := embed E mY v.val.fst
  let F := twoHoleColumnMult S₀ g
  ⟨fun y => F (F ((η y)^2 • e y)),fun i y => F (F
    (cutoffPartial (fun y => (η y)^2) i y • e y + (η y)^2 • (v.val.snd i : Lp V 2 μ) y))⟩
end

attribute [local irreducible] graph supported embed
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 750000

/-- Original ground-cell testing gives the full signed equation and all its
absolute pairings on the same physical square of the exterior and tag masks. -/
theorem twoColumn_conormal_ground_test (Γ : GroundCell M l hl) (hn : 2≤N) (c R : Phys)
    (Z ζ δ : ℝ) (green : GreenLocalRepresentative S Γ.cell.green) (cut : FieldTagCutoffs S)
    (ix : ∀ x, x+c∈tsupport cut.χ → x∈ball 0 (greenInjectivityRadius S))
    (iy : ∀ y, y+R∈tsupport cut.η → y∈ball 0 (greenInjectivityRadius S))
    {g : Rep ns} (d : FirstDerivatives S g) (sym : ∀ (π : Equiv.Perm (Fin ns)) q, g (q ∘ π)=g q)
    (plateau : ∀ q, twoHoleSmoothRep ns (greenProjection S c) (greenProjection S R) δ q*g q=g q)
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] (E : A →L[ℂ] K)
    (dom : ∀ q, TwoHoleFormDomain (greenProjection S c) (greenProjection S R) δ (E q))
    {Y₀ : Set Phys} (mY : MeasurableSet Y₀) (v : graph (embed E mY))
    {φ η : Phys → ℝ} (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (sη : ContDiff ℝ ∞ η) (cη : HasCompactSupport η)
    (px : ∀ x, φ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1)
    (py : ∀ y, η y≠0 → cut.η =ᶠ[𝓝 (y+R)] fun _ => 1) :
    let X := greenProjection S c
    let Y := greenProjection S R
    let T := twoHoleSmoothMask S ns X Y δ
    let u := Γ.conormalGroundJet hn c R cut T ζ
    let p := conormalSquaredProbe E mY g η v
    let t := fun z : P => cut.χ (z.1+c)*cut.η (z.2+R)*cuspGauge ζ z.2
    let bare := fun z : P => T (Γ.twoColumn hn (X+greenProjection S z.1,Y+greenProjection S z.2))
    let q := fun z : P => t z • conj (Γ.twoHoleRegularFormPair (n:=ns) (by omega) green X Y Z ζ z.1 z.2 (bare z) (φ z.1 • p.1 z.2))
    u.Tested Z ζ φ p.1 p.2 q := by
  intro X Y T u p t bare q
  let ψ := fun x => ((φ x:ℝ):ℂ)
  obtain ⟨sψ,cψ,_,der⟩ := physical_ofReal_test φ sφ cφ
  have xp : ∀ x, ψ x≠0 → cut.χ =ᶠ[𝓝 (x+c)] fun _ => 1 := fun x hx => px x (by simpa only [ψ,ne_eq,Complex.ofReal_eq_zero] using hx)
  have law := Γ.twoColumn_gauged_graph_tensor_equation hn c R Z ζ δ green cut ix iy d sym plateau E dom mY v sψ cψ sη cη xp py
  dsimp only at law
  simp only [der,column_real_scalar] at law
  obtain ⟨grad,iq,idr,ip,ims,zero⟩ := law
  have hv := (transverseGraph_compact_tensor E dom mY v (sη.pow 2) (compact_sq cη)).1
  have mp : MemLp p.1 2 μ := (twoHoleColumnMult S g).comp_memLp' ((twoHoleColumnMult S g).comp_memLp' hv)
  have mw := jointTensor_memLp (sψ.continuous.memLp_of_hasCompactSupport cψ : MemLp ψ 2 μ) mp
  have mu := (Γ.twoColumn_yGauge_joint_H1_norms hn T c R ζ cut).1
  have im := jointPair_integrable mw mu
  simp only [column_real_scalar] at im
  exact ⟨grad,iq,idr,ip,im,ims,zero⟩

end ThermalCrystals.Ground.GroundCell
