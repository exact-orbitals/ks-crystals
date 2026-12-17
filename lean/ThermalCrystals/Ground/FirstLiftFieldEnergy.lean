import ThermalCrystals.Ground.FirstLiftFieldSource
import ThermalCrystals.Ground.FirstLiftAmbientGain

/-! # The first Cartesian energy on the actual field-weighted first lift -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.GroundCell
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
open PhysicalBoundary Transport LiftRegularity ColumnEngine TransverseDomain
attribute [local instance] InnerProductSpace.complexToReal
set_option linter.unusedSectionVars false

/-- The two final rows of the field energy on an abstract graph: the signed
pairing on squared tests and the Cartesian gain. -/
private theorem firstLift_energy_tail {n : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : F →L[ℝ] H) (inj : Function.Injective J) (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y)
    (cmp : J.comp A = K.comp J) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ f : F, ‖A f‖^2 ≤ inner ℝ f (A (A f)) + ‖E (J f)‖^2)
    (v : energyGraph n J) (P : Column n H) (dual : Column n F) (src : Column n H) (U : Set (Space n))
    (U' : Set (Space n)) (hU : U ⊆ U')
    (law : ∀ z : energyGraph n J, InteriorEnergyTest J U' z →
      EnergyEquationAt J v (transverseMask J A K cmp (transverseMask J A K cmp z)) P dual)
    (ip : H → H → ℝ) (hip : ∀ x y, ip x y = inner ℝ x y)
    (signed : ∀ᵐ x ∂volume, x ∈ U → ∀ f : F,
      inner ℝ (dual x) (A (A f)) = ip (src x) (J (A (A f)))) :
    let mask := transverseMask J A K cmp
    (∀ z : energyGraph n J, InteriorEnergyTest J U z →
        inner ℝ v (mask (mask z)) = inner ℝ (P + src) (energyValue J (mask (mask z)))) ∧
    ∀ θ : Cutoff n, tsupport θ ⊆ U → ∀ i : Fin n,
      ∃ z : energyGraph n J, energyValue J z = cutColumn θ (K.compLpL 2 volume (energyGradient J i v)) ∧
        ‖z‖ ≤ Real.sqrt 2 * (‖cutColumn θ (K.compLpL 2 volume (P + src))‖ +
          ‖chartError J θ (mask v)‖) +
          (‖cutColumn (cutDeriv i θ) (E.compLpL 2 volume (energyValue J v))‖ +
            ‖cutColumn θ (E.compLpL 2 volume (energyGradient J i v))‖) +
          ‖cutEnergy J (cutDeriv i θ) (mask v)‖ := by
  intro mask
  replace signed : ∀ᵐ x ∂volume, x ∈ U → ∀ f : F,
      inner ℝ (dual x) (A (A f)) = inner ℝ (src x) (J (A (A f))) :=
    signed.mono fun x h hx f => (h hx f).trans (hip _ _)
  have onChart (z : energyGraph n J) (test : InteriorEnergyTest J U z) :
      EnergyEquationAt J v (mask (mask z)) P dual :=
    law z (test.imp fun _ h => ⟨h.1, h.2.1.trans hU, h.2.2⟩)
  constructor
  · intro z hz
    have h := firstLift_signed_pair J inj A K cmp dual src U signed z hz
    change inner ℝ dual (energyTransverse J (mask (mask z))) =
      inner ℝ src (energyValue J (mask (mask z))) at h
    rw [inner_add_left, ← h]
    exact onChart z hz
  · intro θ hθ i
    exact firstLift_ambient_gain J inj A K E cmp sym ims v P dual src U onChart signed θ hθ i

/-- The graph norm is inferred on abstract Hilbert spaces, then specialized. -/
private abbrev firstLiftEnergyGraphSpace {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (E : U →L[ℝ] V) :
    NormedSpace ℝ (energyGraph 3 E) := inferInstance

/-- The submodule inner product of a graph over abstract Hilbert spaces. -/
private abbrev firstLiftEnergyGraphInner {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (m : ℕ) (E : U →L[ℝ] V) : InnerProductSpace ℝ (energyGraph m E) :=
  Submodule.innerProductSpace (energyGraph m E)
attribute [local instance] firstLiftEnergyGraphInner

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^(3:ℕ)
local notation "H₀" => ColumnSpace' S (N-(2:ℕ))
local notation "volP" => (volume : Measure (Phys × Phys))

section
variable (Γ : GroundCell M l hl) (hn : 2 ≤ (M.q*l^3)) {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {hN : (M.q*l^3) = (M.q*l^3)-2+2}
    {Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) (δ/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (hδ : 0 < δ) (cut : FieldTagCutoffs (Λ.supercell l hl)) (U : Lp Q.Carrier 2 volP)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (o : ℝ)
local instance firstLiftEnergyGraph : NormedSpace ℝ (energyGraph 3 (Q.evaluation.restrictScalars ℝ)) :=
  firstLiftEnergyGraphSpace (Q.evaluation.restrictScalars ℝ)
local notation "Z₀" => twoHoleSiteCharge M l hl (greenProjection S c)
local notation "ζ₀" => twoHoleSiteCharge M l hl (greenProjection S R)
local notation "gate" => twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)

attribute [local irreducible] energyGraph in
private theorem firstLift_field_injective (ha : 0 < a) (hD : 1 ≤ D) :
    let T := F.varyingDomain ha hD
    let I := Q.evaluation.restrictScalars ℝ
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    Function.Injective J := by
  intro T I J
  exact (energyValue_injective (m := 3) I (physicalEvaluation_injective Q)).comp T.toGraph.injective

include hδ in
attribute [local irreducible] energyGraph in
/-- The principal mode of the field chart, read with this file's graph map. -/
private theorem firstLift_principal_read (ha : 0 < a) (hD : 1 ≤ D)
    (ψ : Cutoff 3) (sub : tsupport ψ ⊆ ball 0 b) (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) b, ⇑χ =ᶠ[𝓝 X] fun _ => 1) :
    let T := F.varyingDomain ha hD
    let I := Q.evaluation.restrictScalars ℝ
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let mV := measurableSet_ball (x := (0 : Phys)) (ε := b)
    let data := Γ.physicalFrozenModeData hn F G cut U
    let adm := F.firstLift_supported_mul ha hD
      (Γ.twoHoleGateFirst η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)
      (Γ.twoHoleGateRep_perm η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2) mV ψ sub
    let A := adm.choose
    let L := tagMaskedColumn ψ ((gate).restrictScalars ℝ)
    let Y := (principalSecondTag I ζ₀ C).comp T.toGraph.toContinuousLinearMap
    let κ := twoHoleKappa Z₀ d
    PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
      (F.lp 0 Fin.elim0) T mV b C Z₀ ζ₀ data →
    ∃ W : energyGraph 3 J, NestedRep (energyValue J W) data.value ∧
    ∃ q : Column 3 (Column 3 Q.Carrier), NestedRep q data.remainder ∧
    ∃ s : Column 3 T.Carrier, (∀ᵐ x ∂volume, ∀ θ : T.Carrier, inner ℝ (s x) θ =
        -inner ℝ (q x) (((energyTransverse (n := 3) I).comp T.toGraph.toContinuousLinearMap) θ)) ∧
    ∃ v : energyGraph (2*d+3) J,
      (∀ᵐ x ∂volume, x ∈ ball 0 b →
        energyTransverse J v x = cuspGauge κ x • normalizedRealMode d t (energyTransverse J W) x) ∧
      (∀ᵐ x ∂volume, x ∈ ball 0 b →
        energyValue J v x = cuspGauge κ x • normalizedRealMode d t (energyValue J W) x) ∧
      ∀ test : energyGraph (2*d+3) J, InteriorEnergyTest J (ball 0 b) test →
        let θ := transverseMask J A L adm.choose_spec.1 (transverseMask J A L adm.choose_spec.1 test)
        EnergyEquationAt J v θ
          (originalDriftForcing J κ (fun _ => 0) v + Y.compLpL 2 volume (energyTransverse J v))
          (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t s))) :=
by
  intro T I J mV data adm A L Y κ modes
  exact Γ.firstLift_field_principal hn F G hδ cut U η hη o ha hD ψ sub d t χ plateau modes

set_option cleanup.letToHave false in
attribute [local irreducible] energyGraph in
set_option backward.isDefEq.respectTransparency false in
include hδ in
/-- All degrees, in particular degree zero, start from the same physical
squared-test equation. The cost is still displayed in terms of the preceding
rows. No uniform bound on the field multiplication operator is used. -/
theorem firstLift_field_energy (ha : 0 < a) (hD : 1 ≤ D)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (rep : (fun z => Q.evaluation (U z)) =ᵐ[volP] (Γ.physicalFrozenModeData hn F G cut U).value)
    (cx : ∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1)
    {r : ℝ} (hr : 0 < r) (rb : r ≤ b)
    (small : ∀ x ∈ ball (0 : Phys) r, ‖greenProjection S x‖ ≤ (δ/2)/(l:ℝ))
    (cont : ContinuousOn (fun z : Phys × Phys => Γ.twoHoleBMultiplier hn gr c R (δ/2) z.1 z.2)
      (closedBall 0 r)) (ψ : Cutoff 3) (sub : tsupport ψ ⊆ ball 0 r)
    (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (plateau : ∀ X ∈ ball (0 : PartialWaveSpace d) b, ⇑χ =ᶠ[𝓝 X] fun _ => 1) :
    let T := F.varyingDomain ha hD
    let I := Q.evaluation.restrictScalars ℝ
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let mV := measurableSet_ball (x := (0 : Phys)) (ε := b)
    let adm := F.firstLift_supported_mul ha hD
      (Γ.twoHoleGateFirst η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)
      (Γ.twoHoleGateRep_perm η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2) mV ψ
      (sub.trans (ball_subset_ball rb))
    let A := adm.choose
    let L := tagMaskedColumn ψ ((gate).restrictScalars ℝ)
    let E := tagCutLoss ψ ((gate).restrictScalars ℝ)
      (spectatorIMSMap S (Γ.twoHoleGateFirst η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2))
    let Y := (principalSecondTag I ζ₀ C).comp T.toGraph.toContinuousLinearMap
    let κ := twoHoleKappa Z₀ d
    let data := Γ.physicalFrozenModeData hn F G cut U
    PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q)
      (F.lp 0 Fin.elim0) T mV b C Z₀ ζ₀ data →
    ∃ g : Column 3 (Column 3 H₀),
      (∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) r →
        g x y = -(Γ.twoHoleBMultiplier hn gr c R (δ/2) x y (Γ.twoHoleGaugedColumn hn c R ζ₀ (x,y)))) ∧
    ∃ W : energyGraph 3 J, NestedRep (energyValue J W) data.value ∧
    ∃ v : energyGraph (2*d+3) J,
      (∀ᵐ X ∂volume, X ∈ ball 0 b → energyTransverse J v X =
        cuspGauge κ X • normalizedRealMode d t (energyTransverse J W) X) ∧
      (∀ᵐ X ∂volume, X ∈ ball 0 b → energyValue J v X =
        cuspGauge κ X • normalizedRealMode d t (energyValue J W) X) ∧
      let P := originalDriftForcing J κ (fun _ => 0) v + Y.compLpL 2 volume (energyTransverse J v)
      let Rhs := P + cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t g))
      let mask := transverseMask (n := 2*d+3) J A L adm.choose_spec.1
      (∀ z : energyGraph (2*d+3) J, InteriorEnergyTest J (ball 0 r) z →
        inner ℝ v (mask (mask z)) = inner ℝ Rhs (energyValue J (mask (mask z)))) ∧
      ∀ θ : Cutoff (2*d+3), tsupport θ ⊆ ball 0 r → ∀ i : Fin (2*d+3),
      ∃ z : energyGraph (2*d+3) J, energyValue J z =
        cutColumn θ (L.compLpL 2 volume (energyGradient J i v)) ∧
        ‖z‖ ≤ Real.sqrt 2 * (‖cutColumn θ (L.compLpL 2 volume Rhs)‖ +
          ‖chartError J θ (mask v)‖) +
          (‖cutColumn (cutDeriv i θ) (E.compLpL 2 volume (energyValue J v))‖ +
            ‖cutColumn θ (E.compLpL 2 volume (energyGradient J i v))‖) +
          ‖cutEnergy J (cutDeriv i θ) (mask v)‖ := by
  intro T I J mV adm A L E Y κ data modes
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨g,hg,matchSource⟩ :=
    Γ.firstLift_field_source hn F G hδ cut U η hη o ha hD mat ba rep cx cy hr rb small cont ψ sub
  have rd := Γ.firstLift_principal_read hn F G hδ cut U η hη o ha hD ψ
    (sub.trans (ball_subset_ball rb)) d t χ plateau modes
  obtain ⟨W,hW,q,hq,s,hs,v,vt,vu,law⟩ := rd
  apply hne
  refine ⟨g,hg,W,hW,v,vt,vu,?_⟩
  intro P Rhs mask
  let dual := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t s))
  let src := cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t g))
  have inj : Function.Injective J := Γ.firstLift_field_injective F ha hD
  have signed := matchSource q hq s hs d t χ
  exact firstLift_energy_tail J inj A L E adm.choose_spec.1 adm.choose_spec.2.1
    adm.choose_spec.2.2.2 v P dual src (ball 0 r) (ball 0 b) (ball_subset_ball rb) law
    (fun x y => @inner ℝ _ (MeasureTheory.L2.innerProductSpace).toInner x y)
    (same_real_inner MeasureTheory.L2.innerProductSpace InnerProductSpace.complexToReal) signed
end

end ThermalCrystals.Ground.GroundCell
