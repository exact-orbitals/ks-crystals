import ThermalCrystals.Ground.FirstLiftFieldPrincipal
import ThermalCrystals.Ground.FirstLiftLocalSource
import ThermalCrystals.Ground.FirstLiftRemainderSlice
import ThermalCrystals.Ground.FirstLiftSignedProjection
import ThermalCrystals.Ground.PhysicalGroundFirstGainExteriorSource

/-! # A single ambient source on the actual first-lift field chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport LiftRegularity ColumnEngine TransverseDomain
attribute [local instance] InnerProductSpace.complexToReal
set_option linter.unusedSectionVars false

/-- The graph norm is inferred on abstract Hilbert spaces, then specialized. -/
private abbrev firstLiftGraphSpace {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (E : U →L[ℝ] V) :
    NormedSpace ℝ (energyGraph 3 E) := inferInstance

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
local instance firstLiftSourceGraph : NormedSpace ℝ (energyGraph 3 (Q.evaluation.restrictScalars ℝ)) :=
  firstLiftGraphSpace (Q.evaluation.restrictScalars ℝ)
local notation "Z₀" => twoHoleSiteCharge M l hl (greenProjection S c)
local notation "ζ₀" => twoHoleSiteCharge M l hl (greenProjection S R)
local notation "gate" => twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)

include hδ in
/-- One nested representative works for all degrees and harmonics. Its
signed mode gives exactly the physical dual pairing on squared field tests.
The closed ball for B can be smaller than the original form chart. -/
theorem firstLift_field_source (ha : 0 < a) (hD : 1 ≤ D)
    (mat : JointPotentialMatrix Q b) (ba : b ≤ a)
    (rep : (fun z => Q.evaluation (U z)) =ᵐ[volP] (Γ.physicalFrozenModeData hn F G cut U).value)
    (cx : ∀ x ∈ ball (0 : Phys) b, cut.χ (x+c) = 1)
    (cy : ∀ y ∈ ball (0 : Phys) b, cut.η (y+R) = 1)
    {r : ℝ} (hr : 0 < r) (rb : r ≤ b)
    (small : ∀ x ∈ ball (0 : Phys) r, ‖greenProjection S x‖ ≤ (δ/2)/(l:ℝ))
    (cont : ContinuousOn (fun z : Phys × Phys => Γ.twoHoleBMultiplier hn gr c R (δ/2) z.1 z.2)
      (closedBall 0 r)) (ψ : Cutoff 3) (sub : tsupport ψ ⊆ ball 0 r) :
    let T := F.varyingDomain ha hD
    let I := Q.evaluation.restrictScalars ℝ
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let pr := (energyTransverse (n := 3) I).comp T.toGraph.toContinuousLinearMap
    let mV := measurableSet_ball (x := (0 : Phys)) (ε := b)
    let adm := F.firstLift_supported_mul ha hD
      (Γ.twoHoleGateFirst η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)
      (Γ.twoHoleGateRep_perm η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2) mV ψ
      (sub.trans (ball_subset_ball rb))
    let A := adm.choose
    ∃ g : Column 3 (Column 3 H₀),
      (∀ᵐ x ∂volume, x ∈ ball (0 : Phys) r → ∀ᵐ y ∂volume, y ∈ ball (0 : Phys) r →
        g x y = -(Γ.twoHoleBMultiplier hn gr c R (δ/2) x y (Γ.twoHoleGaugedColumn hn c R ζ₀ (x,y)))) ∧
      ∀ q : Column 3 (Column 3 Q.Carrier), NestedRep q (Γ.physicalFrozenModeData hn F G cut U).remainder →
      ∀ s : Column 3 T.Carrier, (∀ᵐ x ∂volume, ∀ v, inner ℝ (s x) v = -inner ℝ (q x) (pr v)) →
      ∀ (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3)),
      let κ := twoHoleKappa Z₀ d
      ∀ᵐ X ∂volume, X ∈ ball (0 : PartialWaveSpace d) r → ∀ f : T.Carrier,
        inner ℝ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t s)) X) (A (A f)) =
        inner ℝ (cuspSourceColumn κ χ (jetColumn (normalizedRealMode d t g)) X) (J (A (A f))) := by
  intro T I J pr mV adm A
  have toB : ball (0 : Phys) r ⊆ ball 0 b := ball_subset_ball rb
  refine (Γ.firstLift_local_source hn gr c R ζ₀ δ cut hr
    (fun x hx => cx x (toB hx)) (fun y hy => cy y (toB hy)) cont).elim fun g src => ?_
  have base := Γ.firstLift_chart_base hn F G cut U rep cx cy
  refine ⟨g,src,?_⟩
  intro q row s dual d t χ κ
  let : InnerProductSpace ℝ (Column 3 H₀) := MeasureTheory.L2.innerProductSpace
  refine firstLift_project_signed J A s g (r := r) ?_ d t κ χ
  have row' : ∀ᵐ x ∂(volume : Measure Phys), ⇑(q x) =ᵐ[volume]
      fun y => (Γ.physicalFrozenModeData hn F G cut U).remainder (x,y) := row
  refine (((base.and row').and src).and dual).mono fun x h hx f => ?_
  have bx := h.1.1.1
  have qx := h.1.1.2
  have gx := h.1.2
  refine (h.2 _).trans ?_
  let v := pr (A (A f))
  have fixed := supportedCut_fixed_ambient Q.evaluation (physicalEvaluation_injective Q)
    (F.lp 0 Fin.elim0) T mV ψ ((gate).restrictScalars ℝ) _ adm
    ((Γ.twoHolePhysicalSmoothMask c R δ).restrictScalars ℝ)
    (Γ.firstLift_field_test_fixed (c := c) (R := R) η hη Z₀ ζ₀ o hδ) (A f)
  have van := supportedCut_form_row_zero Q.evaluation (physicalEvaluation_injective Q) mV
    (F.lp 0 Fin.elim0) T ψ ((gate).restrictScalars ℝ) _ adm (A f)
  refine Γ.firstLift_remainder_slice hn F G mat ba hδ x (mem_ball_zero_iff.mp (toB hx))
    (small x hx) (tsupport ψ) (sub.trans toB) (fun y => U (x,y))
    (fun y => Γ.twoHoleGaugedColumn hn c R ζ₀ (x,y)) (q x) v (g x) ?_ ?_ ?_ fixed ?_
  · exact (bx (toB hx)).mono fun y h hy => h (toB (sub hy))
  · exact qx.mono fun _ h _ => h
  · exact (gx hx).mono fun y h hy => h (sub hy)
  · exact van.mono fun _ h hy => h (image_eq_zero_of_notMem_tsupport hy)
end

end ThermalCrystals.Ground.GroundCell
