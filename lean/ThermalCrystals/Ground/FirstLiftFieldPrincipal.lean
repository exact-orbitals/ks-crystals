import ThermalCrystals.Ground.FirstLiftFieldMask
import ThermalCrystals.Ground.PhysicalPrincipalInnerMode

/-! # The principal equation on the squared first-lift field gate -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport LiftRegularity ColumnEngine TransverseDomain
attribute [local instance] InnerProductSpace.complexToReal
set_option linter.unusedSectionVars false

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "H₀" => ColumnSpace' S (N-2)
local notation "volP" => (volume : Measure (Phys × Phys))

section
variable (Γ : GroundCell M l hl) (hn : 2 ≤ (M.q*l^3)) {c R : Phys} {δ C a b D : ℝ} {K : ℕ → ℝ}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {hN : (M.q*l^3) = (M.q*l^3)-2+2}
    {Q : Γ.NormingExteriorForm hN gr (greenProjection (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) R) (δ/(l:ℝ)) C}
    (F : PhysicalSecondTagFields Q a D K) (G : FullSpectatorFields Q b K)
    (hδ : 0 < δ) (cut : FieldTagCutoffs (Λ.supercell l hl)) (U : Lp Q.Carrier 2 volP)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (o : ℝ)
local notation "Z₀" => twoHoleSiteCharge M l hl (greenProjection S c)
local notation "ζ₀" => twoHoleSiteCharge M l hl (greenProjection S R)
local notation "gate" => twoHoleColumnMult S (Γ.twoHoleGateRep η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)

include hδ in
/-- The spectator commutator vanishes after one application of the actual
field gate, before any Cartesian derivatives of the mode equation. -/
theorem firstLift_field_commutator (u : Column 3 (Column 3 H₀))
    (rep : NestedRep u (Γ.physicalFrozenModeData hn F G cut U).commutator)
    (d : ℕ) (t : Fin (2*d+1)) (κ : ℝ) (χ : Cutoff (2*d+3)) (ψ : Cutoff 3) :
    AnnihilatesGaugedMode (tagMaskedColumn ψ ((gate).restrictScalars ℝ)) d t κ χ u := by
  have ld : 0 < δ/(l:ℝ) := div_pos hδ (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl))
  apply gauged_commutator_cut
  apply normalized_commutator_cut
  apply nested_commutator_tag_cut ψ _ u rep
  intro z
  exact Γ.firstLift_field_gate_zero η hη c R Z₀ ζ₀ o δ _
    (Γ.twoColumn_commutator_inner_mask hn F G ld cut U z)

include hδ in
/-- The source in this identity is still the signed form remainder.
The mask used twice on the test is exactly the operator of the IMS estimate. -/
theorem firstLift_field_principal (ha : 0 < a) (hD : 1 ≤ D)
    (ψ : Cutoff 3) (sub : tsupport ψ ⊆ ball 0 b)
    (d : ℕ) (t : Fin (2*d+1)) (χ : Cutoff (2*d+3))
    (plateau : ∀ x ∈ ball (0 : PartialWaveSpace d) b, ⇑χ =ᶠ[𝓝 x] fun _ => 1) :
    let B := F.lp 0 Fin.elim0
    let T := F.varyingDomain ha hD
    let mV := measurableSet_ball (x := (0 : Phys)) (ε := b)
    let data := Γ.physicalFrozenModeData hn F G cut U
    let adm := F.firstLift_supported_mul ha hD
      (Γ.twoHoleGateFirst η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2)
      (Γ.twoHoleGateRep_perm η hη c R Z₀ ζ₀ (o+ρ) 1 0 δ 2) mV ψ sub
    PrincipalGaugedFrozenModes Q.evaluation (physicalEvaluation_injective Q) B T mV b C Z₀ ζ₀ data →
      PrincipalModeAtFixedCut Q.evaluation B T b C Z₀ ζ₀ data d t χ adm.choose
        (tagMaskedColumn ψ ((gate).restrictScalars ℝ)) adm.choose_spec.1 := by
  intro B T mV data adm modes
  have range z := adm.choose_spec.2.2.1 (adm.choose z)
  apply PrincipalModeAtFixedCut.of_chart Q.evaluation (physicalEvaluation_injective Q) B T mV data d t χ _
    modes plateau _ adm.choose adm.choose_spec.1 adm.choose_spec.2.1 range
  exact fun k hk => Γ.firstLift_field_commutator hn F G hδ cut U η hη o k hk d t
    (Z₀/((d:ℝ)+1)) χ ψ
end

end ThermalCrystals.Ground.GroundCell
