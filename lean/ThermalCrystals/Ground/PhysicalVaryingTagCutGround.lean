import ThermalCrystals.Ground.PhysicalVaryingTagCutIMS
import ThermalCrystals.Ground.PhysicalFrozenToMode

/-! # A supported two-tag IMS localization on the original frozen form -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
open ColumnEngine TransverseDomain LiftRegularity PhysicalBoundary GateKinetic GroundCell

section
variable {Q H Y : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
attribute [local instance] InnerProductSpace.complexToReal
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) {V : Set Phys} (mV : MeasurableSet V)
variable (B : Lp (Q →L[ℝ] Q) ⊤ (volume : Measure Phys)) (T : SecondTagDomainAt (E.restrictScalars ℝ) B)

/-- All data used for the cut mixed-energy test, including physical support
of its form value and the exact error operator on the ambient y-column. -/
def SupportedTagCutEstimate (χ : Cutoff 3) (K : H →L[ℝ] H) (loss : H →L[ℝ] Y) : Prop :=
  let J := (energyValue (n:=3) (E.restrictScalars ℝ)).comp T.toGraph.toContinuousLinearMap
  let M := tagMaskedColumn χ K
  ∃ A : T.Carrier →L[ℝ] T.Carrier, J.comp A=M.comp J ∧ M.toLinearMap.IsSymmetric ∧
    (∀ v, A v∈Set.range (supportedToVarying E inj mV B T)) ∧
    ∀ v, ‖A v‖^2 ≤ inner ℝ v (A (A v))+‖tagCutLoss χ K loss (J v)‖^2

private theorem supportedTagCut_of_ims (χ : Cutoff 3) (hs : tsupport χ ⊆ V)
    (P : Q →L[ℝ] Q) (K : H →L[ℝ] H) (loss : H →L[ℝ] Y)
    (compat : (E.restrictScalars ℝ).comp P=K.comp (E.restrictScalars ℝ)) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ᵐ y ∂volume, ∀ z : Q, inner ℝ (B y (P z)) (P z) ≤ inner ℝ (B y z) (P (P z))+‖loss (E z)‖^2) :
    SupportedTagCutEstimate E inj mV B T χ K loss := by
  let I := E.restrictScalars ℝ
  let A := varyingTagCut I inj χ P K compat T
  refine ⟨A,varyingTagCut_compatible I inj χ P K compat T,?_,
    varyingTagCut_mem_supported E inj mV B T χ hs P K compat,
    varyingTagCut_ims I inj χ P K loss compat sym B T ims⟩
  intro f g
  let native : InnerProductSpace ℝ (Column 3 H) := MeasureTheory.L2.innerProductSpace
  let real : InnerProductSpace ℝ (Column 3 H) := InnerProductSpace.complexToReal
  have same (u v : Column 3 H) := same_real_inner real native u v
  exact (same _ _).trans (((tagCut_mask_symmetric χ K sym) f g).trans (same _ _).symm)

end

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
local notation "S" => Λ.supercell l hl
local notation "H" => ColumnSpace' S n
local notation "I" => Q.evaluation.restrictScalars ℝ
attribute [local instance] InnerProductSpace.complexToReal

end GroundCell
end ThermalCrystals.Ground
