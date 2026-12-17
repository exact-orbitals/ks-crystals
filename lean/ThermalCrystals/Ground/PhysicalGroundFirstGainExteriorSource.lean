import ThermalCrystals.Ground.PhysicalGroundFirstGainSource
import ThermalCrystals.Ground.PhysicalConormalRemainderMaskedTest

/-! # The exterior-cropped ground source on the actual physical mixed-energy test -/

noncomputable section
open Set MeasureTheory Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity GroundCell ColumnEngine TransverseDomain PhysicalBoundary GateKinetic
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000

section
variable {Q H U : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable (E : Q →L[ℂ] H) (inj : Function.Injective E)
    (B : Lp (Q →L[ℝ] Q) ⊤ (volume : Measure Phys)) (T : SecondTagDomainAt (E.restrictScalars ℝ) B)
    {V : Set Phys} (mV : MeasurableSet V) (χ : Cutoff 3) (K : H →L[ℝ] H) (L : H →L[ℝ] U)
    (supp : SupportedTagCutEstimate E inj mV B T χ K L)
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) (E.restrictScalars ℝ)) T.toGraph.toContinuousLinearMap
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) (E.restrictScalars ℝ)) T.toGraph.toContinuousLinearMap

/-- Every genuine test is fixed in the kinetic Hilbert space by an outer
operator fixing the inner mask, including its scalar transverse cutoff. -/
theorem supportedCut_fixed_ambient (outer : H →L[ℝ] H) (fixed : ∀ s : ℝ, ∀ w, outer (s • K w)=s • K w)
    (v : T.Carrier) : ∀ᵐ y ∂volume, outer (E ((pr (supp.choose v)) y))=E ((pr (supp.choose v)) y) := by
  have eq : J (supp.choose v)=tagMaskedColumn χ K (J v) :=
    congrArg (fun l : T.Carrier →L[ℝ] Column 3 H => l v) supp.choose_spec.1
  have link := (E.restrictScalars ℝ).coeFn_compLpL (pr (supp.choose v))
  change ⇑(J (supp.choose v)) =ᵐ[volume] _ at link
  rw [eq] at link
  filter_upwards [link,tagMaskedColumn_ae χ K (J v)] with y left right
  have point : E ((pr (supp.choose v)) y) = χ y • K (J v y) := left.symm.trans right
  rw [point]
  exact fixed _ _

end

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a b D : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C} {K : ℕ → ℝ}
local notation "S" => Λ.supercell l hl
local notation "mV" b => (measurableSet_ball (x:=(0:Phys)) (ε:=b))

end GroundCell
end ThermalCrystals.Ground
