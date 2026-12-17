import ThermalCrystals.Ground.PhysicalGroundFirstGainSourceGauge
import ThermalCrystals.Ground.PhysicalFrozenCuspModes
import ThermalCrystals.Ground.LiftAdmissibleFirstGain
import ThermalCrystals.Ground.PhysicalVaryingTagCutGround

/-! # Local identification of the source tested by the physical transverse cutoff -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine GroundCell TransverseDomain
open private same_real_inner from ThermalCrystals.Ground.PhysicalFrozenToMode
variable {Q H U : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
attribute [local instance] InnerProductSpace.complexToReal
variable (E : Q →L[ℂ] H) (inj : Function.Injective E) {V : Set Phys} (mV : MeasurableSet V)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) (T : SecondTagDomainAt (E.restrictScalars ℝ) B)
    (χ : Cutoff 3) (K : H →L[ℝ] H) (L : H →L[ℝ] U) (h : SupportedTagCutEstimate E inj mV B T χ K L)
local notation "I" => E.restrictScalars ℝ
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) T.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) T.toGraph.toContinuousLinearMap
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2600000
attribute [local irreducible] energyGraph graph supported

include inj in
omit [CompleteSpace Q] in
private theorem form_row_zero {v₀ : Column 3 Q} {u : Column 3 H}
    (eq : (E.restrictScalars ℝ).compLpL 2 volume v₀=tagMaskedColumn χ K u) :
    ∀ᵐ y ∂volume, χ y=0 → v₀ y=0 := by
  have link := (E.restrictScalars ℝ).coeFn_compLpL v₀
  rw [eq] at link
  filter_upwards [link,tagMaskedColumn_ae χ K u] with y hy m zero
  apply inj
  rw [map_zero]
  exact hy.symm.trans (m.trans (by rw [zero,zero_smul]))

/-- A once-masked form row vanishes wherever the transverse cutoff vanishes. -/
theorem supportedCut_form_row_zero (v : T.Carrier) :
    ∀ᵐ y ∂volume, χ y=0 → pr (h.choose v) y=0 := by
  have eq : J (h.choose v)=tagMaskedColumn χ K (J v) :=
    congrArg (fun L : T.Carrier →L[ℝ] Column 3 H => L v) h.choose_spec.1
  exact form_row_zero E inj χ K (v₀:=pr (h.choose v)) eq

section
variable [TopologicalSpace.SeparableSpace H]

end
end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine LiftRegularity TransverseDomain PhysicalBoundary
attribute [local instance] InnerProductSpace.complexToReal
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {Kj : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
    (F : PhysicalSecondTagFields Q a D Kj) (ha : 0<a) (hD : 1≤D)
local notation "S" => Λ.supercell l hl
local notation "V" b => (measurableSet_ball (x:=(0:Phys)) (ε:=b))
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

end ThermalCrystals.Ground.GroundCell
