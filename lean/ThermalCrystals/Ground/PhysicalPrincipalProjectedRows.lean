import ThermalCrystals.Ground.PhysicalCuspProjectedRows
import ThermalCrystals.Ground.PhysicalPrincipalInterior

/-! # The principal-split equation of a gauged projected physical row -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] InnerProductSpace.complexToReal
set_option maxHeartbeats 1100000

/-- The normed form and evaluation representatives with the ordinary y drift
kept in the explicit bounded transverse operator on the left column. -/
def PrincipalGaugedProjectedMode (I Y : F →L[ℝ] H) (D : F → Prop) (d : ℕ) (Z b : ℝ) (χ : Cutoff (2*d+3))
    (comm reg : Column (2*d+3) H) (s : Column (2*d+3) F) (form : PartialWaveSpace d → F) (value : PartialWaveSpace d → H) : Prop :=
  let κ := Z/((d:ℝ)+1)
  let k := cuspSourceColumn κ χ comm
  ∃ v : energyGraph (2*d+3) I, (∀ᵐ x ∂volume, x∈ball 0 b → energyTransverse I v x=cuspGauge κ x • form x) ∧
    (∀ᵐ x ∂volume, x∈ball 0 b → energyValue I v x=cuspGauge κ x • value x) ∧
    (∀ᵐ x ∂volume, x∈ball 0 b → cuspSourceColumn κ χ reg x=k x+Y (energyTransverse I v x)) ∧
    ∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I (ball 0 b) θ → (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
      EnergyEquationAt I v θ (originalDriftForcing I κ (⇑k) v+Y.compLpL 2 volume (energyTransverse I v)) (cuspSourceColumn κ χ s)

theorem GaugedProjectedMode.split_principal (I Y : F →L[ℝ] H) (D : F → Prop) (d : ℕ) (Z b : ℝ) (χ : Cutoff (2*d+3))
    (plateau : ∀ x∈ball (0:PartialWaveSpace d) b, ⇑χ=ᶠ[𝓝 x] fun _ => 1)
    (comm reg : Column (2*d+3) H) (s : Column (2*d+3) F) (form : PartialWaveSpace d → F) (value : PartialWaveSpace d → H)
    (split : ∀ᵐ x ∂volume, reg x=comm x+Y (form x)) (law : GaugedProjectedMode I D d Z b χ reg s form value) :
    PrincipalGaugedProjectedMode I Y D d Z b χ comm reg s form value := by
  obtain ⟨v,t,u,eqn⟩ := law
  let κ := Z/((d:ℝ)+1)
  let k := cuspSourceColumn κ χ comm
  have c := cuspSourceColumn_plateau κ χ comm (ball 0 b) plateau
  have r := cuspSourceColumn_plateau κ χ reg (ball 0 b) plateau
  have h : ∀ᵐ x ∂volume, x∈ball 0 b → cuspSourceColumn κ χ reg x=k x+Y (energyTransverse I v x) := by
    filter_upwards [t,c,r,split] with x tr cx rx sp
    intro hx
    change _=cuspSourceColumn κ χ comm x+Y _
    rw [rx hx,cx hx,tr hx,sp,smul_add,map_smul]
  exact ⟨v,t,u,h,fun θ hi hd => EnergyEquationAt.split_principal I Y κ v θ _ k _ _ hi h (eqn θ hi hd)⟩
end ThermalCrystals.Ground.LiftRegularity
