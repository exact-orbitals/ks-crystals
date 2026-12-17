import ThermalCrystals.Ground.PhysicalModeCuspSource
import ThermalCrystals.Ground.PhysicalModeRadialMultiplier

/-! # Evaluate a gauged mixed mode on the projected physical and transverse rows -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
attribute [local instance] InnerProductSpace.complexToReal

def GaugedProjectedMode (I : F →L[ℝ] H) (D : F → Prop) (d : ℕ) (Z b : ℝ) (χ : Cutoff (2*d+3))
    (reg : Column (2*d+3) H) (s : Column (2*d+3) F)
    (form : PartialWaveSpace d → F) (value : PartialWaveSpace d → H) : Prop :=
  let κ := Z/((d:ℝ)+1)
  ∃ v : energyGraph (2*d+3) I, (∀ᵐ x ∂volume, x∈ball 0 b → energyTransverse I v x=cuspGauge κ x • form x) ∧
    (∀ᵐ x ∂volume, x∈ball 0 b → energyValue I v x=cuspGauge κ x • value x) ∧
    ∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I (ball 0 b) θ → (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
      EnergyEquationAt I v θ (originalDriftForcing I κ (⇑(cuspSourceColumn κ χ reg)) v) (cuspSourceColumn κ χ s)

/-- Reuse the original mode representatives in both graph coordinates after the
local gauge. The only projected input is the original Cartesian test identity. -/
theorem gauge_projected_mode_rows (I : F →L[ℝ] H) (inj : Function.Injective I) (D : F → Prop)
    (d : ℕ) (Z b : ℝ) (χ : Cutoff (2*d+3)) (plateau : ∀ x∈ball (0:PartialWaveSpace d) b, ⇑χ=ᶠ[𝓝 x] fun _ => 1)
    (w : energyGraph (2*d+3) I) (form : PartialWaveSpace d → F) (value : PartialWaveSpace d → H)
    (t : ⇑(energyTransverse I w)=ᵐ[volume] form) (u : ⇑(energyValue I w)=ᵐ[volume] value)
    (reg total : PartialWaveSpace d → H) (s : PartialWaveSpace d → F)
    (hr : MemLp reg 2 volume) (ht : MemLp total 2 volume) (hs : MemLp s 2 volume)
    (split : total =ᵐ[volume] fun x => reg x+(Z/‖x‖) • energyValue I w x)
    (law : ∀ (φ : PartialWaveSpace d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 b → ∀ z, D z →
      inner ℝ (∫ x, φ x • energyTransverse I w x) z + (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient I i w)) (I z) =
        inner ℝ (∫ x, φ x • total x) (I z)+inner ℝ (∫ x, φ x • s x) z) :
    GaugedProjectedMode I D d Z b χ (jetColumn reg) (jetColumn s) form value := by
  have dec : ∀ᵐ x ∂volume, x∈ball (0:PartialWaveSpace d) b → total x=jetColumn reg x+(Z/‖x‖) • energyValue I w x := by
    filter_upwards [split,jetColumn_ae hr] with x e r
    exact fun _ => e.trans (congrArg (·+(Z/‖x‖) • energyValue I w x) r.symm)
  obtain ⟨v,vt,vu,_,eqn⟩ := lifted_cusp_of_projected_source d Z I inj D w (jetColumn reg) total s ht hs
    (ball 0 b) isOpen_ball χ plateau dec law
  refine ⟨v,?_,?_,eqn⟩
  · filter_upwards [vt,t] with x a h
    exact fun hx => (a hx).trans (congrArg (cuspGauge _ x • ·) h)
  · filter_upwards [vu,u] with x a h
    exact fun hx => (a hx).trans (congrArg (cuspGauge _ x • ·) h)

end ThermalCrystals.Ground.LiftRegularity
