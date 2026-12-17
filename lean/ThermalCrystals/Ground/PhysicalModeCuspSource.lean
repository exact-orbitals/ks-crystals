import ThermalCrystals.Ground.PhysicalLiftedCuspEquation
import ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation

/-! # Remove the identified first-site pole from the projected physical source -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private readKinetic from ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation
open private test_agree test_smul_int from ThermalCrystals.Ground.PhysicalLiftedCuspSourceTest

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
attribute [local instance] InnerProductSpace.complexToReal

set_option maxHeartbeats 1800000 in
/-- The physical Cartesian test law includes the pole in the ambient source.
An identification on the chart alone suffices to remove it and pass to all
supported mixed tests, retaining the given spectator source and graph. -/
theorem lifted_cusp_of_projected_source (d : ℕ) (Z : ℝ) (I : F →L[ℝ] H) (inj : Function.Injective I)
    (D : F → Prop) (w : energyGraph (2*d+3) I) (G : Column (2*d+3) H)
    (total : PartialWaveSpace d → H) (spectator : PartialWaveSpace d → F)
    (ht : MemLp total 2 volume) (hs : MemLp spectator 2 volume)
    (U : Set (PartialWaveSpace d)) (hU : IsOpen U) (χ : Cutoff (2*d+3))
    (plateau : ∀ x∈U, ⇑χ=ᶠ[𝓝 x] fun _ => 1)
    (split : ∀ᵐ x ∂volume, x∈U → total x=G x+(Z/‖x‖) • energyValue I w x)
    (base : ∀ (φ : PartialWaveSpace d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U →
      ∀ z, D z → inner ℝ (∫ x, φ x • energyTransverse I w x) z +
        (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => energyGradient I i w)) (I z) =
        inner ℝ (∫ x, φ x • total x) (I z)+inner ℝ (∫ x, φ x • spectator x) z) :
    let κ := Z/((d:ℝ)+1)
    ∃ v : energyGraph (2*d+3) I, (∀ᵐ x ∂volume, x∈U → energyTransverse I v x=cuspGauge κ x • energyTransverse I w x) ∧
      (∀ᵐ x ∂volume, x∈U → energyValue I v x=cuspGauge κ x • energyValue I w x) ∧
      (∀ i, ∀ᵐ x ∂volume, x∈U → energyGradient I i v x =
        (κ*cuspDirection i x) • (cuspGauge κ x • energyValue I w x)+cuspGauge κ x • energyGradient I i w x) ∧
      ∀ θ : energyGraph (2*d+3) I, InteriorEnergyTest I U θ → (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
        EnergyEquationAt I v θ (originalDriftForcing I κ (⇑(cuspSourceColumn κ χ G)) v)
          (cuspSourceColumn κ χ (jetColumn spectator)) := by
  apply lifted_cusp_energy_equation d Z I inj D w G (jetColumn spectator) U hU χ plateau
  intro φ s c sub z hz
  have reg := test_smul_int (Lp.memLp G) s.continuous c
  have full := test_smul_int ht s.continuous c
  have diff : (∫ x, φ x • ((Z/‖x‖) • energyValue I w x)) =
      (∫ x, φ x • total x) - ∫ x, φ x • G x := by
    calc
      _ = ∫ x, φ x • (total x-G x) := test_agree sub (split.mono (fun x h hx => by rw [h hx]; abel))
      _ = _ := by simp_rw [smul_sub]; exact integral_sub full reg
  have sp : (∫ x, φ x • jetColumn spectator x) = ∫ x, φ x • spectator x :=
    integral_congr_ae ((jetColumn_ae hs).mono (fun x hx => congrArg (φ x • ·) hx))
  have eqn := base φ s c sub z hz
  rw [readKinetic φ s c (fun i => energyGradient I i w) (I z),←sum_inner] at eqn
  rw [sp,diff,inner_sub_left]
  linarith only [eqn]

end ThermalCrystals.Ground.LiftRegularity
