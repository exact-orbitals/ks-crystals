import ThermalCrystals.Ground.PhysicalModeCuspSource
import ThermalCrystals.Ground.PhysicalParentPoleTensor

/-! # Remove the pole on the three-dimensional tag before projection

The dimension-three instance of the mixed cusp equation applies to
all tensor tests. No spherical average is taken. In particular the
gauge is independent of the angular degree later selected.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
open private expCut_mem from ThermalCrystals.Ground.PhysicalLiftedCuspGraph
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]

private theorem empty_cusp (Z : ℝ) (χ : Cutoff 3) :
    cuspSourceColumn Z χ (jetColumn (⇑(0 : Column 3 F))) = 0 := by
  have e (q : Column 3 F) : jetColumn (⇑q) = q := by simp [jetColumn,Lp.memLp]
  rw [e]
  apply Lp.ext
  filter_upwards [(expCut_mem Z χ (0 : Column 3 F)).coeFn_toLp,
    cutColumn_ae χ (0 : Column 3 F), Lp.coeFn_zero F 2 volume] with x h t z
  exact h.trans (by simp only [t,z,Pi.zero_apply,smul_zero])

/-- The entire physical column has the signed drift equation on the
same admissible tests. In this application zero is the dimension
parameter in 2d+3. The input column can have every angular degree. -/
theorem oneHole_tag_cusp_equation (I : F →L[ℝ] H) (inj : Function.Injective I)
    (D : F → Prop) (Z R : ℝ) (χ : Cutoff 3)
    (plateau : ∀ x ∈ ball (0 : Phys) R, ⇑χ =ᶠ[𝓝 x] fun _ => 1)
    (u : Column 3 F) (du : Fin 3 → Column 3 H) (A : Column 3 H)
    (weak : HasHilbertWeakGradientN (I.compLpL 2 volume u) (fun i => du i))
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ a, D a → inner ℝ (∫ x, φ x • u x) a +
        (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => du i)) (I a) =
        inner ℝ (∫ x, φ x • (parentPrimaryPole Z (I.compLpL 2 volume u) + A) x) (I a)) :
    ∃ v : energyGraph 3 I,
      (∀ᵐ x ∂volume, x ∈ ball 0 R →
        energyValue I v x = cuspGauge Z x • (I.compLpL 2 volume u) x) ∧
      ∀ θ : energyGraph 3 I, InteriorEnergyTest I (ball 0 R) θ →
        (∀ᵐ x ∂volume, D (energyTransverse I θ x)) →
        EnergyEquationAt I v θ (originalDriftForcing I Z (⇑(cuspSourceColumn Z χ A)) v) 0 := by
  let w := energyOf I u du weak
  let P := I.compLpL 2 volume u
  let G := parentPrimaryPole Z P + A
  have read (i : Fin 3) : energyGradient I i w = du i := gradient_rowsOf _ _ _
  have split : ∀ᵐ x ∂volume, x ∈ ball (0 : Phys) R →
      G x = A x + (Z / ‖x‖) • energyValue I w x := by
    filter_upwards [Lp.coeFn_add (parentPrimaryPole Z P) A,parentPrimaryPole_ae Z P du weak]
      with x add pole hx
    change (parentPrimaryPole Z P + A : Column 3 H) x = A x + (Z / ‖x‖) • P x
    rw [add,Pi.add_apply,pole,div_eq_mul_inv,mul_smul,add_comm]
  have base := lifted_cusp_of_projected_source 0 Z I inj D w A (⇑G) (⇑(0 : Column 3 F))
    (Lp.memLp G) (Lp.memLp (0 : Column 3 F)) (ball 0 R) isOpen_ball χ plateau split
  have result := base (by
    intro φ sm cp sub a ha
    have zero : (∫ x, φ x • (0 : Column 3 F) x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero F 2 volume] with x h
      simp [h]
    simp only [read,zero,inner_zero_left,add_zero]
    exact law φ sm cp sub a ha)
  obtain ⟨v,_,val,_,eq⟩ := result
  have rate : Z / (((0 : ℕ) : ℝ) + 1) = Z := by simp
  simp only [rate] at val eq
  refine ⟨v,val,fun θ hθ hz => ?_⟩
  have test := eq θ hθ hz
  rwa [empty_cusp] at test

end ThermalCrystals.Ground.LiftRegularity
