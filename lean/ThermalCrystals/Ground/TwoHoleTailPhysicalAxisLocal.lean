import ThermalCrystals.Ground.TwoHoleTailPhysicalLocalGraph
import ThermalCrystals.Ground.TwoHoleTailPhysicalGatedCut

/-! Extract one localized graph column from the finite first family.
The base stage has zero weight exponent, so one regularizer suffices.
The output can be used before choosing the second axis or its stage. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {F Q K : Type} [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

local notation "H" => Lp K 2 μ

def PhysicalAxisBase (G : AngularChartDomain F Q H 3) (W : G.Mask)
    (ψ : ℝ → ℝ) (U : Lp F 2 μ) (S : ℕ → F →L[ℂ] F) (step : ℕ → ℝ) (E₁ : ℝ) : Prop :=
  ∀ m, PhysicalRootSection G W ψ ((step m)⁻¹ • ((S m).compLp U - U)) 0 0 1 E₁

theorem physical_axis_local_graph [TopologicalSpace.SeparableSpace F]
    (G : AngularChartDomain F Q H 3) (W : G.Mask) (ψ : ℝ → ℝ)
    (norming : ∀ f, ‖f‖^2 = ‖G.spectator f‖^2 + ∑ i, ‖G.dy i f‖^2)
    (mem : MemLp (fun x : Phys => ψ ‖x‖) ⊤ μ) (meas : Measurable ψ)
    (unit : ∀ r, |ψ r| ≤ 1) (U : Lp F 2 μ) (i : Fin 3) (step : ℕ → ℝ)
    (S : ℕ → F →L[ℂ] F) (T : ℕ → H →L[ℂ] H)
    (image : ∀ m f, G.kinetic (S m f) = T m (G.kinetic f))
    (first : ∀ m u, W.value (physicalCutOp (T m) (step m) u) = W.value (yQuot i (step m) u))
    {E₁ : ℝ} (base : PhysicalAxisBase G W ψ U S step E₁)
    (weak : WeakTo (fun m => (yQuot i (step m)).compLp (G.kinetic.compLp U))
      ((G.dy i).compLp U)) :
    ∃ Z : Lp F 2 μ, ‖Z‖^2 ≤ E₁ ∧
      ∀ᵐ x ∂μ, (G.kinetic.compLp Z) x = ψ ‖x‖ • W.value (((G.dy i).compLp U) x) := by
  let q := fun m => (step m)⁻¹ • ((S m).compLp U - U)
  let v := G.kinetic.compLp U
  refine physical_local_first_graph G W ψ norming mem meas unit (E := E₁) zero_lt_one
    q base _ _ weak ?_
  intro m
  have eq : G.kinetic.compLp (q m) = (physicalCutOp (T m) (step m)).compLp v :=
    physical_kinetic_cut_read G.kinetic (S m) (T m) (image m) U (step m)
  filter_upwards [G.kinetic.coeFn_compLp (q m), (physicalCutOp (T m) (step m)).coeFn_compLp v,
    (yQuot i (step m)).coeFn_compLp v] with x he hc hp
  have read : G.kinetic (q m x) = physicalCutOp (T m) (step m) (v x) := by
    rw [eq] at he
    exact he.symm.trans hc
  change W.value (G.kinetic (q m x)) = W.value (((yQuot i (step m)).compLp v) x)
  rw [read, hp, first]

end ThermalCrystals.Ground.ColumnEngine
