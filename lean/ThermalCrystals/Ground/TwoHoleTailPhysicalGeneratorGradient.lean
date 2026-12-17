import ThermalCrystals.Ground.GenericAngularGradientProjection
import ThermalCrystals.Ground.GenericConormalTraceSphere

/-! Normalize every conormal derivative by the radius before
projecting the gradient. The factor relating the generator to the
normalized field is the same for dilation and for all rotations. -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def physicalGeneratorGradient (g : Fin 3 → Lp H 2 μ) : ConormalGenerator → Lp H 2 μ
  | .dilation => radialGradLp g
  | .rotation j => rotationGradLp g j

private theorem rotation_read (j : Fin 3) (g : Fin 3 → Phys → H) (x : Phys) :
    (ConormalGenerator.rotation j).ofGradient g x = ‖x‖ • rotationGradientField g j x := by
  by_cases hx : x = 0
  · subst x
    simp [ConormalGenerator.ofGradient]
  have cancel (i : Fin 3) : ‖x‖ * (x i / ‖x‖) = x i := by field_simp
  fin_cases j <;> simp [ConormalGenerator.ofGradient, ConormalGenerator.coeff,
    rotationGradientField, angPairA, angPairB, Fin.sum_univ_three, smul_smul,
    cancel, EuclideanSpace.proj, sub_eq_add_neg, add_comm]

theorem physical_generator_gradient_read (X : ConormalGenerator) (g : Fin 3 → Lp H 2 μ) :
    ∀ᵐ x ∂μ, X.ofGradient (fun i => ⇑(g i)) x = ‖x‖ • physicalGeneratorGradient g X x := by
  cases X with
  | dilation =>
    have read : ⇑(radialGradLp g) =ᵐ[μ] radialGradientField (fun i => ⇑(g i)) :=
      (radialGradientField_memLp (fun i => Lp.memLp (g i))).coeFn_toLp
    filter_upwards [read] with x hx
    rw [ConormalGenerator.dilation_eq_radial, physicalGeneratorGradient, hx]
  | rotation j =>
    have read : ⇑(rotationGradLp g j) =ᵐ[μ] rotationGradientField (fun i => ⇑(g i)) j :=
      (rotationGradientField_memLp (fun i => Lp.memLp (g i)) j).coeFn_toLp
    filter_upwards [read] with x hx
    rw [rotation_read, physicalGeneratorGradient, hx]

theorem physical_generator_gradient_tail [TopologicalSpace.SeparableSpace H]
    (X : ConormalGenerator) (k : ℕ) (u : Lp H 2 μ) (g h : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient u (fun i => ⇑(g i)))
    (tail : HasHilbertWeakGradient (angularTail k u) (fun i => ⇑(h i))) :
    physicalGeneratorGradient h X = angularTail k (physicalGeneratorGradient g X) := by
  have comm := gradient_angularTail k u g h weak tail
  cases X with
  | dilation => exact comm.1
  | rotation j => exact comm.2 j

end ThermalCrystals.Ground.ColumnEngine
