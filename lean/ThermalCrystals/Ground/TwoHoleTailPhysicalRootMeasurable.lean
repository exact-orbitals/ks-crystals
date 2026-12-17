import ThermalCrystals.Ground.TwoHoleTailAssemblyGroundRead

/-! Apply the literal statement weight and depth mask to the
jointly measurable native angular tail. -/

noncomputable section

open MeasureTheory

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport ColumnEngine

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

theorem physical_root_measurable (hn : 2 ≤ M.q*l^3) (η : NeutralSmear) (c R : Phys)
    (Z ζ obs p q δ : ℝ) (i k : ℕ) :
    StronglyMeasurable (fun z : Phys × Phys =>
      Γ.twoHoleDepthSmoothMask c R δ i (Γ.twoHoleWeightMul η c R Z ζ obs p q
        (Γ.twoHoleGaugedAngularTail hn c R ζ k z))) := by
  exact (Γ.twoHoleDepthSmoothMask c R δ i).continuous.comp_stronglyMeasurable
    ((Γ.twoHoleWeightMul η c R Z ζ obs p q).continuous.comp_stronglyMeasurable
      (Γ.twoHoleGaugedAngularTail_stronglyMeasurable hn c R ζ k))

end ThermalCrystals.Ground.GroundCell
