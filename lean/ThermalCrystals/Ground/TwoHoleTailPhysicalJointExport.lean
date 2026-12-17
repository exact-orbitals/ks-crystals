import ThermalCrystals.Ground.TwoHoleTailPhysicalJointFamily
import ThermalCrystals.Ground.TwoHoleTailPhysicalJointSlots

/-! The kinetic column supplied to the projected consumer is the
actual gated tail of each slot. Choose the localized graph family
before the angular order, then use the very same slots at that order. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

local notation "μ" => (volume : Measure Phys)

variable {K F A V : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup F] [ipF : InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "H" => Lp K 2 μ

theorem physical_joint_export (G : AngularChartDomain F A H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (col : List ConormalGenerator → Lp F 2 μ) {j₀ m₀ : ℕ}
    (ev : V →L[ℂ] K) (root : ℕ → Phys × Phys → K) {r s ε price cap : ℝ}
    (le : price ≤ cap) (sm : ∀ k, StronglyMeasurable (root k))
    (base : ∀ k : ℕ, ∀ᵐ x ∂μ, x ∈ ball (0:Phys) r → ∀ᵐ y ∂μ, y ∈ ball (0:Phys) s →
      (J 0).value.compLp (angularTail k (G.kinetic.compLp (col []))) x y = root k (x,y))
    (paid : PhysicalJointFamily G J χ B col j₀ m₀ ev r s ε price) :
    ∀ k ≤ m₀ + 1, ∃ c : List ConormalGenerator → List (Fin 3) → Lp H 2 μ,
      PhysicalJointSlots ev (root k) c j₀ r s (angularExponent k ε) cap := by
  obtain ⟨Z, _, fields⟩ := paid
  intro k hk
  let c := fun σ => physicalKineticWord G (J 0).value B k (col σ) (Z σ)
  obtain ⟨slots, rows, jet⟩ := fields k hk
  exact ⟨c, physical_joint_slots ev (root k) c le (sm k) (base k) slots rows jet⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
