import ThermalCrystals.Ground.TwoHoleTailPhysicalProjectedFamily
import ThermalCrystals.Ground.TwoHoleTailPhysicalJetRead

/-! One choice of localized first graphs gives the full-fibre
successor rows, the priced slots, and the local jet on any joint
representatives of these same slots. -/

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

def PhysicalJointFamily (G : AngularChartDomain F A H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (col : List ConormalGenerator → Lp F 2 μ) (j₀ m₀ : ℕ)
    (ev : V →L[ℂ] K) (r s ε price : ℝ) : Prop :=
  ∃ Z : List ConormalGenerator → Fin 3 → Lp F 2 μ,
    (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i, ∀ᵐ x ∂μ,
      (G.kinetic.compLp (Z σ i)) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col σ)) x)) ∧
    ∀ k ≤ m₀ + 1,
      let c := fun σ => physicalKineticWord G (J 0).value B k (col σ) (Z σ)
      (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ w : List (Fin 3), w.length ≤ 2 →
        PhysicalStatementSlot ev (c σ w) r s (angularExponent k ε) price) ∧
      (∀ (σ : List ConormalGenerator) (X : ConormalGenerator) (w : List (Fin 3)),
        σ.length < j₀ → w.length ≤ 2 →
        X.WeakDerivativeOn (ball (0:Phys) r \ {0}) (c σ w) (c (X :: σ) w)) ∧
      PhysicalJointJet c j₀ r s

theorem physical_joint_family (G : AngularChartDomain F A H 3)
    (J : ℕ → G.Mask) (χ : ℕ → ℝ → ℝ) (B : H →L[ℂ] H)
    (col : List ConormalGenerator → Lp F 2 μ) {j₀ m₀ : ℕ}
    {ev : V →L[ℂ] K} {r s ε price : ℝ}
    (projected : PhysicalProjectedFamily G J χ B col j₀ m₀ ev r s ε price)
    (localJet : ∀ Z : List ConormalGenerator → Fin 3 → Lp F 2 μ,
      (∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ i, ∀ᵐ x ∂μ,
        (G.kinetic.compLp (Z σ i)) x = χ 1 ‖x‖ • (J 1).value (((G.dy i).compLp (col σ)) x)) →
      ∀ k : ℕ, PhysicalJointJet (fun σ => physicalKineticWord G (J 0).value B k (col σ) (Z σ))
        j₀ r s) :
    PhysicalJointFamily G J χ B col j₀ m₀ ev r s ε price := by
  obtain ⟨Z, read, rows⟩ := projected
  refine ⟨Z, read, ?_⟩
  intro k hk c
  exact ⟨(rows k hk).1, (rows k hk).2, localJet Z read k⟩

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
