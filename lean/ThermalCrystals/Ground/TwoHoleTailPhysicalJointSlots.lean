import ThermalCrystals.Ground.TwoHoleTailPhysicalOutputSlot
import ThermalCrystals.Ground.TwoHoleTailPhysicalJetRead
import ThermalCrystals.Ground.TwoHoleTailAssemblyGroundRead

/-! The two witnesses of each physical slot are chosen once. The
full-fibre read of that choice gives both the jet and the product
root. It leaves the statement evaluation and every payment intact. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]

def PhysicalJointSlots (evaluation : Q →L[ℂ] K) (root : Phys × Phys → K)
    (c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 μ) 2 μ)
    (j₀ : ℕ) (r s a price : ℝ) : Prop :=
  ∃ (u : List ConormalGenerator → List (Fin 3) → Phys × Phys → K)
    (v : List ConormalGenerator → List (Fin 3) → Phys × Phys → Q),
    (∀ᵐ z ∂ν, z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → u [] [] z = root z) ∧
    (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
      MemLp (u σ w) 2 ν ∧ MemLp (v σ w) 2 ν) ∧
    (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
      ∀ᵐ x ∂μ, (fun y => c σ w x y) =ᵐ[μ] fun y => u σ w (x,y)) ∧
    (∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 →
      ∀ᵐ z ∂ν, z.1 ∈ ball 0 r → z.2 ∈ ball 0 s → evaluation (v σ w z) = u σ w z) ∧
    (∀ (σ : List ConormalGenerator) (V : ConormalGenerator) (w : List (Fin 3)), σ.length < j₀ → w.length ≤ 2 →
      V.WeakDerivativeOn (ball (0 : Phys) r \ {0}) (c σ w) (c (V :: σ) w)) ∧
    (∀ (σ : List ConormalGenerator), σ.length ≤ j₀ → ∀ᵐ x ∂((volume : Measure Phys).restrict (ball 0 r)),
      IsHilbertSobolevJetOn (ball (0 : Phys) s) 2 (fun w y => u σ w (x,y))) ∧
    ∀ (σ : List ConormalGenerator) (w : List (Fin 3)), σ.length ≤ j₀ → w.length ≤ 2 → ∀ n : ℕ,
      (∫⁻ z in ball (0 : Phys) r ×ˢ ball (0 : Phys) s,
        ENNReal.ofReal ((angularWeight a (1 / ((n : ℝ)+1)) ‖z.1‖)^2 *
          (‖u σ w z‖^2 / ‖z.1‖^2 + ‖v σ w z‖^2))) ≤ ENNReal.ofReal price

theorem physical_joint_slots (ev : Q →L[ℂ] K) (root : Phys × Phys → K)
    (c : List ConormalGenerator → List (Fin 3) → Lp (Lp K 2 μ) 2 μ)
    {j₀ : ℕ} {r s a price cap : ℝ} (le : price ≤ cap) (sm : StronglyMeasurable root)
    (base : ∀ᵐ x ∂μ, x ∈ ball (0:Phys) r → ∀ᵐ y ∂μ, y ∈ ball (0:Phys) s →
      c [] [] x y = root (x,y))
    (slots : ∀ σ : List ConormalGenerator, σ.length ≤ j₀ → ∀ w : List (Fin 3), w.length ≤ 2 →
      PhysicalStatementSlot ev (c σ w) r s a price)
    (rows : ∀ (σ : List ConormalGenerator) (X : ConormalGenerator) (w : List (Fin 3)),
      σ.length < j₀ → w.length ≤ 2 →
      X.WeakDerivativeOn (ball (0:Phys) r \ {0}) (c σ w) (c (X :: σ) w))
    (jet : PhysicalJointJet c j₀ r s) :
    PhysicalJointSlots ev root c j₀ r s a cap := by
  classical
  unfold PhysicalStatementSlot at slots
  choose! u v fixed using slots
  have read (σ : List ConormalGenerator) (w : List (Fin 3)) (hσ : σ.length ≤ j₀)
      (hw : w.length ≤ 2) : ∀ᵐ x ∂μ, (fun y => c σ w x y) =ᵐ[μ] fun y => u σ w (x,y) :=
    (fixed σ hσ w hw).2.2.1
  refine ⟨u, v, ?_, ?_, read, ?_, rows, jet u read, ?_⟩
  · exact plateau_product_read_of_nested measurableSet_ball measurableSet_ball
      (fun x y => c [] [] x y) (u [] []) root
      (fixed [] (Nat.zero_le _) [] (by simp)).1.aestronglyMeasurable sm
      (read [] [] (Nat.zero_le _) (by simp)) base
  · intro σ w hσ hw
    exact ⟨(fixed σ hσ w hw).1, (fixed σ hσ w hw).2.1⟩
  · intro σ w hσ hw
    exact (fixed σ hσ w hw).2.2.2.1
  · intro σ w hσ hw n
    exact ((fixed σ hσ w hw).2.2.2.2 n).trans (ENNReal.ofReal_le_ofReal le)

end ThermalCrystals.Ground.ColumnEngine
