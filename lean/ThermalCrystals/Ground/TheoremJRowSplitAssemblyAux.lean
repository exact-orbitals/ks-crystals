import ThermalCrystals.Ground.TheoremJBSourcePhysVolume
import ThermalCrystals.Ground.TheoremJInstanceCore
import ThermalCrystals.Ground.MixedPointValueHolder
import ThermalCrystals.Ground.TheoremJTestedEquation
import ThermalCrystals.Ground.TheoremJTagMultiplier
import ThermalCrystals.Ground.MixedJetRow
import ThermalCrystals.Ground.TheoremJRowSplitCoupling
import ThermalCrystals.Ground.TheoremJRowSplitPair
import ThermalCrystals.Ground.TheoremJRowSplitLimits
import ThermalCrystals.Ground.TheoremJRowSplitHessian

/-!
# Theorem J (R-split): tools for the final assembly

* `exists_subseq_forall`: finitely many subsequence properties, each reachable from every
  subsequence and stable under further subsequences, hold along one common subsequence.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap

/-! ## 1. Common subsequences -/

/-- **A common subsequence for finitely many properties.** -/
theorem exists_subseq_forall {ι : Type*} [Finite ι] (P : ι → (ℕ → ℕ) → Prop)
    (hP : ∀ i (φ : ℕ → ℕ), StrictMono φ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ P i (fun n => φ (χ n)))
    (hmono : ∀ i (φ χ : ℕ → ℕ), StrictMono χ → P i φ → P i (fun n => φ (χ n)))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i, P i (fun n => φ (χ n)) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∀ θ : ℕ → ℕ, StrictMono θ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ i ∈ s, P i (fun n => θ (χ n)) by
    obtain ⟨χ, hχ, h⟩ := H Finset.univ φ hφ
    exact ⟨χ, hχ, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun θ _ => ⟨id, strictMono_id, by simp⟩
  | insert a s ha ih =>
    intro θ hθ
    obtain ⟨χ₁, hχ₁, h₁⟩ := ih θ hθ
    obtain ⟨χ₂, hχ₂, h₂⟩ := hP a (fun n => θ (χ₁ n)) (hθ.comp hχ₁)
    refine ⟨fun n => χ₁ (χ₂ n), hχ₁.comp hχ₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h₂
    · exact hmono i _ χ₂ hχ₂ (h₁ i hi)

/-! ## 5. Row 4 -/

end ThermalCrystals.Ground
