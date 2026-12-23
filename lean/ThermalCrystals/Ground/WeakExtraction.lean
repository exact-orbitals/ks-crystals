module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import ThermalCrystals.FreeElectrons

/-!
# Common weak extraction for countably many bounded sequences

Sequential Banach–Alaoglu (`WeakDual.isCompact_closedBall` and metrizability of compact sets
in the weak dual of a separable space) applied to a countable product of balls. A separable
complex Hilbert space is identified with its dual by `InnerProductSpace.toDual`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section
namespace ThermalCrystals.Ground

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E]

/-- Countably many bounded sequences in a separable complex Hilbert space have one common
subsequence along which all of them converge weakly. -/
theorem exists_common_weak_subseq {ι : Type*} [Countable ι] (x : ι → ℕ → E) (C : ι → ℝ)
    (hx : ∀ k j, ‖x k j‖ ≤ C k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ι → E, ∀ k (z : E),
      Tendsto (fun j => inner ℂ (x k (φ j)) z) atTop (𝓝 (inner ℂ (y k) z)) := by
  let K : ι → Set (WeakDual ℂ E) := fun k =>
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) (C k)
  have hK (k : ι) : IsCompact (K k) := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := E) 0 (C k)
  have (k : ι) : CompactSpace (K k) := isCompact_iff_compactSpace.mp (hK k)
  have (k : ι) : TopologicalSpace.MetrizableSpace (K k) :=
    WeakDual.metrizable_of_isCompact ℂ E (K k) (hK k)
  let s : ℕ → ∀ k, K k := fun j k =>
    ⟨WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ E (x k j)), by
      show WeakDual.toStrongDual (WeakDual.toStrongDual.symm
        (InnerProductSpace.toDual ℂ E (x k j))) ∈ Metric.closedBall 0 (C k)
      rw [LinearEquiv.apply_symm_apply, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact hx k j⟩
  obtain ⟨p, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq s
  refine ⟨φ, hφ, fun k => (InnerProductSpace.toDual ℂ E).symm
    (WeakDual.toStrongDual (p k : WeakDual ℂ E)), fun k z => ?_⟩
  have h1 : Tendsto (fun j => ((s (φ j) k : K k) : WeakDual ℂ E)) atTop
      (𝓝 (p k : WeakDual ℂ E)) :=
    (continuous_subtype_val.tendsto _).comp (((continuous_apply k).tendsto _).comp hlim)
  have h2 := ((WeakDual.eval_continuous z).tendsto _).comp h1
  have hy : inner ℂ ((InnerProductSpace.toDual ℂ E).symm
      (WeakDual.toStrongDual (p k : WeakDual ℂ E))) z = (p k : WeakDual ℂ E) z := by
    rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hy]
  convert h2 using 1
  funext j
  rfl

end Hilbert

end ThermalCrystals.Ground
