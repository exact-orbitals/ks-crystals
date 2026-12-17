import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import ThermalCrystals.ProbeFree

/-!
# Common weak extraction for countably many bounded sequences

Sequential Banach–Alaoglu (`WeakDual.isCompact_closedBall` and metrizability of compact sets
in the weak dual of a separable space) applied to a countable product of balls. A separable
complex Hilbert space is identified with its dual by `InnerProductSpace.toDual`.

`zone_common_weak_subseq` specializes this to bounded measurable fields on the reduced
Brillouin zone: one subsequence makes all of them converge weakly in `L²(BZ)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal ComplexConjugate

noncomputable section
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

/-- Bounded measurable fields on the reduced zone, indexed by a countable type, have one
common subsequence converging weakly in `L²(BZ)`. -/
theorem zone_common_weak_subseq {ι : Type*} [Countable ι]
    (F : ι → ℕ → (Fin 3 → ℝ) → ℂ)
    (hm : ∀ k j, AEStronglyMeasurable (F k j) (volume.restrict BZ)) (C : ι → ℝ)
    (hb : ∀ k j κ, ‖F k j κ‖ ≤ C k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : ι → (Fin 3 → ℝ) → ℂ,
      (∀ k, MemLp (G k) 2 (volume.restrict BZ)) ∧
      ∀ k (ψ : (Fin 3 → ℝ) → ℂ), MemLp ψ 2 (volume.restrict BZ) →
        Tendsto (fun j => ∫ κ in BZ, conj (F k (φ j) κ) * ψ κ) atTop
          (𝓝 (∫ κ in BZ, conj (G k κ) * ψ κ)) := by
  have : IsFiniteMeasure (volume.restrict BZ : Measure (Fin 3 → ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_BZ]; exact ENNReal.one_lt_top⟩
  have hmem (k : ι) (j : ℕ) : MemLp (F k j) 2 (volume.restrict BZ) :=
    MemLp.of_bound (hm k j) (C k) (.of_forall (hb k j))
  let x : ι → ℕ → Lp ℂ 2 (volume.restrict BZ : Measure (Fin 3 → ℝ)) :=
    fun k j => (hmem k j).toLp
  have hx (k : ι) (j : ℕ) : ‖x k j‖ ≤
      (measureUnivNNReal (volume.restrict BZ : Measure (Fin 3 → ℝ)) : ℝ) ^
        (2 : ℝ≥0∞).toReal⁻¹ * max (C k) 0 := by
    apply Lp.norm_le_of_ae_bound (le_max_right _ _)
    filter_upwards [(hmem k j).coeFn_toLp] with κ hκ
    rw [hκ]
    exact (hb k j κ).trans (le_max_left _ _)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 (volume.restrict BZ : Measure (Fin 3 → ℝ))) :=
    inferInstance
  obtain ⟨φ, hφ, y, hy⟩ := exists_common_weak_subseq x _ hx
  refine ⟨φ, hφ, fun k => y k, fun k => Lp.memLp (y k), fun k ψ hψ => ?_⟩
  have hlim := hy k (hψ.toLp)
  have hl (u : Lp ℂ 2 (volume.restrict BZ : Measure (Fin 3 → ℝ))) (f : (Fin 3 → ℝ) → ℂ)
      (hf : (u : (Fin 3 → ℝ) → ℂ) =ᵐ[volume.restrict BZ] f) :
      inner ℂ u hψ.toLp = ∫ κ in BZ, conj (f κ) * ψ κ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf, hψ.coeFn_toLp] with κ h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
  have hx' (j : ℕ) : inner ℂ (x k (φ j)) hψ.toLp = ∫ κ in BZ, conj (F k (φ j) κ) * ψ κ :=
    hl _ _ (hmem k _).coeFn_toLp
  simp only [hx', hl (y k) (y k) (.of_forall fun _ => rfl)] at hlim
  exact hlim

end ThermalCrystals.Ground
