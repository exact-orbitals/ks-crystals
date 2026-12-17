import ThermalCrystals.Ground.MixedSobolevWeak
import ThermalCrystals.Ground.MixedSobolevEvaluation

/-! # Simultaneous weak and interior uniform convergence of mixed Sobolev rows -/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate
namespace ThermalCrystals.Ground.MixedSobolev

/-- A single subsequence works for every tested scalar row and every compact subchart.
The index may carry different tag dimensions, and the rows may come from different volumes. -/
theorem common_subsequence {ι : Type*} [Countable ι] (d : ι → ℕ)
    (g : (i : ι) → ℕ → Row (d i)) (C : ι → ℝ) (hg : ∀ i j, ‖g i j‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : (i : ι) → Row (d i), ∀ i,
      ‖v i‖ ≤ C i ∧
      (∀ z, Tendsto (fun j => inner ℂ z (g i (φ j))) atTop (𝓝 (inner ℂ z (v i)))) ∧
      ∀ K : Set (Chart (d i)), IsCompact K → TendstoUniformlyOn
        (fun j => representative (g i (φ j))) (representative (v i)) atTop K := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have (i : ι) : SecondCountableTopology (Row (d i)) := by apply Lp.SecondCountableTopology
  have (i : ι) : TopologicalSpace.SeparableSpace (Row (d i)) := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨φ,hφ,v,hv⟩ := common_weak_rows (fun i => Row (d i)) g C hg
  refine ⟨φ,hφ,v,fun i => ?_⟩
  obtain ⟨hbound,hw⟩ := hv i
  have hw' (z : Row (d i)) : Tendsto (fun j => inner ℂ z (g i (φ j))) atTop (𝓝 (inner ℂ z (v i))) := by
    simpa only [Function.comp_def,inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp (hw z)
  refine ⟨hbound,hw',fun K hK => ?_⟩
  have h := uniform_inner_compact (fun j => hg i (φ j)) hbound hw' (hK.image (kernel_continuous (d i)))
  exact (h.comp kernel).mono (subset_preimage_image kernel K)

end ThermalCrystals.Ground.MixedSobolev
