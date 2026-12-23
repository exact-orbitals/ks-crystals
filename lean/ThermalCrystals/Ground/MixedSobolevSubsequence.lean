module

public import ThermalCrystals.Ground.MixedSobolevWeak
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Weak and locally uniform convergence of functions with mixed Sobolev derivatives -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate
namespace ThermalCrystals.Ground.MixedSobolev

/-- Countably many bounded sequences of weighted Fourier transforms have a common subsequence
along which their continuous representatives converge uniformly on compact sets. The dimensions
may differ. -/
theorem exists_common_uniform_subsequence {ι : Type*} [Countable ι] (d : ι → ℕ)
    (g : (i : ι) → ℕ → WeightedFourier (d i)) (C : ι → ℝ) (hg : ∀ i j, ‖g i j‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : (i : ι) → WeightedFourier (d i), ∀ i,
      ∀ K : Set (PairSpace (d i)), IsCompact K → TendstoUniformlyOn
        (fun j => representative (g i (φ j))) (representative (v i)) atTop K := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have (i : ι) : SecondCountableTopology (WeightedFourier (d i)) := by apply Lp.SecondCountableTopology
  have (i : ι) : TopologicalSpace.SeparableSpace (WeightedFourier (d i)) := TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨φ,hφ,v,hv⟩ := exists_common_weak_subsequence (fun i => WeightedFourier (d i)) g C hg
  refine ⟨φ,hφ,v,fun i K hK => ?_⟩
  obtain ⟨hbound,hw⟩ := hv i
  have hw' (z : WeightedFourier (d i)) : Tendsto (fun j => inner ℂ z (g i (φ j))) atTop (𝓝 (inner ℂ z (v i))) := by
    simpa only [Function.comp_def,inner_conj_symm] using (Complex.continuous_conj.tendsto _).comp (hw z)
  have h := uniform_inner_compact (fun j => hg i (φ j)) hbound hw' (hK.image (kernel_continuous (d i)))
  exact (h.comp pointKernel).mono (subset_preimage_image pointKernel K)

end ThermalCrystals.Ground.MixedSobolev
