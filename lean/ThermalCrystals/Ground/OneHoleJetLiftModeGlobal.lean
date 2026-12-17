import ThermalCrystals.Ground.LiftTensorEnergyEquation

/-! # Global weak tests for an already compactly cut physical source

With no boundary left in the distributional equation the translated
kernels are admissible at every centre. This allows the full graph test
in both successive resolvents, without a second chart cutoff.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open private testAt value_int kineticAt smoothed_inner_tendsto from
  ThermalCrystals.Ground.LiftTensorEnergyEquation

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Extend globally supported distributional tensor tests to all graph
tests by smoothing the two sides with the same translated kernel. -/
theorem oneHole_global_tensor_law (I : F →L[ℝ] H) (w : energyGraph n I) (G : Column n H)
    (law : ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ z : F,
      inner ℝ (∫ x, φ x • energyTransverse I w x) z +
        (1/2:ℝ)*(∑ i, inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) •
          energyGradient I i w x) (I z)) =
      inner ℝ (∫ x, φ x • G x) (I z))
    (θ : energyGraph n I) : inner ℝ w θ = inner ℝ G (energyValue I θ) := by
  let wt := energyTransverse I w
  let t := energyTransverse I θ
  let v := energyValue I θ
  let g := fun i => energyGradient I i w
  let h := fun i => energyGradient I i θ
  have values : ⇑v =ᵐ[volume] fun y => I (t y) := I.coeFn_compLpL t
  have per k i : Integrable (kineticAt k i (g i) v) ∧
      (∫ y, kineticAt k i (g i) v y) = inner ℝ (jetColumn (smoothRow k (g i))) (h i) :=
    kernel_gradient_pair k (g i) v h (energyValue_gradient I θ) i
  have laws : ∀ᶠ k : ℕ in atTop,
      inner ℝ (jetColumn (smoothRow k wt)) t +
        (1/2:ℝ)*∑ i, inner ℝ (jetColumn (smoothRow k (g i))) (h i) =
      inner ℝ (jetColumn (smoothRow k G)) v := by
    apply Eventually.of_forall
    intro k
    have ae : (fun y => testAt k wt t y + (1/2:ℝ)*∑ i, kineticAt k i (g i) v y)
        =ᵐ[volume] testAt k G v := by
      filter_upwards [values] with y val
      have e := law (translatedKernel k y) (translatedKernel_smooth k y)
        (translatedKernel_compact k y) (t y)
      simpa only [testAt,kineticAt,val] using e
    have e := integral_congr_ae ae
    have mrow : Integrable (fun y => ∑ i, kineticAt k i (g i) v y) :=
      integrable_finsetSum _ (fun i _ => (per k i).1)
    rw [integral_add (value_int k wt t).1 (mrow.const_mul _),integral_const_mul,
      integral_finsetSum _ (fun i _ => (per k i).1),(value_int k wt t).2,(value_int k G v).2] at e
    simpa only [(per k _).2] using e
  rw [energy_inner]
  have kl : Tendsto (fun k => ∑ i, inner ℝ (jetColumn (smoothRow k (g i))) (h i)) atTop
      (𝓝 (∑ i, inner ℝ (g i) (h i))) :=
    tendsto_finsetSum _ (fun i _ => smoothed_inner_tendsto (g i) (h i))
  have left := (smoothed_inner_tendsto wt t).add (kl.const_mul (1/2:ℝ))
  exact tendsto_nhds_unique_of_eventuallyEq left (smoothed_inner_tendsto G v) laws

end ThermalCrystals.Ground.LiftRegularity
