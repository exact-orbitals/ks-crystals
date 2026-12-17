import ThermalCrystals.Ground.LiftKernelTests
import ThermalCrystals.Ground.LiftInteriorEquation

/-! # Mixed-energy weak equations from localized scalar tensor tests -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

open private bumps from ThermalCrystals.Ground.HilbertHardyWeak
open private kernel_value outer_integrable smooth compact from ThermalCrystals.Ground.LiftKernelTests

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem test_support {C U : Set (Space n)} (c : IsCompact C) (o : IsOpen U) (s : C⊆U) :
    ∀ᶠ k : ℕ in atTop, ∀ y∈C, tsupport (translatedKernel k y) ⊆ U := by
  obtain ⟨δ,pos,inside⟩ := c.exists_cthickening_subset_open o s
  have lim : Tendsto (fun k => (bumps n k).rOut) atTop (𝓝 0) := by
    simpa only [bumps,div_eq_mul_inv,one_mul,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  filter_upwards [lim.eventually_lt_const pos] with k hk
  intro y hy
  apply Subset.trans _ inside
  apply closure_minimal _ isClosed_cthickening
  intro x hx
  have nz : y-x ∈ Function.support ((bumps n k).normed volume) := hx
  rw [(bumps n k).support_normed_eq] at nz
  exact mem_cthickening_of_dist_le x y δ C hy (by simpa only [dist_comm x y,dist_eq_norm,sub_zero] using
    (lt_trans (show ‖y-x‖<(bumps n k).rOut by simpa only [mem_ball,dist_zero_right] using nz) hk).le)

private def testAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ)
    (u v : Column n E) (y : Space n) : ℝ := inner ℝ (∫ x, translatedKernel k y x • u x) (v y)

private theorem value_int {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (k : ℕ)
    (u v : Column n E) : Integrable (testAt k u v) ∧ (∫ y, testAt k u v y)=inner ℝ (jetColumn (smoothRow k u)) v :=
  ⟨outer_integrable (smooth k).continuous (compact k) u v,kernel_value k u v⟩

private def kineticAt (k : ℕ) (i : Fin n) (g v : Column n H) (y : Space n) :=
  inner ℝ (∫ x, fderiv ℝ (translatedKernel k y) x (EuclideanSpace.single i (1:ℝ)) • g x) (v y)

/-- The real mixed-energy pairing with ambient and form-valued source columns. -/
def EnergyEquationAt (I : F →L[ℝ] H) (w θ : energyGraph n I) (G : Column n H) (S : Column n F) : Prop :=
  inner ℝ w θ = inner ℝ G (energyValue I θ) + inner ℝ S (energyTransverse I θ)

private theorem smoothed_inner_tendsto {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (a b : Column n E) :
      Tendsto (fun k => inner ℝ (jetColumn (smoothRow k a)) b) atTop (𝓝 (inner ℝ a b)) :=
    (smoothRow_tendsto a).inner tendsto_const_nhds

/-- Test the localized distributional identity on each admissible vector.
It extends to any energy test with compact physical support in the open set
whose transverse values belong almost everywhere to that same family. -/
theorem energy_equation_of_tensor_tests (I : F →L[ℝ] H) (injective : Function.Injective I)
    (D : F → Prop) (w : energyGraph n I) (G : Column n H) (S : Column n F) (U : Set (Space n)) (hU : IsOpen U)
    (law : ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → ∀ v, D v →
      inner ℝ (∫ x, φ x • energyTransverse I w x) v +
        (1/2:ℝ)*(∑ i, inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ)) • energyGradient I i w x) (I v)) =
      inner ℝ (∫ x, φ x • G x) (I v) + inner ℝ (∫ x, φ x • S x) v)
    (θ : energyGraph n I) (interior : InteriorEnergyTest I U θ) (dir : ∀ᵐ y ∂volume, D (energyTransverse I θ y)) :
    inner ℝ w θ = inner ℝ G (energyValue I θ) + inner ℝ S (energyTransverse I θ) := by
  obtain ⟨C,c,sub,supp⟩ := interior
  let wt := energyTransverse I w
  let t := energyTransverse I θ
  let v := energyValue I θ
  let g := fun i => energyGradient I i w
  let h := fun i => energyGradient I i θ
  have values : ⇑v=ᵐ[volume] fun y => I (t y) := I.coeFn_compLpL t
  have per k i : Integrable (kineticAt k i (g i) v) ∧
      (∫ y, kineticAt k i (g i) v y)=inner ℝ (jetColumn (smoothRow k (g i))) (h i) :=
    kernel_gradient_pair k (g i) v h (energyValue_gradient I θ) i
  have laws : ∀ᶠ k : ℕ in atTop,
      inner ℝ (jetColumn (smoothRow k wt)) t + (1/2:ℝ)*∑ i, inner ℝ (jetColumn (smoothRow k (g i))) (h i) =
      inner ℝ (jetColumn (smoothRow k G)) v + inner ℝ (jetColumn (smoothRow k S)) t := by
    filter_upwards [test_support c hU sub] with k region
    have ae : (fun y => testAt k wt t y+(1/2:ℝ)*∑ i, kineticAt k i (g i) v y)=ᵐ[volume]
        fun y => testAt k G v y+testAt k S t y := by
      filter_upwards [values,supp,dir] with y val outside allowed
      by_cases hy : y∈C
      · have e := law (translatedKernel k y) (translatedKernel_smooth k y) (translatedKernel_compact k y)
          (region y hy) (t y) allowed
        simpa only [testAt,kineticAt,val] using e
      · have zero : v y=0 := outside hy
        have z : t y=0 := injective (by rw [←val,zero,map_zero])
        simp only [testAt,kineticAt,z,zero,inner_zero_right,Finset.sum_const_zero,mul_zero,add_zero]
    have e := integral_congr_ae ae
    have mrow : Integrable (fun y => ∑ i, kineticAt k i (g i) v y) :=
      integrable_finsetSum _ (fun i _ => (per k i).1)
    rw [integral_add (value_int k wt t).1 (mrow.const_mul _),integral_const_mul,
      integral_finsetSum _ (fun i _ => (per k i).1),integral_add (value_int k G v).1 (value_int k S t).1,
      (value_int k wt t).2,(value_int k G v).2,(value_int k S t).2] at e
    simpa only [(per k _).2] using e
  rw [energy_inner]
  have kl : Tendsto (fun k => ∑ i, inner ℝ (jetColumn (smoothRow k (g i))) (h i)) atTop
      (𝓝 (∑ i, inner ℝ (g i) (h i))) := tendsto_finsetSum _ (fun i _ => smoothed_inner_tendsto (g i) (h i))
  have left := (smoothed_inner_tendsto wt t).add (kl.const_mul (1/2:ℝ))
  have right := (smoothed_inner_tendsto G v).add (smoothed_inner_tendsto S t)
  exact tendsto_nhds_unique_of_eventuallyEq left right laws

end ThermalCrystals.Ground.LiftRegularity
