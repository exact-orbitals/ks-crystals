import ThermalCrystals.Ground.LiftTensorEnergyEquation
import ThermalCrystals.Ground.LiftPhysicalModeCartesian

/-! # Tests crossing the lifted nucleus for a mixed-energy equation -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open private pairing scalar_pair from ThermalCrystals.Ground.LiftAllModeTests
open private obs obs_test from ThermalCrystals.Ground.LiftPhysicalModeCartesian

variable {n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def scalarTestRead {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Column n E) (v : E) : Column n ℝ →L[ℝ] ℝ := pairing (obs v u)

private theorem testRead {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : Column n E) (v : E) {φ : Space n → ℝ} (m : MemLp φ 2 volume) :
    scalarTestRead u v (jetColumn φ)=inner ℝ (∫ x, φ x • u x) v :=
  (scalar_pair (obs v u) m).trans (obs_test v u m)

private def coordinateDer (φ : Space n → ℝ) (i : Fin n) (x : Space n) := fderiv ℝ φ x (EuclideanSpace.single i 1)

private theorem needs {φ : Space n → ℝ} (s : ContDiff ℝ ∞ φ) (c : HasCompactSupport φ) (i : Fin n) :
    MemLp (coordinateDer φ i) 2 volume := ((s.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (c.fderiv_apply ℝ _)

/-- A compactly supported energy test may cross the nucleus. Once all source
rows are in L², a distributional scalar test identity off the nucleus suffices
for the complete local energy equation in dimension above two. -/
theorem energy_equation_of_punctured_tests (hn : 2<n) (I : F →L[ℝ] H) (inj : Function.Injective I)
    (D : F → Prop) (w : energyGraph n I) (G : Column n H) (S : Column n F) (U : Set (Space n)) (hU : IsOpen U)
    (law : ∀ (φ : Space n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆U → (0:Space n)∉tsupport φ →
      ∀ v, D v → inner ℝ (∫ x, φ x • energyTransverse I w x) v +
        (1/2:ℝ)*(∑ i, inner ℝ (∫ x, coordinateDer φ i x • energyGradient I i w x) (I v)) =
        inner ℝ (∫ x, φ x • G x) (I v)+inner ℝ (∫ x, φ x • S x) v)
    (θ : energyGraph n I) (test : InteriorEnergyTest I U θ) (dir : ∀ᵐ y ∂volume, D (energyTransverse I θ y)) :
    EnergyEquationAt I w θ G S := by
  refine energy_equation_of_tensor_tests I inj D w G S U hU ?_ θ test dir
  intro φ hs hc inside v hv
  obtain ⟨t,supp,_,lim,dl⟩ := punctured_test_approximation hn φ hs hc
  let T := energyTransverse I w
  let g := fun i => energyGradient I i w
  let L := scalarTestRead T v
  let J := fun i => scalarTestRead (g i) (I v)
  let F₀ := scalarTestRead G (I v)+scalarTestRead S v
  have eq m : L (jetColumn (⇑(t m)))+(1/2:ℝ)*(∑ i, J i (jetColumn (coordinateDer (⇑(t m)) i))) =
      F₀ (jetColumn (⇑(t m))) := by
    have mt : MemLp (⇑(t m)) 2 volume := (t m).continuous.memLp_of_hasCompactSupport (t m).hasCompactSupport
    change scalarTestRead T v _ + (1/2:ℝ)*(∑ i, scalarTestRead (g i) (I v) _)=(scalarTestRead G (I v)+scalarTestRead S v) _
    simp only [add_apply,testRead _ _ mt,testRead _ _ (needs (t m).contDiff (t m).hasCompactSupport _)]
    exact law (t m) (t m).contDiff (t m).hasCompactSupport ((supp m).1.trans inside) (supp m).2 v hv
  have kj := tendsto_finsetSum Finset.univ (fun i _ => (J i).continuous.continuousAt.tendsto.comp
    (dl (EuclideanSpace.single i 1)))
  have left := (L.continuous.continuousAt.tendsto.comp lim).add (kj.const_mul (1/2:ℝ))
  have right := F₀.continuous.continuousAt.tendsto.comp lim
  have out := tendsto_nhds_unique_of_eventuallyEq left right (Eventually.of_forall eq)
  change scalarTestRead T v (jetColumn φ)+(1/2:ℝ)*(∑ i, scalarTestRead (g i) (I v) (jetColumn (coordinateDer φ i)))=
    (scalarTestRead G (I v)+scalarTestRead S v) (jetColumn φ) at out
  have mv : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  simp only [add_apply,testRead _ _ mv,testRead _ _ (needs hs hc _)] at out
  exact out

end ThermalCrystals.Ground.LiftRegularity
