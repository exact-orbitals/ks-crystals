module

public import ThermalCrystals.CutoffEstimates
public import ThermalCrystals.LocalSobolevOperations
public import ThermalCrystals.CutoffGeometry
public import ThermalCrystals.EuclideanCalculus

/-! The weak equation `(-Δ/2 + v) f = G` on an open set, for a finite sum `v` of Coulomb
potentials and `f` in local `L²`. By Hardy's inequality `v φ` is in `L²` for every test function
`φ`, so every integral in the equation converges. -/

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Laplacian
@[expose] public noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open RealAnalysis.WeakGradient

/-- The Coulomb potential times a test function is in `L²`. -/
theorem finiteCoulomb_test_memLp {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    MemLp (fun x => finiteCoulomb a R x * φ x) 2 volume := by
  have hφm := CoulombSystems.ProbeFree.test_memLp (ζ := φ) ⟨hφ, hc, Set.subset_univ _⟩
  have hφg := gradient_test_memLp hφ hc
  exact (finiteCoulomb_h1_multiplier a R
    ⟨hφm, hφg, classical_hasWeakGradient hφ⟩).choose

/-- The integral of `v φ F` converges for a test function `φ` supported in `U` and `F` in `L²(U)`.
-/
theorem integrable_coulomb_local_test {𝕜 : Type*} [RCLike 𝕜]
    {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {U : Set Phys} (hU : IsOpen U) {F : Phys → 𝕜}
    (hF : MemLp F 2 (volume.restrict U)) {φ : Phys → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => (finiteCoulomb a R x * φ x) • F x) volume := by
  have hF₀ : MemLp (U.indicator F) 2 volume :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mpr hF
  have hv := finiteCoulomb_test_memLp a R hφ hc
  have hi : Integrable (fun x => (finiteCoulomb a R x * φ x) • U.indicator F x) volume := by
    apply (hv.norm.integrable_mul hF₀.norm).mono'
      (hv.aestronglyMeasurable.smul hF₀.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖(finiteCoulomb a R x * φ x) • U.indicator F x‖ ≤
        ‖finiteCoulomb a R x * φ x‖ * ‖U.indicator F x‖
      exact (norm_smul _ _).le)
  apply hi.congr
  refine ae_of_all _ (fun x => ?_)
  change (finiteCoulomb a R x * φ x) • U.indicator F x =
    (finiteCoulomb a R x * φ x) • F x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx,
      image_eq_zero_of_notMem_tsupport (f := φ) (fun ht => hx (hs ht))]
    simp

/-- For `F` and `G` in `L²(U)`, the weak equation follows from the identity `∫ (-Δφ/2 + vφ) F = ∫
φ G` for all test functions supported in `U`. -/
theorem HasHamiltonianOn.of_test_operator {𝕜 : Type*} [RCLike 𝕜]
    {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    {U : Set Phys} (hU : IsOpen U) {F G : Phys → 𝕜}
    (hF : MemLp F 2 (volume.restrict U)) (hG : MemLp G 2 (volume.restrict U))
    (heq : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, hamiltonianTest (finiteCoulomb a R) φ x • F x) = (∫ x, φ x • G x)) :
    HasHamiltonianOn (finiteCoulomb a R) F G U := by
  intro φ hφ hc hs
  have iD := integrable_local_test hU hF (laplacian_test hφ hc).1.continuous
    (laplacian_test hφ hc).2 (tsupport_laplacian_subset.trans hs)
  have iV := integrable_coulomb_local_test a R hU hF hφ hc hs
  have iG := integrable_local_test hU hG hφ.continuous hc hs
  refine ⟨iD, iV, iG, ?_⟩
  have he := heq φ hφ hc hs
  have hpt : (fun x => hamiltonianTest (finiteCoulomb a R) φ x • F x) =
      (fun x => (-(1 / 2 : ℝ)) • (Δ φ x • F x) + (finiteCoulomb a R x * φ x) • F x) := by
    funext x
    simp only [hamiltonianTest, add_smul, mul_smul]
  have hs0 := integral_add (iD.smul (-(1 / 2 : ℝ))) iV
  simp only [Pi.smul_apply] at hs0
  rw [hpt, hs0, integral_smul] at he
  exact he

/-- A finite sum of Coulomb potentials is square integrable on every ball. -/
theorem finiteCoulomb_memLp_ball {m : ℕ} (a : Fin m → ℝ) (R : Fin m → Phys)
    (c : Phys) {r : ℝ} (hr : 0 < r) :
    MemLp (finiteCoulomb a R) 2 (volume.restrict (Metric.ball c r)) := by
  obtain ⟨χ, hχ, hc, _, ho, _⟩ := ball_cutoff hr isOpen_univ (Set.subset_univ _)
  have hv := (finiteCoulomb_test_memLp a R hχ hc).mono_measure
    (Measure.restrict_le_self : volume.restrict (Metric.ball c r) ≤ (volume : Measure Phys))
  apply MemLp.ae_eq _ hv
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
  rw [ho x (Metric.ball_subset_closedBall hx), mul_one]

end ThermalCrystals.AdjointCoulomb
