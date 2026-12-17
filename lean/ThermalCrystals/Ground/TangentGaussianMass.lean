import ThermalCrystals.Ground.TangentAngularTrace
import ThermalCrystals.Ground.TangentDiagonalExists

set_option maxHeartbeats 800000

/-!
# Gaussian mass along a tangent diagonal
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

variable {Λ : Lattice}

private theorem tiiMass_densityGaussMass_pos {n : Cell → ℝ} (hcont : Continuous n)
    (hn0 : ∀ z, 0 ≤ n z) {z : Cell} (hz : 0 < n z) (c : Phys) {r : ℝ} (hr : 0 < r) :
    0 < densityGaussMass Λ n c r := by
  have hk : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
  have hf : Continuous fun x : Phys => gaussKernel r x * n (greenProjection Λ (c + x)) :=
    hk.mul (hcont.comp ((greenProjection_openQuotient Λ).continuous.comp
      (continuous_const.add continuous_id)))
  obtain ⟨y, hy⟩ := (greenProjection_openQuotient Λ).surjective z
  rw [densityGaussMass, integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (gaussKernel_pos r x).le (hn0 _))
    (integrable_gaussKernel_mul_density hcont c hr)]
  refine hf.isOpen_support.measure_pos _ ⟨y - c, ?_⟩
  rw [Function.mem_support, add_sub_cancel, hy]
  exact (mul_pos (gaussKernel_pos r _) hz).ne'

/-- The limit density has positive Gaussian mass at every positive radius. -/
theorem densityGaussMass_pos_of_tendstoUniformly {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (c : Phys) {r : ℝ}
    (hr : 0 < r) : 0 < densityGaussMass Λ n c r := by
  obtain ⟨z, hz⟩ := Ground.freqAnchor_exists_pos hn
  exact tiiMass_densityGaussMass_pos (freqAnchor_limit_continuous hn)
    (freqAnchor_limit_nonneg hn) hz c hr

/-- Fixed-radius convergence of the finite-volume Gaussian masses. -/
theorem mass_tendsto_densityGaussMass {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} (hn : TendstoUniformly G.density n atTop) (c : Phys) {r : ℝ}
    (hr : 0 < r) : Tendsto (fun j => G.mass c j r) atTop (𝓝 (densityGaussMass Λ n c r)) := by
  refine (freqAnchor_tendsto_densityGaussMass hn c hr).congr fun j => ?_
  exact (G.mass_eq_density c j hr).symm

/-- Fixed-radius convergence of the finite-volume/limit mass ratio to one. -/
theorem mass_ratio_tendsto {M : NeutralMotif Λ} {G : GroundSequence M} {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) (c : Phys) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => G.mass c j r / densityGaussMass Λ n c r) atTop (𝓝 1) := by
  have hpos := densityGaussMass_pos_of_tendstoUniformly hn c hr
  simpa [div_self hpos.ne'] using
    (mass_tendsto_densityGaussMass hn c hr).div_const (densityGaussMass Λ n c r)

/-- A prescribed `1 / (i + 1)` mass-ratio error along a tangent diagonal gives ratio limit one. -/
theorem tangentDiagonal_mass_ratio_of_thin {M : NeutralMotif Λ} {G : GroundSequence M}
    {n : Cell → ℝ} {c : Phys} {ℓ : ℝ} {r : ℕ → ℝ} {j : ℕ → ℕ}
    (hd : G.TangentDiagonal c ℓ r j)
    (hthin : ∀ i, dist (G.mass c (j i) (r i) / densityGaussMass Λ n c (r i)) 1 <
      1 / ((i : ℝ) + 1)) :
    Tendsto (fun i => G.mass c (j i) (r i) / densityGaussMass Λ n c (r i)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hzero : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hzero ε hε
  refine ⟨N, fun i hi => (hthin i).trans ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ (i : ℝ) + 1 by positivity)] using hN i hi

end ThermalCrystals.Ground
