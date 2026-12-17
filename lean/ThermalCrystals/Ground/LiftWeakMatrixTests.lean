import ThermalCrystals.Ground.LiftSecondTagDrift
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Physical Hilbert-valued tests for differentiating a varying form -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
open private dir_eq_sum from ThermalCrystals.Ground.HilbertSobolevCutoff

/-- The integration-by-parts identity for two weak energy rows. This also works
for vector tests involving a differentiated spectator form. -/
theorem weak_rows_pair (u θ : Column n H) (du dθ : Fin n → Column n H)
    (hu : HasHilbertWeakGradientN u (fun i => du i)) (hθ : HasHilbertWeakGradientN θ (fun i => dθ i)) (i : Fin n) :
    inner ℝ (du i) θ = -inner ℝ u (dθ i) := by
  let e := EuclideanSpace.single i (1:ℝ)
  have neg : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [show ∀ᶠ h : ℝ in 𝓝[≠] (0:ℝ), h≠0 from self_mem_nhdsWithin] with h hh
      simpa using hh
  have lhs := (difference_tendsto u du hu i).inner (𝕜:=ℝ) (tendsto_const_nhds (x:=θ))
  have rhs := (tendsto_const_nhds (x:=u)).inner (𝕜:=ℝ) ((difference_tendsto θ dθ hθ i).comp neg)
  exact tendsto_nhds_unique lhs (rhs.neg.congr fun h => (difference_adjoint e h u θ).symm)

/-- A test with continuous coordinate derivatives obeys the Bochner weak
gradient identity. Only coordinate line derivatives enter this proof. -/
theorem weak_of_coordinate_lines {v : Space n → H} {g : Fin n → Space n → H}
    (hv : Continuous v) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i x, HasLineDerivAt ℝ v (g i x) x (EuclideanSpace.single i (1:ℝ))) :
    HasHilbertWeakGradientN v g := by
  intro φ hs hc d
  let e (i : Fin n) := EuclideanSpace.single i (1:ℝ)
  let p (i : Fin n) (x : Space n) := fderiv ℝ φ x (e i)
  have cp (i : Fin n) : Continuous (p i) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp (i : Fin n) : HasCompactSupport (p i) := hc.fderiv_apply ℝ (e i)
  have h1 (i : Fin n) : Integrable (fun x => p i x • v x) :=
    ((cp i).smul hv).integrable_of_hasCompactSupport (hp i).smul_right
  have h2 (i : Fin n) : Integrable (fun x => φ x • g i x) :=
    (hs.continuous.smul (hg i)).integrable_of_hasCompactSupport hc.smul_right
  have ider (i : Fin n) : (∫ x, p i x • v x) = -(∫ x, φ x • g i x) := by
    have eq := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)) (h1 i) (h2 i)
      ((hs.continuous.smul hv).integrable_of_hasCompactSupport hc.smul_right)
      (fun x _ => ((hs.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt (e i))) (fun x _ => hd i x)
    simpa using (congrArg Neg.neg eq).symm
  have lhs (x : Space n) : fderiv ℝ φ x d • v x = ∑ i, d i • (p i x • v x) := by
    rw [dir_eq_sum,Finset.sum_smul]
    simp only [mul_smul,p,e]
  have rhs (x : Space n) : φ x • ∑ i, d i • g i x = ∑ i, d i • (φ x • g i x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  simp only [lhs,rhs]
  have l (i : Fin n) : Integrable (fun x => d i • (p i x • v x)) := (h1 i).smul (d i)
  have r (i : Fin n) : Integrable (fun x => d i • (φ x • g i x)) := (h2 i).smul (d i)
  rw [integral_finsetSum _ (fun i _ => l i),integral_finsetSum _ (fun i _ => r i)]
  simp only [integral_smul,ider,smul_neg,Finset.sum_neg_distrib]

end ThermalCrystals.Ground.LiftRegularity
