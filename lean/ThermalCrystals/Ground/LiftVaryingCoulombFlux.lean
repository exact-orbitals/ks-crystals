import ThermalCrystals.Ground.LiftSecondTagFormFlux
import ThermalCrystals.Ground.LiftRealMultiplierPair
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Both Coulomb derivative fluxes on the genuine varying second-tag form -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

private theorem metric_change {a x z : ℝ} (ha : 0<a) (hx : 0≤x) (hz : 0≤z) (h : a*x^2≤z^2) :
    x ≤ Real.sqrt a⁻¹*z := by
  apply (sq_le_sq₀ hx (mul_nonneg (Real.sqrt_nonneg _) hz)).mp
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr ha.le),←div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
  exact h

/-- Cost of reading the entire reference energy graph from the physical
varying graph, including its y-derivative and spectator-form rows. -/
theorem varyingGraph_norm {m : ℕ} (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m))) (G : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B))
    {a b : ℝ} (ha : 0<a) (ha1 : a≤1) (hb : 1≤b)
    (bounds : ∀ᵐ y ∂volume, ∀ z : F, a*‖z‖^2≤ inner ℝ (B y z) z ∧ inner ℝ (B y z) z≤b*‖z‖^2) :
    ‖G.toGraph.toContinuousLinearMap‖≤Real.sqrt a⁻¹ := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  have h := (secondTagVaryingPair_compare I B ha1 hb bounds (G.toGraph z)).1
  have eq := (G.represents z z).symm.trans (real_inner_self_eq_norm_sq z)
  exact metric_change ha (norm_nonneg (G.toGraph z)) (norm_nonneg z) (h.trans_eq eq)

end ThermalCrystals.Ground.LiftRegularity
