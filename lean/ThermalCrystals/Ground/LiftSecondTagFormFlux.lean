import ThermalCrystals.Ground.LiftSecondTagFormDomain
import ThermalCrystals.Ground.LiftSecondTagFlux

/-! # X derivatives of the y-dependent spectator-form commutators -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {m n : ℕ} {F H V W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The norm of the field of operators on the second-tag variable comes
straight from the a.e. fibre bound, before a column is chosen. -/
theorem secondTagFormAction_norm (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    {C : ℝ} (hC : 0≤C) (bound : ∀ᵐ y ∂volume, ‖B y‖≤C) : ‖secondTagFormAction B‖≤C := by
  apply opNorm_le_bound _ hC
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [secondTagFormAction_ae B v,bound] with y hv hb
  exact (congrArg norm hv).trans_le (((B y).le_opNorm (v y)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))

/-- A multiplication form and a real spectator cutoff commute inside
matrix elements even though the cutoff need not be symmetric in the form norm. -/
theorem secondTagFormAction_mask_pair (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (A : F →L[ℝ] F) (comm : ∀ᵐ y ∂volume, ∀ v θ : F, inner ℝ (B y v) (A θ)=inner ℝ (B y (A v)) θ)
    (v θ : Column m F) :
    inner ℝ (secondTagFormAction B v) (A.compLpL 2 volume θ) =
    inner ℝ (secondTagFormAction B (A.compLpL 2 volume v)) θ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [comm,secondTagFormAction_ae B v,secondTagFormAction_ae B (A.compLpL 2 volume v),
    A.coeFn_compLpL θ,A.coeFn_compLpL v] with y hc h1 h2 h3 h4
  rw [h1,h2,h3,h4]
  exact hc _ _

set_option maxHeartbeats 1200000 in
/-- Projection to the original spectator form in the varying second-tag
Hilbert domain. Its uniform cost depends only on the chart comparison. -/
theorem varying_transverse_norm (I : F →L[ℝ] H) (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space m)))
    (D : SecondTagFormDomain (energyGraph m I) (secondTagVaryingPair I B)) {a b : ℝ}
    (ha : 0<a) (ha1 : a≤1) (hb : 1≤b)
    (bounds : ∀ᵐ y ∂volume, ∀ z : F, a*‖z‖^2 ≤ inner ℝ (B y z) z ∧ inner ℝ (B y z) z ≤ b*‖z‖^2) :
    ‖(energyTransverse I).comp D.toGraph.toContinuousLinearMap‖ ≤ Real.sqrt a⁻¹ := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  have h := (secondTagVaryingPair_compare I B ha1 hb bounds (D.toGraph z)).1
  rw [←D.represents,real_inner_self_eq_norm_sq] at h
  have lo : ‖D.toGraph z‖ ≤ Real.sqrt a⁻¹*‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr ha.le),←div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
    exact h
  exact (WithLp.norm_fst_le _ (D.toGraph z).val).trans lo

end ThermalCrystals.Ground.LiftRegularity
