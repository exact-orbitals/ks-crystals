import ThermalCrystals.Ground.LiftDifferenceSobolev
import ThermalCrystals.Ground.LiftDifferenceRecovery

/-! # One gain of a lifted Cartesian derivative from the variational equation -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {Q H V : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The translated equation only differentiates the flux, whose tag derivative is at a
preceding level. The zeroth-order source is left in L² and tested backwards. -/
theorem energy_successor
    (T : Space n → Q →ₗᵢ[ℝ] Q) (undo : ∀ a z, T a (T (-a) z) = z)
    (ι : Q →L[ℝ] Column n H) (X : Fin n → Q →L[ℝ] Column n H)
    (gradient : ∀ z : Q, HasHilbertWeakGradientN (ι z) (fun j => X j z))
    (commutes : ∀ a z, ι (T a z) = translate a (ι z))
    (B : Q →L[ℝ] Column n V) (fluxCommutes : ∀ a z, B (T a z) = translate a (B z))
    (w : Q) (G : Column n H) (S : Column n V) (dS : Fin n → Column n V)
    (fluxGradient : HasHilbertWeakGradientN S (fun j => dS j))
    (equation : ∀ θ, inner ℝ w θ = inner ℝ G (ι θ) + inner ℝ S (B θ)) (i : Fin n) :
    ∃ z : Q, ι z = X i w ∧ ‖z‖ ≤ ‖G‖ * ‖X i‖ + ‖dS i‖ * ‖B‖ := by
  let e := EuclideanSpace.single i (1:ℝ)
  let D (h : ℝ) (z : Q) := h⁻¹ • (T (h • e) z - z)
  have adj (a : Space n) (z θ : Q) : inner ℝ (T a z) θ = inner ℝ z (T (-a) θ) := by
    simpa only [undo] using (T a).inner_map_map z (T (-a) θ)
  have dq (h : ℝ) (z θ : Q) : inner ℝ (D h z) θ = -inner ℝ z (D (-h) θ) := by
    simp only [D,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      adj,neg_smul,inv_neg,inner_neg_right,neg_neg]
  have cι (h : ℝ) (z : Q) : ι (D h z) = difference e h (ι z) := by
    simp only [D,difference,map_smul,map_sub,commutes]
  have cB (h : ℝ) (z : Q) : B (D h z) = difference e h (B z) := by
    simp only [D,difference,map_smul,map_sub,fluxCommutes]
  have test (h : ℝ) (θ : Q) : inner ℝ (D h w) θ =
      -inner ℝ G (difference e (-h) (ι θ)) + inner ℝ (difference e h S) (B θ) := by
    rw [dq,equation,cι,cB,difference_adjoint]
    ring
  have bound (h : ℝ) : ‖D h w‖ ≤ ‖G‖*‖X i‖ + ‖dS i‖*‖B‖ := by
    let θ := D h w
    have sq : ‖θ‖^2 = -inner ℝ G (difference e (-h) (ι θ)) + inner ℝ (difference e h S) (B θ) := by
      rw [← real_inner_self_eq_norm_sq]; exact test h θ
    have src : -inner ℝ G (difference e (-h) (ι θ)) ≤ ‖G‖*(‖X i‖*‖θ‖) := by
      apply (neg_le_abs _).trans
      apply (abs_real_inner_le_norm _ _).trans
      exact mul_le_mul_of_nonneg_left
        ((difference_norm_le (ι θ) (fun j => X j θ) (gradient θ) i (-h)).trans ((X i).le_opNorm θ))
        (norm_nonneg _)
    have flux : inner ℝ (difference e h S) (B θ) ≤ ‖dS i‖*(‖B‖*‖θ‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul (difference_norm_le S dS fluxGradient i h)
        (B.le_opNorm θ) (norm_nonneg _) (norm_nonneg _))
    by_cases hn : ‖θ‖ = 0
    · change ‖θ‖ ≤ _
      rw [hn]; positivity
    · apply le_of_mul_le_mul_right (a := ‖θ‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
      change ‖θ‖*‖θ‖ ≤ _
      nlinarith only [sq,src,flux]
  have lim : Tendsto (fun h => ι (D h w)) (𝓝[≠] 0) (𝓝 (X i w)) := by
    simp only [cι]
    exact difference_tendsto (ι w) (fun j => X j w) (gradient w) i
  obtain ⟨z,hz,eq⟩ := bounded_form_lift (fun h : ℝ => D h w) _
    (F := 𝓝[≠] 0) (Eventually.of_forall bound) ι (X i w)
    (fun k => ((innerSL ℝ k).continuous.tendsto _).comp lim)
  exact ⟨z,eq,hz⟩

end ThermalCrystals.Ground.LiftRegularity
