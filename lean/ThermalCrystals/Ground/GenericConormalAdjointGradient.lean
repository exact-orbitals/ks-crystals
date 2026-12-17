import ThermalCrystals.Ground.GenericConormalGraphFamily
import ThermalCrystals.Ground.GenericAngularCuspGauge

/-! # A fixed real form adjoint preserves the source derivative and its sign -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

/-- A fixed real operator between two different Hilbert fibres commutes with
the actual weak gradient. It can be the negative adjoint that represents the
frozen source, or the adjoint of the physical form mask. -/
theorem HasHilbertWeakGradientN.map_real {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (B : F →L[ℝ] H) {u : EuclideanSpace ℝ (Fin n) → F}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → F} (weak : HasHilbertWeakGradientN u g)
    (m : MemLp u 2 volume) (mg : ∀ i, MemLp (g i) 2 volume) :
    HasHilbertWeakGradientN (fun x => B (u x)) (fun i x => B (g i x)) := by
  intro φ sm cs v
  have iu := (m.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((sm.continuous_fderiv (by simp)).clm_apply continuous_const) (cs.fderiv_apply ℝ v)
  have sum : LocallyIntegrable (fun x => ∑ i, v i • g i x) volume :=
    locallyIntegrable_finsetSum _ fun i _ => ((mg i).locallyIntegrable (by norm_num)).smul _
  have ih := sum.integrable_smul_left_of_hasCompactSupport sm.continuous cs
  have eq := congrArg B (weak φ sm cs v)
  rw [map_neg,←B.integral_comp_comm iu,←B.integral_comp_comm ih] at eq
  simpa only [map_smul,map_sum] using eq

end ThermalCrystals.Ground
