import ThermalCrystals.Ground.LiftLocalizedEnergy

/-! # Fiber maps on the actual transverse form and weak Cartesian gradients -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem probe_fiber (K : F →L[ℝ] H) {φ : Space n → ℝ} (hm : MemLp φ 2 volume)
    (u : Column n F) : probe hm (K.compLpL 2 volume u) = K (probe hm u) := by
  rw [probe_apply,probe_apply]
  have hi : Integrable (fun x => φ x • u x) :=
    memLp_one_iff_integrable.mp ((lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).memLp_of_bilin 1 hm (Lp.memLp u))
  rw [← K.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [K.coeFn_compLpL u] with x hx
  simp [hx]

theorem weakGradient_fiber (K : F →L[ℝ] H) (u : Column n F) (g : Fin n → Column n F)
    (weak : HasHilbertWeakGradientN u (fun j => g j)) :
    HasHilbertWeakGradientN (K.compLpL 2 volume u) (fun j => K.compLpL 2 volume (g j)) := by
  apply (weakGradient_iff_tests _ _).mpr
  intro φ hd hc v
  have eq := congrArg K ((weakGradient_iff_tests u g).mp weak φ hd hc v)
  simpa only [scalarTest,derivativeTest,probe_fiber,map_zero,map_add,map_sum,map_smul] using eq

theorem fiber_comp (A : F →L[ℝ] H) (B : H →L[ℝ] V) (u : Column n F) :
    B.compLpL 2 volume (A.compLpL 2 volume u) = (B.comp A).compLpL 2 volume u := by
  apply Lp.ext
  filter_upwards [B.coeFn_compLpL (A.compLpL 2 volume u),A.coeFn_compLpL u,
    (B.comp A).coeFn_compLpL u] with x hb ha hc
  rw [hb,ha,hc,comp_apply]

theorem fiber_adjoint_pair (A : F →L[ℝ] H) (u : Column n F) (v : Column n H) :
    inner ℝ v (A.compLpL 2 volume u) = inner ℝ (A.adjoint.compLpL 2 volume v) u := by
  simp only [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLpL u,A.adjoint.coeFn_compLpL v] with x h1 h2
  rw [h1,h2,A.adjoint_inner_left]

/-- The two actions of a spectator multiplier agree under the physical inclusion.
It acts on the transverse part in its form norm and on the tag gradients in L². -/
def transverseMask (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) : energyGraph n I :=
  energyOf I (A.compLpL 2 volume (energyTransverse I w))
    (fun j => K.compLpL 2 volume (energyGradient I j w)) (by
      rw [fiber_comp,compat,← fiber_comp]
      exact weakGradient_fiber K _ _ (energyValue_gradient I w))

theorem transverseMask_transverse (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) :
    energyTransverse I (transverseMask I A K compat w) = A.compLpL 2 volume (energyTransverse I w) := rfl

theorem transverseMask_value (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) :
    energyValue I (transverseMask I A K compat w) = K.compLpL 2 volume (energyValue I w) := by
  change I.compLpL 2 volume (A.compLpL 2 volume (energyTransverse I w)) =
    K.compLpL 2 volume (I.compLpL 2 volume (energyTransverse I w))
  rw [fiber_comp,fiber_comp,compat]

open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

theorem transverseMask_gradient (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) (j : Fin n) :
    energyGradient I j (transverseMask I A K compat w) = K.compLpL 2 volume (energyGradient I j w) :=
  gradient_rowsOf _ _ j

end ThermalCrystals.Ground.LiftRegularity
