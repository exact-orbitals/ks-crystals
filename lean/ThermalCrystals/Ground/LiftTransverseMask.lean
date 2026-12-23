module

public import ThermalCrystals.Ground.LiftChartCommutator

/-! # Fiber maps on the transverse form and weak Cartesian gradients -/

@[expose] public noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem testPairing_fiber (K : F →L[ℝ] H) {φ : Euclid n → ℝ} (hm : MemLp φ 2 volume)
    (u : Column n F) : testPairing hm (K.compLpL 2 volume u) = K (testPairing hm u) := by
  rw [testPairing_apply,testPairing_apply]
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
  simpa only [scalarTest,derivativeTest,testPairing_fiber,map_zero,map_add,map_sum,map_smul] using eq

omit [CompleteSpace F] [CompleteSpace H] [CompleteSpace V] in
theorem fiber_comp (A : F →L[ℝ] H) (B : H →L[ℝ] V) (u : Column n F) :
    B.compLpL 2 volume (A.compLpL 2 volume u) = (B.comp A).compLpL 2 volume u := by
  apply Lp.ext
  filter_upwards [B.coeFn_compLpL (A.compLpL 2 volume u),A.coeFn_compLpL u,
    (B.comp A).coeFn_compLpL u] with x hb ha hc
  rw [hb,ha,hc,comp_apply]

/-- The two actions of a spectator multiplier agree under the inclusion.
It acts on the transverse part in its form norm and on the tag gradients in L². -/
def transverseMask (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) : energyGraph n I :=
  energyOf I (A.compLpL 2 volume (energyTransverse I w))
    (fun j => K.compLpL 2 volume (energyGradient I j w)) (by
      rw [fiber_comp,compat,← fiber_comp]
      exact weakGradient_fiber K _ _ (energyValue_gradient I w))

omit [CompleteSpace F] in
theorem transverseMask_transverse (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) :
    energyTransverse I (transverseMask I A K compat w) = A.compLpL 2 volume (energyTransverse I w) := rfl

omit [CompleteSpace F] in
theorem transverseMask_value (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) :
    energyValue I (transverseMask I A K compat w) = K.compLpL 2 volume (energyValue I w) := by
  change I.compLpL 2 volume (A.compLpL 2 volume (energyTransverse I w)) =
    K.compLpL 2 volume (I.compLpL 2 volume (energyTransverse I w))
  rw [fiber_comp,fiber_comp,compat]


omit [CompleteSpace F] in
/-- A compatible transverse multiplier acts on each Cartesian gradient row by its kinetic fibre map.
-/
theorem transverseMask_gradient (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A = K.comp I) (w : energyGraph n I) (j : Fin n) :
    energyGradient I j (transverseMask I A K compat w) = K.compLpL 2 volume (energyGradient I j w) :=
  gradientRow_energyRows _ _ j

end ThermalCrystals.Ground.LiftRegularity
