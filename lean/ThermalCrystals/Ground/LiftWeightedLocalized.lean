import ThermalCrystals.Ground.LiftWeightedSuccessor

/-! # Local squared-mask recovery with the physical chart commutator -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H V Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem weightedFlux_cut (A : F →L[ℝ] F) (P : F →L[ℝ] V) (χ : Cutoff n) (S : Column n V) :
    weightedFlux A P (cutColumn χ S)=cutColumn χ (weightedFlux A P S) := by
  simp only [weightedFlux,cutColumn_compLp]

theorem chartError_masked (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (χ : Cutoff n) (w : energyGraph n I) :
    K.compLpL 2 volume (chartError I χ w)=chartError I χ (transverseMask I A K compat w) := by
  simp only [chartError,map_sum,map_add,map_smul,cutColumn_compLp,transverseMask_gradient,transverseMask_value]

/-- On the smaller chart the actual masked derivative lies in the mixed graph.
Every term on the right occurs at the preceding level: the masked L² source,
localized weighted flux and its derivative, the physical IMS multiplier and
the first- and second-cutoff terms of the masked solution. -/
theorem localized_successor_on_squared_mask (I : F →L[ℝ] H) (P : F →L[ℝ] V)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (E : H →L[ℝ] Y)
    (compat : I.comp A=K.comp I) (sym : K.toLinearMap.IsSymmetric)
    (ims : ∀ v : F, ‖A v‖^2 ≤ inner ℝ v (A (A v))+‖E (I v)‖^2)
    (χ : Cutoff n) (w : energyGraph n I) (G : Column n H) (S : Column n V) (dS : Fin n → Column n F)
    (weakχ : HasHilbertWeakGradientN (cutColumn χ (weightedFlux A P S)) (fun j => dS j))
    (eqn : ∀ t : energyGraph n I,
      let θ := transverseMask I A K compat (transverseMask I A K compat t)
      inner ℝ w (cutEnergy I χ θ) = inner ℝ G (energyValue I (cutEnergy I χ θ))+
        inner ℝ S (P.compLpL 2 volume (energyTransverse I (cutEnergy I χ θ)))) (i : Fin n) :
    ∃ z : energyGraph n I, energyValue I z=cutColumn χ (K.compLpL 2 volume (energyGradient I i w)) ∧
      ‖z‖ ≤ Real.sqrt 2*(‖cutColumn χ (K.compLpL 2 volume G)‖ + ‖chartError I χ (transverseMask I A K compat w)‖) +
        ‖dS i‖ +
        (‖cutColumn (cutDeriv i χ) (E.compLpL 2 volume (energyValue I w))‖+
         ‖cutColumn χ (E.compLpL 2 volume (energyGradient I i w))‖) +
        ‖cutEnergy I (cutDeriv i χ) (transverseMask I A K compat w)‖ := by
  rw [← weightedFlux_cut] at weakχ
  obtain ⟨z,hz,hC⟩ := weighted_energy_successor_on_squared_mask I P A K E compat sym ims (cutEnergy I χ w)
    (cutColumn χ G-chartError I χ w) (cutColumn χ S) _ weakχ (fun t => localized_energy_equation_at I P χ w G S _ (eqn t)) i
  let prev := cutEnergy I (cutDeriv i χ) (transverseMask I A K compat w)
  refine ⟨z-prev,?_,?_⟩
  · simp only [map_sub,hz,cutEnergy_gradient,map_add,cutColumn_compLp,prev,cutEnergy_value,
      transverseMask_value,add_sub_cancel_left]
  · apply (norm_sub_le _ _).trans
    apply add_le_add _ le_rfl
    apply hC.trans
    simp only [map_sub,cutColumn_compLp,chartError_masked I A K compat,cutEnergy_gradient,map_add]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.sqrt_nonneg _)) le_rfl) (norm_add_le _ _)

end ThermalCrystals.Ground.LiftRegularity
