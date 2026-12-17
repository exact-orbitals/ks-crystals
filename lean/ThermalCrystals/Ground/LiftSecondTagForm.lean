import ThermalCrystals.Ground.LiftPhysicalEnergyStep

/-! # Actual spectator-form and second-tag rows of the transverse graph -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n m : ℕ} {F H Y : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Injectivity of the spectator evaluation already implies injectivity of the
second-tag form evaluation, without a lower norm estimate. -/
theorem energyValue_injective (I : F →L[ℝ] H) (hinj : Function.Injective I) :
    Function.Injective (energyValue (n := m) I) := by
  intro u v h
  have tr : energyTransverse I u=energyTransverse I v := by
    apply Lp.ext
    change I.compLpL 2 volume (energyTransverse I u)=I.compLpL 2 volume (energyTransverse I v) at h
    filter_upwards [I.coeFn_compLpL (energyTransverse I u),I.coeFn_compLpL (energyTransverse I v)] with x e1 e2
    exact hinj ((e1.symm.trans (congrArg (fun t : Column m H => t x) h)).trans e2)
  have gr (j : Fin m) : energyGradient I j u=energyGradient I j v := by
    have a := difference_tendsto _ _ (energyValue_gradient I u) j
    have b := difference_tendsto _ _ (energyValue_gradient I v) j
    rw [h] at a
    exact tendsto_nhds_unique a b
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext tr
  apply WithLp.ofLp_injective 2
  funext j
  exact smul_right_injective _ (by positivity : Real.sqrt 2 ≠ 0) (gr j)

open private energy_norm_rows from ThermalCrystals.Ground.LiftChartEnergy

/-- A spectator multiplier induces a bounded map on the second-tag energy graph.
Its fixed-system norm is unnecessary in the squared-mask estimate. -/
def energyMaskMap (I : F →L[ℝ] H) (hinj : Function.Injective I)
    (A : F →L[ℝ] F) (K : H →L[ℝ] H) (compat : I.comp A=K.comp I) :
    energyGraph m I →L[ℝ] energyGraph m I := by
  let B := transverseMask (n := m) I A K compat
  let T : energyGraph m I →ₗ[ℝ] energyGraph m I := {
    toFun := B
    map_add' := fun u v => energyValue_injective I hinj (by simp [B,transverseMask_value,map_add])
    map_smul' := fun c v => energyValue_injective I hinj (by simp [B,transverseMask_value,map_smul]) }
  refine T.mkContinuous (‖A‖+(m:ℝ)*(‖K‖*Real.sqrt 2)) ?_
  intro w
  change ‖B w‖ ≤ _
  apply (energy_norm_rows I (B w)).trans
  simp only [B,transverseMask_transverse,transverseMask_gradient]
  have trans : ‖A.compLpL 2 volume (energyTransverse I w)‖ ≤ ‖A‖*‖w‖ :=
    (A.norm_compLp_le _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ w.val) (norm_nonneg _))
  have grad (j : Fin m) : ‖K.compLpL 2 volume (energyGradient I j w)‖ ≤ ‖K‖*(Real.sqrt 2*‖w‖) :=
    (K.norm_compLp_le _).trans (mul_le_mul_of_nonneg_left (((energyGradient I j).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (energyGradient_norm_le I j) (norm_nonneg _))) (norm_nonneg _))
  calc _ ≤ ‖A‖*‖w‖+∑ _j : Fin m, ‖K‖*(Real.sqrt 2*‖w‖) := add_le_add trans (Finset.sum_le_sum fun j _ => grad j)
       _ = _ := by simp; ring

end ThermalCrystals.Ground.LiftRegularity
