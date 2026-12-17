import ThermalCrystals.Ground.LiftColumnCut
import ThermalCrystals.Ground.LiftSecondTagForm

/-! # The same transverse cutoff on values and energy graphs -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
variable {m n : ℕ} {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The cutoff acts boundedly in the complete mixed graph, with the actual
Leibniz derivatives from the weak-gradient calculus. -/
def tagCutEnergyMap (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m) :
    energyGraph m I →L[ℝ] energyGraph m I := by
  let T : energyGraph m I →ₗ[ℝ] energyGraph m I :=
    { toFun := cutEnergy I χ
      map_add' := fun u v => energyValue_injective I inj (by
        simp only [map_add,cutEnergy_value,←tagCutMap_apply])
      map_smul' := fun t u => energyValue_injective I inj (by
        simp only [map_smul,cutEnergy_value,←tagCutMap_apply,RingHom.id_apply]) }
  let b := ‖(χ : Space m →ᵇ ℝ)‖
  let c := fun j => ‖(cutDeriv j χ : Space m →ᵇ ℝ)‖
  refine T.mkContinuous (b*‖energyTransverse (n:=m) I‖+
    ∑ j, (c j*‖energyValue (n:=m) I‖+b*‖energyGradient (n:=m) I j‖)) (fun w => ?_)
  change ‖cutEnergy I χ w‖≤_
  rw [add_mul,Finset.sum_mul]
  simp_rw [add_mul,mul_assoc]
  calc _ ≤ _ := cutEnergy_norm I χ w
       _ ≤ _ := by
         apply add_le_add
         · exact mul_le_mul_of_nonneg_left ((energyTransverse I).le_opNorm w) (norm_nonneg _)
         · apply Finset.sum_le_sum
           intro j _
           exact add_le_add (mul_le_mul_of_nonneg_left ((energyValue I).le_opNorm w) (norm_nonneg _))
             (mul_le_mul_of_nonneg_left ((energyGradient I j).le_opNorm w) (norm_nonneg _))

theorem tagCutEnergyMap_apply (I : F →L[ℝ] H) (inj : Function.Injective I) (χ : Cutoff m) (w : energyGraph m I) :
    tagCutEnergyMap I inj χ w=cutEnergy I χ w := rfl

open ContinuousLinearMap

/-- A bounded map for the old X cutoff commutator. -/
def topZeroChartErrorMap (I : F →L[ℝ] H) (χ : Cutoff n) :
    energyGraph n I →L[ℝ] Column n H :=
  ∑ j, ((tagCutMap (cutDeriv j χ)).comp (energyGradient I j) +
    (1 / 2 : ℝ) • (tagCutMap (cutDeriv j (cutDeriv j χ))).comp (energyValue I))

theorem topZeroChartErrorMap_apply (I : F →L[ℝ] H) (χ : Cutoff n) (u : energyGraph n I) :
    topZeroChartErrorMap I χ u = chartError I χ u := by
  simp only [topZeroChartErrorMap, sum_apply, add_apply, comp_apply, smul_apply,
    tagCutMap_apply, chartError]

end ThermalCrystals.Ground.LiftRegularity
