import ThermalCrystals.Ground.LiftSecondTagFormDomain
import ThermalCrystals.Ground.LiftSecondTagFlux

/-! # The undifferentiated physical y drift as a source in the lifted equation -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ENNReal Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The ordinary source left by the y gauge and the shift of the spectator
form: minus the signed y drift plus (C+ζ²/2) times the actual physical value. -/
def principalSecondTag (I : F →L[ℝ] H) (ζ C : ℝ) : energyGraph 3 I →L[ℝ] Column 3 H :=
  (C+ζ^2/2) • energyValue I -
    ∑ j : Fin 3, (secondTagDriftMap ζ j []).comp (energyGradient I j)

theorem principalSecondTag_ae (I : F →L[ℝ] H) (ζ C : ℝ) (w : energyGraph 3 I) :
    ⇑(principalSecondTag I ζ C w) =ᵐ[volume] fun y => (C+ζ^2/2) • energyValue I w y -
      ∑ j : Fin 3, liftDriftComponent ζ j y • energyGradient I j w y := by
  let a : Fin 3 → Column 3 H := fun j => secondTagDriftMap ζ j [] (energyGradient I j w)
  have s : principalSecondTag I ζ C w = (C+ζ^2/2) • energyValue I w - ∑ j, a j := by
    simp [principalSecondTag,a,sum_apply]
  rw [s]
  filter_upwards [Lp.coeFn_sub ((C+ζ^2/2) • energyValue I w) (∑ j, a j),
    Lp.coeFn_smul (C+ζ^2/2) (energyValue I w),Lp.coeFn_finsetSum Finset.univ a,
    ae_all_iff.mpr (fun j => secondTagDriftMap_ae ζ j [] (energyGradient I j w))] with y h1 h2 h3 h4
  simpa only [Pi.sub_apply,Pi.smul_apply,h2,h3,Finset.sum_apply,a,fun j => h4 j,List.length_nil,pow_zero,mul_one,
    hardyCartesianDerivative] using h1

private theorem principal_mask (I : F →L[ℝ] H) (A : F →L[ℝ] F) (K : H →L[ℝ] H)
    (compat : I.comp A=K.comp I) (ζ C : ℝ) (w : energyGraph 3 I) :
    principalSecondTag I ζ C (transverseMask I A K compat w)=K.compLpL 2 volume (principalSecondTag I ζ C w) := by
  simp only [principalSecondTag,sub_apply,smul_apply,sum_apply,comp_apply,
    transverseMask_value,transverseMask_gradient,map_sub,map_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => congrArg (fun L : Column 3 H →L[ℝ] Column 3 H => L (energyGradient I j w))
    (secondTagDriftMap_comm K ζ j []))

private theorem base_drift_norm (ζ : ℝ) (j : Fin 3) (v : Column 3 H) :
    ‖secondTagDriftMap ζ j [] v‖ ≤ |ζ| * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [secondTagDriftMap_ae ζ j [] v] with y hy
  simp only [hy,hardyCartesianDerivative,List.length_nil,pow_zero,mul_one,norm_smul,liftDriftComponent,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
  have h : ‖y‖⁻¹*|y j| ≤ 1 := by
    rw [←div_eq_inv_mul]
    exact div_le_one_of_le₀ (PiLp.norm_apply_le y j) (norm_nonneg y)
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h (abs_nonneg ζ)).trans_eq (mul_one _)) (norm_nonneg _)

end ThermalCrystals.Ground.LiftRegularity
