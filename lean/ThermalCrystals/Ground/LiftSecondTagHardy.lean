import ThermalCrystals.Ground.LiftSecondTagForm

/-! # The three-dimensional inverse-radius test for the second tag -/

noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem column_integral (v : Column 3 H) : (∫ y, ‖v y‖^2)=‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- The inverse radius acts on the true physical column in the second-tag graph.
Its norm estimate costs only the second-tag gradient, uniformly in the form. -/
theorem secondTag_hardy (I : F →L[ℝ] H) (w : energyGraph 3 I) :
    let v := fun y : Space 3 => ‖y‖⁻¹ • energyValue I w y
    MemLp v 2 volume ∧ ‖jetColumn v‖ ≤ Real.sqrt 8*‖w‖ := by
  intro v
  let J := physicalEnergyJet I (fun _ : List (Fin 3) => w)
  have jet : IsHilbertSobolevJet 1 J := physicalEnergyJet_sobolev I 0 _ (by simp)
  obtain ⟨hi,bound⟩ := hilbert_hardy_iterate_integral jet (by decide)
  have sq (y : Space 3) : ‖v y‖^2 = ‖J [] y‖^2 * ‖y‖^(-(2*((1:ℕ):ℝ))) := by
    change ‖‖y‖⁻¹ • energyValue I w y‖^2 = ‖energyValue I w y‖^2 * _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
    simp only [Nat.cast_one,mul_one,Real.rpow_neg (norm_nonneg y),Real.rpow_two,inv_pow,mul_pow]
    ring
  have hm : MemLp v 2 volume := (memLp_two_iff_integrable_sq_norm
    (measurable_norm.inv.aestronglyMeasurable.smul (Lp.memLp (energyValue I w)).aestronglyMeasurable)).2
      (hi.congr (Filter.Eventually.of_forall fun y => (sq y).symm))
  have val : ‖jetColumn v‖^2 = ∫ y, ‖J [] y‖^2 * ‖y‖^(-(2*((1:ℕ):ℝ))) := by
    rw [← column_integral]
    exact integral_congr_ae ((jetColumn_ae hm).mono fun y hy => (congrArg (fun h : H => ‖h‖^2) hy).trans (sq y))
  have grad : hardyJetIntegral J 1 [] = ∑ j : Fin 3, ‖energyGradient I j w‖^2 :=
    Finset.sum_congr rfl (fun j _ => column_integral _)
  have e := energy_inner I w w
  simp only [real_inner_self_eq_norm_sq] at e
  have hc : (hardyIterationConstant 3 1).toReal=4 := by norm_num [hardyIterationConstant]
  rw [← val,grad,hc] at bound
  refine ⟨hm,?_⟩
  have hsq : ‖jetColumn v‖^2 ≤ 8*‖w‖^2 := by nlinarith only [bound,e,sq_nonneg ‖energyTransverse I w‖]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by norm_num : (0:ℝ)≤8)] using Real.sqrt_le_sqrt hsq

private def inverseRadiusColumn (I : F →L[ℝ] H) (w : energyGraph 3 I) :=
  jetColumn (fun y : Space 3 => ‖y‖⁻¹ • energyValue I w y)

private theorem inverseRadiusColumn_ae (I : F →L[ℝ] H) (w : energyGraph 3 I) :
    ⇑(inverseRadiusColumn I w) =ᵐ[volume] fun y => ‖y‖⁻¹ • energyValue I w y :=
  jetColumn_ae (secondTag_hardy I w).1

/-- The canonical continuous test against a y-drift commutator, with its genuine
pointwise representative. -/
def secondTagHardyMap (I : F →L[ℝ] H) : energyGraph 3 I →L[ℝ] Column 3 H := by
  let L : energyGraph 3 I →ₗ[ℝ] Column 3 H := {
    toFun := inverseRadiusColumn I
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [inverseRadiusColumn_ae I (u+v),inverseRadiusColumn_ae I u,inverseRadiusColumn_ae I v,
        Lp.coeFn_add (energyValue I u) (energyValue I v),Lp.coeFn_add (inverseRadiusColumn I u) (inverseRadiusColumn I v)] with y e e₁ e₂ e₃ e₄
      simp only [e,e₄,Pi.add_apply,e₁,e₂,map_add,e₃,smul_add]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [inverseRadiusColumn_ae I (c • u),inverseRadiusColumn_ae I u,
        Lp.coeFn_smul c (energyValue I u),Lp.coeFn_smul c (inverseRadiusColumn I u)] with y e e₁ e₂ e₃
      simp only [RingHom.id_apply,e,e₃,Pi.smul_apply,e₁,map_smul,e₂,smul_comm c] }
  exact L.mkContinuous (Real.sqrt 8) (fun w => (secondTag_hardy I w).2)

theorem secondTagHardyMap_ae (I : F →L[ℝ] H) (w : energyGraph 3 I) :
    ⇑(secondTagHardyMap I w) =ᵐ[volume] fun y => ‖y‖⁻¹ • energyValue I w y :=
  inverseRadiusColumn_ae I w

theorem secondTagHardyMap_norm (I : F →L[ℝ] H) : ‖secondTagHardyMap I‖ ≤ Real.sqrt 8 :=
  (secondTagHardyMap I).opNorm_le_bound (Real.sqrt_nonneg _) fun w => (secondTag_hardy I w).2

end ThermalCrystals.Ground.LiftRegularity
