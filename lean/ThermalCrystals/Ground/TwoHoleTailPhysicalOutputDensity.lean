import ThermalCrystals.Ground.TwoHoleTailAssemblyPadPays
import ThermalCrystals.Ground.GenericAngularSupportedFibre
import ThermalCrystals.Ground.TwoHoleDifferenceQuotientLimit

/-! Read one regularized T1 density in the physical product space.
The kinetic norm uses the full transverse fibre and the form norm
uses the fine carrier. A single factor B accounts for the squared
norm change to the statement carrier on the output plateau. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.ColumnEngine

open TransverseDomain

local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure (Phys × Phys))

variable {K Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

private theorem output_slice (u : Lp K 2 μ) (v : Lp Q 2 μ) (x : Phys)
    {B : ℝ} (hB : 0 ≤ B) :
    (∫⁻ y, ENNReal.ofReal (‖u y‖^2 / ‖x‖^2 + B * ‖v y‖^2) ∂μ) =
      ENNReal.ofReal (‖u‖^2 / ‖x‖^2 + B * ‖v‖^2) := by
  have hi : Integrable (fun y => ‖u y‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hj : Integrable (fun y => ‖v y‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)
  let f := fun y => ‖u y‖^2 / ‖x‖^2
  let g := fun y => B * ‖v y‖^2
  have fi : Integrable f μ := hi.div_const _
  have gi : Integrable g μ := hj.const_mul B
  have sum : Integrable (fun y => f y + g y) μ := fi.add gi
  have hn : 0 ≤ᵐ[μ] fun y => f y + g y :=
    ae_of_all _ fun _ => add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hB (sq_nonneg _))
  refine (ofReal_integral_eq_lintegral_ofReal sum hn).symm.trans ?_
  apply congrArg ENNReal.ofReal
  have left : (∫ y, f y ∂μ) = ‖u‖^2 / ‖x‖^2 := by
    unfold f
    rw [integral_div, DifferenceQuotientLimit.integral_norm_sq u]
  have right : (∫ y, g y ∂μ) = B * ‖v‖^2 := by
    unfold g
    rw [integral_const_mul, DifferenceQuotientLimit.integral_norm_sq v]
  exact (integral_add fi gi).trans (congrArg₂ (· + ·) left right)

variable {Y : Set Phys} {mY : MeasurableSet Y} {k : ℕ} {a δ B C : ℝ}
    {A : AngularEnergyFibre (Lp K 2 μ) (supported Q mY) 3}

private theorem output_cost (D : AngularEnergySection A k a δ) (hB : 0 ≤ B) (cap : D.energy ≤ C) :
    D.invEnergy + B * D.formEnergy ≤ max 1 B * C := by
  have x : 0 ≤ D.xEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have y : 0 ≤ D.yEnergy := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have i : 0 ≤ D.invEnergy := integral_nonneg fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have f : 0 ≤ D.formEnergy := integral_nonneg fun _ => sq_nonneg _
  have both : D.invEnergy + D.formEnergy ≤ C := by
    unfold AngularEnergySection.energy at cap
    linarith only [x, y, cap]
  calc
    _ ≤ max 1 B * D.invEnergy + max 1 B * D.formEnergy :=
      add_le_add (le_mul_of_one_le_left i (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) f)
    _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left both (hB.trans (le_max_right _ _))

/-- Pointwise comparison is only needed on the two balls. No
measurability of a varying choice of fine form sections is used. -/
theorem physical_output_density [TopologicalSpace.SeparableSpace (Lp K 2 μ)]
    (D : AngularEnergySection A k a δ) (hB : 0 ≤ B) (cap : D.energy ≤ C)
    (r s : ℝ) (f : Phys × Phys → ℝ) (mf : AEMeasurable f ν)
    (bound : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ ball (0:Phys) r → y ∈ ball (0:Phys) s →
      f (x,y) ≤ ‖D.weighted x y‖^2 / ‖x‖^2 + B * ‖(D.formRep x).val y‖^2) :
    (∫⁻ z in ball (0:Phys) r ×ˢ ball (0:Phys) s, ENNReal.ofReal (f z) ∂ν) ≤
      ENNReal.ofReal (max 1 B * C) := by
  let X := ball (0:Phys) r
  let Y₀ := ball (0:Phys) s
  have product : (ν).restrict (X ×ˢ Y₀) = ((μ).restrict X).prod ((μ).restrict Y₀) := by
    rw [Measure.volume_eq_prod Phys Phys, Measure.prod_restrict]
  have meas : AEMeasurable (fun z => ENNReal.ofReal (f z)) (((μ).restrict X).prod ((μ).restrict Y₀)) := by
    rw [← product]
    exact mf.ennreal_ofReal.mono_measure Measure.restrict_le_self
  have hi : Integrable (fun x => ‖D.weighted x‖^2 / ‖x‖^2) μ :=
    (localizedTail_hardy k D.u D.J _ D.weighted_mem D.dx_mem D.dx_weak).1
  have hf : Integrable (fun x => ‖D.formRep x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm D.form_mem.aestronglyMeasurable).mp D.form_mem
  let g := fun x => ‖D.weighted x‖^2 / ‖x‖^2 + B * ‖D.formRep x‖^2
  have hn : 0 ≤ᵐ[μ] g := ae_of_all _ fun _ =>
    add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg hB (sq_nonneg _))
  rw [product, lintegral_prod _ meas]
  calc
    _ ≤ ∫⁻ x in X, ENNReal.ofReal (g x) ∂μ := by
      apply lintegral_mono_ae
      apply (ae_restrict_iff' measurableSet_ball).2
      filter_upwards [bound] with x hx inside
      refine le_trans ?_ (output_slice (D.weighted x) (D.formRep x).val x hB).le
      refine le_trans ?_ (setLIntegral_le_lintegral Y₀ _)
      apply lintegral_mono_ae
      apply (ae_restrict_iff' measurableSet_ball).2
      exact hx.mono fun y hy inner => ENNReal.ofReal_le_ofReal (hy inside inner)
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μ := setLIntegral_le_lintegral X _
    _ = ENNReal.ofReal (D.invEnergy + B * D.formEnergy) := by
      have ig : Integrable g μ := hi.add (hf.const_mul B)
      rw [← ofReal_integral_eq_lintegral_ofReal ig hn]
      unfold g
      rw [integral_add hi (hf.const_mul B), integral_const_mul] <;> rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (output_cost D hB cap)

end ThermalCrystals.Ground.ColumnEngine
