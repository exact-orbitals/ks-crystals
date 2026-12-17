import ThermalCrystals.Ground.LiftRadialDriftColumnGradient
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # A uniform first derivative budget for a localized Coulomb direction -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
open private coefficient_sq_le coeff_measurable from ThermalCrystals.Ground.LiftDriftSubcritical
open private driftTerm_memLp from ThermalCrystals.Ground.LiftDriftCommutator
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-- The signed derivative of a localized direction times a column is paid only
by its ambient H¹ derivatives. Both coefficients precede the choice of state. -/
theorem radial_drift_derivative_budget (hn : 2<n) (κ : ℝ) (j i : Fin n)
    (u : Column n H) (du : Fin n → Column n H) (weak : HasHilbertWeakGradientN u (fun k => du k)) :
    let a := liftDriftComponent κ j
    let g := fun x => hardyCartesianDerivative a [i] x • u x + a x • du i x
    ‖jetColumn g‖ ≤ Real.sqrt ((liftDriftConstant κ j [i])^2 *
      ((2/((n:ℝ)-2))^2 * ∑ k, ‖du k‖^2)) + liftDriftConstant κ j [] * ‖du i‖ := by
  intro a g
  let : Nonempty (Fin n) := ⟨j⟩
  let f := fun x => hardyCartesianDerivative a [i] x • u x
  let t := fun x => a x • du i x
  have hardy := hilbert_hardy_first_integral hn (Lp.memLp u) (fun k => Lp.memLp (du k)) weak
  have point := (liftDriftComponent_derivative_bound κ j [i]).choose_spec.2
  have mf : MemLp f 2 volume := by
    apply driftTerm_memLp (p:=1) (C:=liftDriftConstant κ j [i])
      (coeff_measurable κ j [i] (by omega)) (Lp.memLp u).aestronglyMeasurable
    · exact (volume.ae_ne (0:Space n)).mono fun x hx => by simpa only [liftDriftConstant, List.length_singleton] using point x hx
    · simpa using hardy.1
  have mt : MemLp t 2 volume := (liftDriftComponent_memLp_top hn κ j).smul (Lp.memLp (du i))
  have upper : (∫ x, ‖f x‖^2) ≤ (liftDriftConstant κ j [i])^2 * (∫ x, ‖u x‖^2 * ‖x‖^(-(2:ℝ))) := by
    rw [←integral_const_mul]
    apply integral_mono_ae (mf.integrable_norm_pow (by norm_num)) (hardy.1.const_mul _)
    exact (volume.ae_ne (0:Space n)).mono fun x hx => by simpa [f,a] using coefficient_sq_le κ j [i] (⇑u) hx
  have sqcol (v : Column n H) : (∫ x, ‖v x‖^2) = ‖v‖^2 := by
    simpa [jetColumn,Lp.memLp] using (column_norm_sq (Lp.memLp v)).symm
  have hf := le_trans upper (mul_le_mul_of_nonneg_left hardy.2 (sq_nonneg (liftDriftConstant κ j [i])))
  simp_rw [sqcol] at hf
  rw [←column_norm_sq mf] at hf
  have ht : ‖jetColumn t‖ ≤ liftDriftConstant κ j [] * ‖du i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [jetColumn_ae mt,volume.ae_ne (0:Space n)] with x eq hx
    have p := (liftDriftComponent_derivative_bound κ j []).choose_spec.2 x hx
    rw [eq,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [a,hardyCartesianDerivative,liftDriftConstant] using p) (norm_nonneg _)
  have add : jetColumn g = jetColumn f + jetColumn t := by
    apply Lp.ext
    filter_upwards [jetColumn_ae (mf.add mt),jetColumn_ae mf,jetColumn_ae mt,Lp.coeFn_add (jetColumn f) (jetColumn t)]
      with x e m n b
    exact e.trans (by simp only [b,Pi.add_apply,m,n])
  rw [add]
  exact (norm_add_le ..).trans (add_le_add (Real.le_sqrt_of_sq_le hf) ht)

end ThermalCrystals.Ground.LiftRegularity
