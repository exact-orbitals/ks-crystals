import ThermalCrystals.FlowTorus
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Pi

/-! Change of variables for periodic flows, including the physical configuration measure. -/

open MeasureTheory Set Function Filter Topology
open scoped ENNReal BigOperators

noncomputable section

namespace ThermalCrystals.Flow

private def shiftHom : (Fin 3 → ℤ) →+ Reduced where
  toFun := intShift
  map_zero' := by ext i; rfl
  map_add' m n := by ext i; exact Int.cast_add _ _

local instance : AddAction (Fin 3 → ℤ) Reduced := AddAction.compHom Reduced shiftHom

private theorem vadd_eq (m : Fin 3 → ℤ) (x : Reduced) : m +ᵥ x = intShift m + x := rfl

local instance : MeasurableConstVAdd (Fin 3 → ℤ) Reduced :=
  ⟨fun m => by simp only [vadd_eq]; exact measurable_const.add measurable_id⟩

local instance : VAddInvariantMeasure (Fin 3 → ℤ) Reduced volume where
  measure_preimage_vadd m s hs := by
    simpa only [vadd_eq] using (measurePreserving_add_left volume (intShift m)).measure_preimage hs.nullMeasurableSet

private theorem cube_injOn : InjOn toCell (halfOpenCube 0) := by
  intro x hx y hy he
  funext i
  have hxi : x i ∈ Ico (0 : ℝ) (0+1) := by simpa [halfOpenCube] using hx i (mem_univ i)
  have hyi : y i ∈ Ico (0 : ℝ) (0+1) := by simpa [halfOpenCube] using hy i (mem_univ i)
  exact AddCircle.injOn_coe_Ico (1 : ℝ) 0 hxi hyi (congrFun he i)

private theorem unique_shift_cube (x : Reduced) : ∃! m : Fin 3 → ℤ, m +ᵥ x ∈ halfOpenCube 0 := by
  let k (i : Fin 3) := -toIcoDiv (show (0 : ℝ) < 1 by norm_num) 0 (x i)
  have hk : k +ᵥ x ∈ halfOpenCube 0 := by
    intro i _
    simpa [k, vadd_eq, intShift, toIcoMod, sub_eq_add_neg, add_comm] using
      toIcoMod_mem_Ico' (show (0 : ℝ) < 1 by norm_num) (x i)
  refine ⟨k, hk, fun m hm => ?_⟩
  have hT (j : Fin 3 → ℤ) : toCell (j +ᵥ x) = toCell x := by rw [vadd_eq, add_comm, toCell_add_int]
  have he : m +ᵥ x = k +ᵥ x := cube_injOn hm hk ((hT m).trans (hT k).symm)
  funext i
  have hi : (m i : ℝ) + x i = (k i : ℝ) + x i := congrFun he i
  exact Int.cast_injective (add_right_cancel hi)

private theorem cube_fundamental : IsAddFundamentalDomain (Fin 3 → ℤ)
    (halfOpenCube 0) (volume : Measure Reduced) :=
  IsAddFundamentalDomain.mk' (measurableSet_halfOpenCube _).nullMeasurableSet unique_shift_cube

private theorem imageCube_fundamental (F : PeriodicFlow) (t : ℝ) :
    IsAddFundamentalDomain (Fin 3 → ℤ) (F.evol.map t '' halfOpenCube 0) (volume : Measure Reduced) := by
  obtain ⟨K, hK⟩ := F.lipschitz
  let e := F.evol.homeomorph hK t
  apply IsAddFundamentalDomain.mk'
  · exact ((e.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_halfOpenCube _)) : MeasurableSet (F.evol.map t '' halfOpenCube 0)).nullMeasurableSet
  · intro x
    have hmem (m : Fin 3 → ℤ) : m +ᵥ x ∈ F.evol.map t '' halfOpenCube 0 ↔
        m +ᵥ F.evol.map (-t) x ∈ halfOpenCube 0 := by
      change m +ᵥ x ∈ e '' halfOpenCube 0 ↔ _
      rw [e.image_eq_preimage_symm]
      change F.evol.map (-t) (m +ᵥ x) ∈ halfOpenCube 0 ↔ _
      rw [vadd_eq, add_comm (intShift m), F.shift, add_comm (F.evol.map (-t) x), ← vadd_eq]
    simpa only [hmem] using unique_shift_cube (F.evol.map (-t) x)

theorem PeriodicFlow.lintegral_cell (F : PeriodicFlow) (t : ℝ) (g : Cell → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ q, ENNReal.ofReal (F.cellJac t q) * g (F.cellMap t q) ∂μcell) =
      ∫⁻ q, g q ∂μcell := by
  obtain ⟨K, hK⟩ := F.lipschitz
  let B := halfOpenCube (0 : Fin 3 → ℤ)
  let e := F.evol.homeomorph hK t
  have hc := measurePreserving_toCell_halfOpenCube (0 : Fin 3 → ℤ)
  calc
    _ = ∫⁻ x in B, ENNReal.ofReal (F.jac t x) * g (toCell (F.evol.map t x)) := by
      have hm : Measurable (fun q => ENNReal.ofReal (F.cellJac t q) * g (F.cellMap t q)) :=
        (F.cellJac_continuous t).measurable.ennreal_ofReal.mul
          (hg.comp (F.cellMap_continuous t).measurable)
      simpa only [F.cellJac_apply, F.cellMap_apply] using (hc.lintegral_comp hm).symm
    _ = ∫⁻ x in F.evol.map t '' B, g (toCell x) := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_halfOpenCube _)
        (fun x _ => ((F.evol.smooth_at_time t).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
        e.injective.injOn]
      change (∫⁻ x in B, ENNReal.ofReal (F.jac t x) * g (toCell (F.evol.map t x))) =
        ∫⁻ x in B, ENNReal.ofReal |F.jac t x| * g (toCell (F.evol.map t x))
      simp only [abs_of_pos (F.jac_pos t _)]
    _ = ∫⁻ x in B, g (toCell x) :=
      (imageCube_fundamental F t).setLIntegral_eq cube_fundamental _ fun m x => by
        rw [vadd_eq, add_comm, toCell_add_int]
    _ = _ := hc.lintegral_comp hg

end ThermalCrystals.Flow
