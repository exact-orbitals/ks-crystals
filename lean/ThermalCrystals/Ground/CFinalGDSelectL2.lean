import ThermalCrystals.Ground.CFinalGDSelect
import ThermalCrystals.Ground.OneHoleNuclearJetProp

/-!
# Single selection as a continuous linear map into `L²(Cell; K)`

`selectionL2 S hn : ColumnSpace S n →L[ℂ] Lp (ColumnSpace' S m) 2 (cellMeasure S)` with
`selectionL2 S hn v =ᵐ singleSelection S hn v` and `‖selectionL2 S hn v‖ ≤ √n ‖v‖`. It commutes with
Bochner integrals and limits, which is what passes the `X → 0` averages defining the free
coefficient through the selection.
-/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

variable (S : Lattice) {n m : ℕ} (hn : n = m + 1)

theorem singleSelection_add_ae (v w : ColumnSpace S n) :
    ∀ᵐ y ∂cellMeasure S,
      singleSelection S hn (v + w) y = singleSelection S hn v y + singleSelection S hn w y := by
  filter_upwards [ae_memLp_singleSelectionFun S hn v, ae_memLp_singleSelectionFun S hn w,
    ae_memLp_singleSelectionFun S hn (v + w),
    ae_singleSelectionMap (S := S) hn (P := fun q => (v + w) q = v q + w q) (Lp.coeFn_add v w)]
    with y hv hw hvw hadd
  apply Lp.ext
  filter_upwards [coeFn_curryL2 hvw, coeFn_curryL2 hv, coeFn_curryL2 hw,
    Lp.coeFn_add (singleSelection S hn v y) (singleSelection S hn w y), hadd]
    with p h1 h2 h3 h4 h5
  unfold singleSelection at h4 ⊢
  rw [h1, h4, Pi.add_apply, h2, h3]
  simp only [singleSelectionFun]
  rw [h5, mul_add]

theorem singleSelection_smul_ae (a : ℂ) (v : ColumnSpace S n) :
    ∀ᵐ y ∂cellMeasure S, singleSelection S hn (a • v) y = a • singleSelection S hn v y := by
  filter_upwards [ae_memLp_singleSelectionFun S hn v, ae_memLp_singleSelectionFun S hn (a • v),
    ae_singleSelectionMap (S := S) hn (P := fun q => (a • v) q = a • v q) (Lp.coeFn_smul a v)]
    with y hv hav hsm
  apply Lp.ext
  filter_upwards [coeFn_curryL2 hav, coeFn_curryL2 hv,
    Lp.coeFn_smul a (singleSelection S hn v y), hsm] with p h1 h2 h3 h4
  unfold singleSelection at h3 ⊢
  rw [h1, h3, Pi.smul_apply, h2]
  simp only [singleSelectionFun, smul_eq_mul]
  rw [h4, smul_eq_mul]
  ring

theorem lintegral_eNorm_sq_singleSelection_le (v : ColumnSpace S n) :
    ∫⁻ y, ‖singleSelection S hn v y‖ₑ ^ 2 ∂cellMeasure S ≤ (n : ℝ≥0∞) * ‖v‖ₑ ^ 2 := by
  have hmeas : StronglyMeasurable (Function.uncurry (singleSelectionFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_singleSelectionMap hn))
  rw [← Ground.lintegral_eNorm_sq_singleSelectionFun S hn v]
  exact lintegral_eNorm_sq_curryL2_le hmeas

theorem norm_toLp_singleSelection_le (v : ColumnSpace S n) :
    ‖(memLp_singleSelection S hn v).toLp (singleSelection S hn v)‖ ≤ Real.sqrt n * ‖v‖ := by
  have hmem := memLp_singleSelection S hn v
  have hE : eLpNorm (singleSelection S hn v) 2 (cellMeasure S) ^ (2 : ℝ) ≤
      (n : ℝ≥0∞) * ‖v‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmem.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
    simpa using lintegral_eNorm_sq_singleSelection_le S hn v
  rw [Lp.norm_toLp]
  have hfin : eLpNorm (singleSelection S hn v) 2 (cellMeasure S) ≠ ∞ := hmem.eLpNorm_ne_top
  have hsq : (eLpNorm (singleSelection S hn v) 2 (cellMeasure S)).toReal ^ 2 ≤
      (n : ℝ) * ‖v‖ ^ 2 := by
    have h1 := ENNReal.toReal_mono (by
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
        (ENNReal.pow_ne_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top))) hE
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm,
      ENNReal.toReal_natCast] at h1
    exact_mod_cast h1
  have hr : (Real.sqrt n * ‖v‖) ^ 2 = (n : ℝ) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hr ▸ hsq)

/-- **Single selection into `L²(Cell; K)`.** -/
def selectionL2 : ColumnSpace S n →L[ℂ] Lp (ColumnSpace' S m) 2 (cellMeasure S) :=
  LinearMap.mkContinuous
    { toFun := fun v => (memLp_singleSelection S hn v).toLp (singleSelection S hn v)
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (singleSelection_add_ae S hn v w)
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (singleSelection_smul_ae S hn a v) }
    (Real.sqrt n) fun v => norm_toLp_singleSelection_le S hn v

theorem selectionL2_coe (v : ColumnSpace S n) :
    selectionL2 S hn v =ᵐ[cellMeasure S] singleSelection S hn v :=
  (memLp_singleSelection S hn v).coeFn_toLp

end ThermalCrystals.Ground
