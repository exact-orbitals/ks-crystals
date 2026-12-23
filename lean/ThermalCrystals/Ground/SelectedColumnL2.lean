module

public import ThermalCrystals.Ground.SelectedColumnMask
public import ThermalCrystals.Ground.OneHoleNuclearJetRegularity

/-!
# Single selection as a continuous linear map into `L²(Cell; K)`

`selectionL2 S hn : ColumnSpace S n →L[ℂ] Lp (ColumnSpace' S m) 2 (cellMeasure S)` with
`selectionL2 S hn v =ᵐ holdOneMoreL2 S hn v` and `‖selectionL2 S hn v‖ ≤ √n ‖v‖`. It commutes with
Bochner integrals and limits, and so with the averages whose limit as `X → 0` defines the trace.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace ThermalCrystals.Ground

variable (S : Lattice) {n m : ℕ} (hn : n = m + 1)

theorem holdOneMoreL2_add_ae (v w : ColumnSpace S n) :
    ∀ᵐ y ∂cellMeasure S,
      holdOneMoreL2 S hn (v + w) y = holdOneMoreL2 S hn v y + holdOneMoreL2 S hn w y := by
  filter_upwards [ae_memLp_holdOneMoreFun S hn v, ae_memLp_holdOneMoreFun S hn w,
    ae_memLp_holdOneMoreFun S hn (v + w),
    ae_holdOneMore (S := S) hn (P := fun q => (v + w) q = v q + w q) (Lp.coeFn_add v w)]
    with y hv hw hvw hadd
  apply Lp.ext
  filter_upwards [coeFn_curryL2 hvw, coeFn_curryL2 hv, coeFn_curryL2 hw,
    Lp.coeFn_add (holdOneMoreL2 S hn v y) (holdOneMoreL2 S hn w y), hadd]
    with p h1 h2 h3 h4 h5
  unfold holdOneMoreL2 at h4 ⊢
  rw [h1, h4, Pi.add_apply, h2, h3]
  simp only [holdOneMoreFun]
  rw [h5, mul_add]

theorem lintegral_eNorm_sq_holdOneMoreL2_le (v : ColumnSpace S n) :
    ∫⁻ y, ‖holdOneMoreL2 S hn v y‖ₑ ^ 2 ∂cellMeasure S ≤ (n : ℝ≥0∞) * ‖v‖ₑ ^ 2 := by
  have hmeas : StronglyMeasurable (Function.uncurry (holdOneMoreFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_holdOneMore hn))
  rw [← Ground.lintegral_eNorm_sq_holdOneMoreFun S hn v]
  exact lintegral_eNorm_sq_curryL2_le hmeas

theorem norm_toLp_holdOneMoreL2_le (v : ColumnSpace S n) :
    ‖(memLp_holdOneMoreL2 S hn v).toLp (holdOneMoreL2 S hn v)‖ ≤ Real.sqrt n * ‖v‖ := by
  have hmem := memLp_holdOneMoreL2 S hn v
  have hE : eLpNorm (holdOneMoreL2 S hn v) 2 (cellMeasure S) ^ (2 : ℝ) ≤
      (n : ℝ≥0∞) * ‖v‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hmem.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
    simpa using lintegral_eNorm_sq_holdOneMoreL2_le S hn v
  rw [Lp.norm_toLp]
  have hfin : eLpNorm (holdOneMoreL2 S hn v) 2 (cellMeasure S) ≠ ∞ := hmem.eLpNorm_ne_top
  have hsq : (eLpNorm (holdOneMoreL2 S hn v) 2 (cellMeasure S)).toReal ^ 2 ≤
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
    { toFun := fun v => (memLp_holdOneMoreL2 S hn v).toLp (holdOneMoreL2 S hn v)
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (holdOneMoreL2_add_ae S hn v w)
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_holdOneMoreL2_smul S hn a v) }
    (Real.sqrt n) fun v => norm_toLp_holdOneMoreL2_le S hn v

theorem selectionL2_coe (v : ColumnSpace S n) :
    selectionL2 S hn v =ᵐ[cellMeasure S] holdOneMoreL2 S hn v :=
  (memLp_holdOneMoreL2 S hn v).coeFn_toLp

end ThermalCrystals.Ground
