import Mathlib.Analysis.Calculus.Taylor

/-! # Taylor expansion on a joint tag-position chart -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Taylor polynomial evaluated on the actual displacement, with all slots
of the joint Fréchet derivative in the same direction. -/
def jointChartTaylor (F : E → V) (p : ℕ) (z h : E) : V :=
  ∑ j ∈ Finset.range (p+1), (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F z (fun _ => h)

/-- A bound on the derivative throughout the chart controls the actual Taylor
remainder between any two positions whose joining segment lies in the chart. -/
theorem jointChartTaylor_remainder {F : E → V} {R K : ℝ} {p : ℕ} {z h : E}
    (smooth : ContDiffOn ℝ ∞ F (ball 0 R))
    (bound : ∀ y ∈ ball 0 R, ‖iteratedFDeriv ℝ (p+1) F y‖ ≤ K)
    (hz : z ∈ ball 0 R) (hend : z+h ∈ ball 0 R) :
    ‖F (z+h) - jointChartTaylor F p z h‖ ≤ K * ‖h‖^(p+1) / p.factorial := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight h
  let G (v : E) := F (z+v)
  let U : Set E := (fun v : E => z+v) ⁻¹' ball 0 R
  let f := G ∘ L
  have op : IsOpen U := isOpen_ball.preimage (continuous_const.add continuous_id)
  have opL : IsOpen (L ⁻¹' U) := op.preimage L.continuous
  have gs : ContDiffOn ℝ ∞ G U := smooth.comp (contDiff_const.add contDiff_id).contDiffOn
    (fun _ ha => ha)
  have seg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t ∈ U := by
    have hh := convex_ball (0 : E) R hz hend (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    change z + t • h ∈ ball 0 R
    have e : (1-t) • z + t • (z+h) = z + t • h := by
      rw [sub_smul, one_smul, smul_add]
      abel
    exact e ▸ hh
  have reg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ f t :=
    (gs.comp_continuousLinearMap L).contDiffAt (opL.mem_nhds (seg t ht))
  have line (j : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j f (Icc 0 1) t = iteratedFDeriv ℝ j F (z+L t) (fun _ => h) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((reg t ht).of_le (by exact_mod_cast le_top)) ht, iteratedDeriv_eq_iteratedFDeriv]
    have eqn := L.iteratedFDerivWithin_comp_right gs op.uniqueDiffOn opL.uniqueDiffOn
      (seg t ht) (i := j) (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen j opL (seg t ht),
      iteratedFDerivWithin_of_isOpen j op (seg t ht)] at eqn
    rw [show f = G ∘ L from rfl, eqn, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      show G = fun v => F (z+v) from rfl, iteratedFDeriv_comp_add_left]
    simp [L]
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (p+1) f (Icc 0 1) t‖ ≤ K * ‖h‖^(p+1) := by
    rw [line _ t ht]
    exact ((iteratedFDeriv ℝ (p+1) F (z+L t)).le_opNorm (fun _ => h)).trans
      (by simpa using mul_le_mul_of_nonneg_right (bound _ (seg t ht)) (pow_nonneg (norm_nonneg h) (p+1)))
  have hTaylor := taylor_mean_remainder_bound (n := p)
    (fun t ht => ((reg t ht).of_le (by exact_mod_cast le_top)).contDiffWithinAt)
    (right_mem_Icc.mpr zero_le_one) hC
  rw [taylor_within_apply] at hTaylor
  simpa [jointChartTaylor, line _ 0 (left_mem_Icc.mpr zero_le_one), f, G, L] using hTaylor

end ThermalCrystals.Ground
