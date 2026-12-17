import ThermalCrystals.Ground.Pointwise

/-! A thinner first ball offsets the three powers of the receiver radius. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground.ThinTrace
open private slice_estimate from ThermalCrystals.Ground.Pointwise

theorem padded_radius {r h t : ℝ} (hr : 0 < r) (hh : 0 < h) (ht : 0 < t) (C : ℝ) :
    ∃ u > (0 : ℝ), u ≤ h ∧ u ≤ r ∧ C*u^3 ≤ t^2 * volume.real (ball (0 : Phys) h) := by
  let f := fun u : ℝ => C*u^3
  have hc : Continuous f := continuous_const.mul (continuous_id.pow 3)
  have hv : 0 < volume.real (ball (0 : Phys) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have vol : volume.real (ball (0 : Phys) h) =
      h^3 * volume.real (ball (0 : Phys) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hh,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [Phys,measureReal_def]
  have h0 : f 0 < t^2 * volume.real (ball (0 : Phys) h) := by
    rw [vol]
    simp only [f, zero_pow (by decide : 3 ≠ 0), mul_zero]
    positivity
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (gt_mem_nhds h0))
  let u := min (min h r) (a / 2)
  have hu : 0 < u := lt_min (lt_min hh hr) (half_pos ha)
  have hub : u ∈ ball (0 : ℝ) a := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hu]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha)
  exact ⟨u, hu, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), le_of_lt (sub hub)⟩

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
variable {d : ℕ}
local notation "X" => PartialWaveSpace d

set_option maxHeartbeats 600000 in
theorem padded_average {u h b t : ℝ} (hu : 0 < u) (hh : 0 < h)
    (uh : u ≤ h) (hb : h ≤ b) (ht : 0 < t)
    {F : X × Phys → H} {V : X → Phys → H} {g : Phys → H}
    (hf : IntegrableOn F (ball 0 b))
    (nearby : ∀ y ∈ ball (0 : Phys) h, ‖g y - g 0‖ ≤ t)
    (tests : ∀ᵐ x ∂(volume : Measure X), ‖x‖ < b →
      (∫ y in ball (0 : Phys) h, V x y) = ∫ y in ball (0 : Phys) h, F (x,y))
    (rows : ∀ᵐ x ∂(volume.restrict (ball (0 : X) u)),
      IntegrableOn (V x) (ball 0 b) ∧ IntegrableOn (fun y => ‖V x y - g y‖^2) (ball 0 b) ∧
      (∫ y in ball (0 : Phys) b, ‖V x y - g y‖^2) ≤ t^2 * volume.real (ball (0 : Phys) h)) :
    ‖(⨍ p in ball (0 : X) u ×ˢ ball (0 : Phys) h, F p) - g 0‖ ≤ 3*t := by
  let U := ball (0 : X) u ×ˢ ball (0 : Phys) h
  have inside : ball (0 : Phys) h ⊆ ball 0 b := ball_subset_ball hb
  have piece : IntegrableOn F U :=
    hf.mono_set ((Set.prod_mono (ball_subset_ball (uh.trans hb)) inside).trans
      (ball_prod_same _ _ _).subset)
  have fin : volume U < ⊤ := by
    unfold U
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have pos : 0 < volume U := by
    unfold U
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (measure_ball_pos volume _ hu).ne' (measure_ball_pos volume _ hh).ne'
  have const : IntegrableOn (fun _ : X × Phys => g 0) U := integrableOn_const fin.ne
  have mass : 0 < volume.real U := ENNReal.toReal_pos pos.ne' fin.ne
  have estimate : ‖∫ p in U, (F p - g 0)‖ ≤ 3*t * volume.real U := by
    have ie : IntegrableOn (fun p => F p - g 0) U := piece.sub const
    unfold U at ie piece ⊢
    rw [Measure.volume_eq_prod] at ie piece ⊢
    rw [setIntegral_prod _ ie,measureReal_prod_prod]
    rw [IntegrableOn,← Measure.prod_restrict] at piece
    rw [show 3*t * (volume.real (ball (0 : X) u) * volume.real (ball (0 : Phys) h)) =
        (3*t * volume.real (ball (0 : Phys) h)) * volume.real (ball (0 : X) u) by ring]
    apply norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top
    filter_upwards [piece.prod_right_ae, ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae tests, rows] with x ix hx he row
    obtain ⟨iv,ier,herr⟩ := row
    have ic : IntegrableOn (fun _ : Phys => g 0) (ball (0 : Phys) h) :=
      integrableOn_const measure_ball_lt_top.ne
    rw [integral_sub ix ic, ← he ((mem_ball_zero_iff.mp hx).trans_le (uh.trans hb)),
      ← integral_sub (iv.mono_set inside) ic]
    exact slice_estimate ht inside nearby iv ier herr
  change ‖(⨍ p in U, F p) - g 0‖ ≤ _
  have diff : (⨍ p in U, F p) - g 0 = ⨍ p in U, (F p - g 0) := by
    rw [setAverage_fun_sub piece const,setAverage_const pos.ne' fin.ne]
  rw [diff,setAverage_eq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos mass]
  refine (mul_le_mul_of_nonneg_left estimate (inv_nonneg.mpr mass.le)).trans_eq ?_
  rw [mul_left_comm,inv_mul_cancel₀ mass.ne',mul_one]

end ThermalCrystals.Ground.ThinTrace
