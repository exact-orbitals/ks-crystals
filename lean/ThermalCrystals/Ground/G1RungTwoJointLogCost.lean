import ThermalCrystals.Ground.G1RungTwoJointLogCostStatements

/-! # Integrate the radial shell inequality over the original receiver chart -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

theorem g1_rungTwo_joint_log_cost_holds : g1_rungTwo_joint_log_cost_statement := by
  intro k
  let X := PartialWaveSpace k
  let N : ℝ := ((2*k+2 : ℕ) : ℝ) + 1
  let σ := (volume : Measure X).toSphere univ
  let a := σ * ENNReal.ofReal (Real.exp (-(N * Real.log 2)))
  have hσ₀ : σ ≠ 0 := Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hσt : σ ≠ ⊤ := measure_ne_top _ _
  have ha₀ : a ≠ 0 := mul_ne_zero hσ₀ (by simp [Real.exp_pos])
  have haT : a ≠ ⊤ := ENNReal.mul_ne_top hσt ENNReal.ofReal_ne_top
  let C := a⁻¹
  have hCT : C < ⊤ := (ENNReal.inv_ne_top.2 ha₀).lt_top
  refine ⟨C,hCT,?_⟩
  intro Y _hY F hF t ht
  let μ := (volume : Measure X).restrict (g1ClosedShell t)
  let ν := (volume : Measure Phys).restrict Y
  let K := ENNReal.ofReal (Real.exp (-(N * Real.log t)))
  let G (z : X × Phys) := F (Real.log ‖z.1‖,z.2)
  have hG : Measurable G := hF.comp ((Real.measurable_log.comp measurable_fst.norm).prodMk measurable_snd)
  have hlo : Real.exp (Real.log t - Real.log 2) = t / 2 := by
    rw [Real.exp_sub, Real.exp_log ht, Real.exp_log two_pos]
  have hhi : Real.exp (Real.log t + Real.log 2) = 2 * t := by
    rw [Real.exp_add, Real.exp_log ht, Real.exp_log two_pos, mul_comm]
  have hset : g1ClosedShell t = ((fun x : X => ‖x‖) ⁻¹'
      Icc (Real.exp (Real.log t - Real.log 2)) (Real.exp (Real.log t + Real.log 2))) := by
    rw [hlo,hhi] <;> rfl
  have hsingle (y : Phys) :
      (∫⁻ s in Icc (Real.log t - Real.log 2) (Real.log t), F (s,y)) ≤
        (C * K) * ∫⁻ x, G (x,y) ∂μ := by
    have h : Measurable (fun s : ℝ => F (s,y)) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have hlo' := (normalized_log_radial_shell_bounds (2*k+2) (Real.log t)
      (Real.log 2) (fun s => F (s,y)) h).1
    rw [← hset] at hlo'
    have hh : a * (∫⁻ s in Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2), F (s,y)) ≤
        K * ∫⁻ x, G (x,y) ∂μ := by
      simpa only [a, N, σ, K, μ, G, mul_assoc] using hlo'
    have hsub : Icc (Real.log t - Real.log 2) (Real.log t) ⊆
        Icc (Real.log t - Real.log 2) (Real.log t + Real.log 2) :=
      Icc_subset_Icc le_rfl (le_add_of_nonneg_right (Real.log_nonneg one_le_two))
    have hle := (mul_le_mul_right (lintegral_mono_set (f := fun s => F (s,y)) hsub) a).trans hh
    have hle' := mul_le_mul_right hle C
    rw [← mul_assoc C a, show C * a = 1 from ENNReal.inv_mul_cancel ha₀ haT, one_mul,
      ← mul_assoc] at hle'
    exact hle'
  have hKt : K = ENNReal.ofReal (t ^ (-((2*k+3 : ℕ) : ℝ))) := by
    change ENNReal.ofReal (Real.exp (-(N * Real.log t))) = _
    apply congrArg ENNReal.ofReal
    rw [Real.rpow_def_of_pos ht]
    apply congrArg Real.exp
    dsimp [N]
    push_cast
    ring
  have hfin : C * K ≠ ⊤ := ENNReal.mul_ne_top hCT.ne ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ y, (C * K) * (∫⁻ x, G (x,y) ∂μ) ∂ν := lintegral_mono hsingle
    _ = (C * K) * (∫⁻ z, G z ∂μ.prod ν) := by
      rw [lintegral_const_mul' _ _ hfin, lintegral_prod_symm' _ hG]
    _ = _ := by
      rw [hKt]
      change _ * (∫⁻ z, G z ∂μ.prod ν) = _ *
        ∫⁻ z, G z ∂(volume : Measure (X × Phys)).restrict (g1ClosedShell t ×ˢ Y)
      rw [Measure.volume_eq_prod X Phys, ← Measure.prod_restrict] <;> rfl

end ThermalCrystals.Ground
