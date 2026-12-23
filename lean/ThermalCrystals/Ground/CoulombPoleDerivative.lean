module

public import ThermalCrystals.Defs

/-! Directional differentiation of the Coulomb pole in physical space. -/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace ThermalCrystals.Ground

/-- Directional derivative of the Coulomb pole: `d/dt |x + t b|⁻¹ = -⟪x, b⟫/|x|³` at `t = 0`. -/
theorem hasDerivAt_inv_norm_line {x : Phys} (hx : x ≠ 0) (b : Phys) :
    HasDerivAt (fun t : ℝ => ‖x + t • b‖⁻¹) (-⟪x, b⟫_ℝ / ‖x‖ ^ 3) 0 := by
  have hpow : ∀ v : Phys, ‖v‖⁻¹ = (‖v‖ ^ 2) ^ (-(1 / 2) : ℝ) := by
    intro v
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg v)]
    norm_num
    exact (Real.rpow_neg_one _).symm
  have hline : HasDerivAt (fun t : ℝ => x + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x
  have hsq := hline.norm_sq
  simp only [zero_smul, add_zero] at hsq
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hr := hsq.rpow_const (p := -(1 / 2)) (Or.inl (by simpa using hpos.ne'))
  simp only [zero_smul, add_zero] at hr
  have hfun : (fun t : ℝ => ‖x + t • b‖⁻¹) = fun t => (‖x + t • b‖ ^ 2) ^ (-(1 / 2) : ℝ) := by
    funext t; exact hpow _
  rw [hfun]
  convert hr using 1
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e : (‖x‖ ^ 2) ^ (-(1 / 2 : ℝ) - 1) = (‖x‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_natCast, ← Real.rpow_neg hn.le]
    norm_num
  rw [e]
  field_simp

end ThermalCrystals.Ground
