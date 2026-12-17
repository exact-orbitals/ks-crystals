import ThermalCrystals.Defs

/-!
# Elementary parts of the enclosed-nucleus packet comparison (`packet_excess`, partial)

The tagged ground column is compared with a trial state that replaces the tag at
`x` by the shell packet `1 + 3 b·ω/s`, `b = θx`, on shells of radius `s` about `x` enclosing
the own nucleus at `0`. The excess of the negative own-nucleus potential is
`Z(1 - θ)/|x| - Z/s + Zθ|x|²/s³`. This file proves the elementary ingredients:

* `hasDerivAt_inv_norm_line`: the directional derivative of the Coulomb pole,
  `d/dt |x + t b|⁻¹ = -⟪x, b⟫/|x|³` at `t = 0`;

Open: the packet-weighted sphere mean `mean_ω (1 + 3b·ω/s)/|x + sω| = 1/s - θ|x|²/s³`
(Newton's shell theorem with its dipole term), which needs surface measure on the sphere.
-/

noncomputable section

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
