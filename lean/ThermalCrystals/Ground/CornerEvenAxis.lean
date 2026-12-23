module

public import ThermalCrystals.Ground.CornerDipole

/-!
# An even function on the axis has no dipole

On the axis `X = 0` the leading term of order six is `(ζ ‖y‖⁵ / 360) Σᵢ yᵢ uᵢ`, which is odd in
`y`. If the function on the axis is even, then `u = 0`.
-/

@[expose] public noncomputable section

namespace ThermalCrystals.Ground
open AxisBootstrap

/-- If `p y = (ζ ‖y‖⁵ / 360) Σᵢ yᵢ uᵢ` is even in `y` and `ζ > 0`, then `u = 0`. -/
theorem corner_dipole_eq_zero_of_even_axis {ζ : ℝ} {u : Fin 3 → ℂ}
    {p : Dim 1 → ℂ} (hζ : 0 < ζ) (even : Function.Even p)
    (trace : ∀ y, p y = (ζ*‖y‖^5/360) • corner_dipole u y) :
    u = 0 := by
  funext i
  let e : Dim 1 := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have h := even e
  rw [trace, trace, norm_neg, map_neg, smul_neg] at h
  have hz : (ζ*‖e‖^5/360) • corner_dipole u e = 0 := CharZero.neg_eq_self_iff.mp h
  have hscalar : ζ*‖e‖^5/360 ≠ 0 := by rw [he]; positivity
  have hu := (smul_eq_zero.mp hz).resolve_left hscalar
  simpa [e, corner_dipole_single] using hu

end ThermalCrystals.Ground
