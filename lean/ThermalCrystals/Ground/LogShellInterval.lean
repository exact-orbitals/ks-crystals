import ThermalCrystals.Ground.LogShellCutoff
import ThermalCrystals.Ground.LogShellMollification

/-! # Hilbert-valued interpolation above a base order on padded log intervals -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]


/-- Transport two scale estimates through the interpolation inequality without rounding
the exponent, including when one endpoint norm is zero. -/
theorem logShell_interpolated_rate {a b z C A B t α β θ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : 0 < t) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hz : z ≤ C*a^(1-θ)*b^θ)
    (hbase : a ≤ A*t^α) (htop : b ≤ B*t^β) :
    z ≤ (C*A^(1-θ)*B^θ)*t^(α*(1-θ)+β*θ) := by
  have base := Real.rpow_le_rpow ha hbase (sub_nonneg.mpr hθ₁)
  have top := Real.rpow_le_rpow hb htop hθ
  have hh := hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left base hC) top
    (Real.rpow_nonneg hb _) (mul_nonneg hC (Real.rpow_nonneg (mul_nonneg hA (Real.rpow_pos_of_pos ht _).le) _)))
  rw [Real.mul_rpow hA (Real.rpow_pos_of_pos ht _).le, Real.mul_rpow hB (Real.rpow_pos_of_pos ht _).le,
    ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le] at hh
  rw [Real.rpow_add ht]
  calc z ≤ _ := hh
    _ = _ := by ring

/-- In the high-order G2 estimate, interpolation from d+3 gives θ≤1/2 and
the shell rate is strictly above the radial assembly threshold 1/2. -/
theorem logShell_G2_rate {k d j : ℕ} (hd : d+2 ≤ k) (hj : d+3 ≤ j) (hk : j ≤ k+2)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1/2) :
    let θ := ((j-(d+3) : ℕ) : ℝ) / ((2*k+1-(d+3) : ℕ) : ℝ)
    0 ≤ θ ∧ θ ≤ 1/2 ∧ 3/4-ε/2 ≤ (3/2)*(1-θ)-ε*θ ∧ 1/2 < 3/4-ε/2 := by
  intro θ
  have hp : 0 < 2*k+1-(d+3) := by omega
  have hn : 2*(j-(d+3)) ≤ 2*k+1-(d+3) := by omega
  have hp' : (0:ℝ) < (2*k+1-(d+3) : ℕ) := by exact_mod_cast hp
  have hh : 2*((j-(d+3) : ℕ) : ℝ) ≤ ((2*k+1-(d+3) : ℕ) : ℝ) := by exact_mod_cast hn
  have ht : θ ≤ 1/2 := by
    apply (div_le_iff₀ hp').mpr
    linarith
  exact ⟨by dsimp [θ]; positivity, ht,
    by nlinarith only [ht, mul_nonneg he (sub_nonneg.mpr ht)], by linarith⟩

end ThermalCrystals.Ground
