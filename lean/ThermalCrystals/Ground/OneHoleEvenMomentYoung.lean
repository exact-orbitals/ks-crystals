module

public import ThermalCrystals.Ground.CountMoment
public import ThermalCrystals.Ground.OneHoleEvenMomentFieldDerivativeMoment

/-! Young’s inequality bounds the localization gradient loss by a small multiple of the even field
moment plus count and derivative moments. -/

@[expose] public noncomputable section
open MeasureTheory
namespace ThermalCrystals.Ground
open Interacting

/-- At each field power at least four, a single threshold bounds both localization terms by the
field moment and fixed powers of the enlarged count and particle-derivative square sum. -/
theorem oneHole_even_moment_young (n : ℕ) (C ε : ℝ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ K ≥ (0 : ℝ), ∀ m D X : ℝ, 1 ≤ m → 0 ≤ D → 0 ≤ X →
      C * (m^4 * X^(n+3) + m^2 * D * X^(n+1)) ≤
        ε * X^(n+4) + K * (m^(4*(n+4)) + D^(2*(n+4))) := by
  let E := max 1 (2*C/ε)
  have hE : 1 ≤ E := le_max_left _ _
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hEε : 2*C ≤ ε*E := by
    have h := (div_le_iff₀ hε).1 (le_max_right 1 (2*C/ε))
    linarith only [h]
  let K := 2*C*E^(n+3)*2^(n+4)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro m D X hm hD hX
  let H := m^4 + D^2
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hH : 1 ≤ H := by
    have h := one_le_pow₀ hm (n := 4)
    dsimp [H]
    linarith [sq_nonneg D]
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hpay : m^4 + m^2*D ≤ 2*H := by
    dsimp [H]
    nlinarith only [sq_nonneg (m^2-D), sq_nonneg (m^2), sq_nonneg D]
  let T := E*H
  have hT : 1 ≤ T := by simpa only [one_mul] using mul_le_mul hE hH zero_le_one hE0
  rcases le_total X T with h | h
  · have hX₃ := pow_le_pow_left₀ hX h (n+3)
    have hX₁ := (pow_le_pow_left₀ hX h (n+1)).trans
      (pow_le_pow_right₀ hT (by omega : n+1 ≤ n+3))
    have h1 := mul_le_mul_of_nonneg_left hX₃ (show 0 ≤ m^4 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hX₁ (show 0 ≤ m^2*D by positivity)
    have hsmall : m^4 * X^(n+3) + m^2 * D * X^(n+1) ≤ (2*H)*T^(n+3) := by
      calc
        _ ≤ m^4 * T^(n+3) + m^2*D * T^(n+3) := add_le_add h1 h2
        _ ≤ _ := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right hpay (pow_nonneg (zero_le_one.trans hT) _)
    have hHpow : H^(n+4) ≤ 2^(n+4) * (m^(4*(n+4)) + D^(2*(n+4))) := by
      rcases le_total (m^4) (D^2) with hmd | hdm
      · have htwo : H ≤ 2*D^2 := by dsimp [H]; linarith
        calc
          _ ≤ (2*D^2)^(n+4) := pow_le_pow_left₀ hH0 htwo _
          _ ≤ _ := by
            rw [mul_pow, ← pow_mul]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hm0 _)) (by positivity)
      · have htwo : H ≤ 2*m^4 := by dsimp [H]; linarith
        calc
          _ ≤ (2*m^4)^(n+4) := pow_le_pow_left₀ hH0 htwo _
          _ ≤ _ := by
            rw [mul_pow, ← pow_mul]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hD _)) (by positivity)
    calc
      _ ≤ C*((2*H)*T^(n+3)) := mul_le_mul_of_nonneg_left hsmall hC
      _ = (2*C*E^(n+3))*H^(n+4) := by dsimp [T]; rw [mul_pow, pow_succ H (n+3)]; ring
      _ ≤ K * (m^(4*(n+4)) + D^(2*(n+4))) := by
        exact (mul_le_mul_of_nonneg_left hHpow (show 0 ≤ 2*C*E^(n+3) by positivity)).trans_eq
          (by dsimp [K]; ring)
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hx : 1 ≤ X := hT.trans h
    have hpow := pow_le_pow_right₀ hx (by omega : n+1 ≤ n+3)
    have hlarge : m^4 * X^(n+3) + m^2 * D * X^(n+1) ≤ (2*H)*X^(n+3) := by
      calc
        _ ≤ m^4 * X^(n+3) + (m^2*D) * X^(n+3) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hpay (pow_nonneg hX _)
    have hcx : (2*C)*H ≤ ε*X := by
      calc
        _ ≤ (ε*E)*H := mul_le_mul_of_nonneg_right hEε hH0
        _ = ε*T := by dsimp [T]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h hε.le
    calc
      _ ≤ C*((2*H)*X^(n+3)) := mul_le_mul_of_nonneg_left hlarge hC
      _ = ((2*C)*H)*X^(n+3) := by ring
      _ ≤ (ε*X)*X^(n+3) := mul_le_mul_of_nonneg_right hcx (pow_nonneg hX _)
      _ = ε*X^(n+4) := by rw [pow_succ X (n+3)]; ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg (by dsimp [K]; positivity)
        (add_nonneg (pow_nonneg hm0 _) (pow_nonneg hD _)))

end ThermalCrystals.Ground
