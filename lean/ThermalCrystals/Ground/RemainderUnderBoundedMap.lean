module

public import ThermalCrystals.Ground.Pointwise
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Remainders under a bounded map

If `f x` differs from `z` by `o(‖x‖ ^ (3 / 2))`, then so does, in the mean square over a ball of
`y`, the image under a linear map that is bounded on the differences `f x - z`. -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Filter Set Topology

namespace ThermalCrystals.Ground.ThinTrace

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] {d : ℕ}
local notation "X" => MixedSobolev.PartialWaveSpace d

omit [NormedSpace ℝ H] [CompleteSpace H] in
/-- Let `W` be linear on differences and bounded, with constant `B`, on the vectors for which
`admissible` holds. If `f x - z` is such a vector and is `o(‖x‖ ^ (3 / 2))`, then the functions
`W (f x)` satisfy `SmallRows` with the value `g = W z` at `x = 0`. -/
theorem smallRows_of_remainder {a B : ℝ} (hB : 0 < B)
    (f : X → K) (z : K) (admissible : K → Prop) (W : K → Phys → H)
    (rem : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧
      ∀ᵐ x ∂(volume.restrict (ball (0 : X) b)),
        admissible (f x - z) ∧ ‖f x - z‖ ≤ ε * ‖x‖ ^ (3 / 2 : ℝ))
    (sub : ∀ u v, W (u - v) =ᵐ[volume.restrict (ball (0 : Phys) a)]
      fun y => W u y - W v y)
    (rows : ∀ v, IntegrableOn (W v) (ball 0 a))
    (bound : ∀ v, admissible v →
      IntegrableOn (fun y => ‖W v y‖ ^ 2) (ball 0 a) ∧
      (∫ y in ball (0 : Phys) a, ‖W v y‖ ^ 2) ≤ B ^ 2 * ‖v‖ ^ 2)
    {g : Phys → H} (hg : W z =ᵐ[volume.restrict (ball (0 : Phys) a)] g) :
    SmallRows a (fun x => W (f x)) g := by
  intro ε hε
  obtain ⟨b, hb, small⟩ := rem (Real.sqrt ε / B) (by positivity)
  refine ⟨b, hb, ?_⟩
  filter_upwards [small] with x hx
  obtain ⟨hint, hmass⟩ := bound _ hx.1
  have heq : (fun y => ‖W (f x - z) y‖ ^ 2) =ᵐ[volume.restrict (ball (0 : Phys) a)]
      fun y => ‖W (f x) y - g y‖ ^ 2 := by
    filter_upwards [sub (f x) z, hg] with y hs hy
    rw [hs, hy]
  refine ⟨rows _, Integrable.congr hint heq, ?_⟩
  have hpow : (‖x‖ ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = ‖x‖ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x),
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  refine (integral_congr_ae heq).symm.trans_le (hmass.trans ?_)
  calc
    _ ≤ B ^ 2 * (Real.sqrt ε / B * ‖x‖ ^ (3 / 2 : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx.2 2) (sq_nonneg B)
    _ = ε * ‖x‖ ^ 3 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hε.le, hpow]
      field_simp [hB.ne']

end ThermalCrystals.Ground.ThinTrace
