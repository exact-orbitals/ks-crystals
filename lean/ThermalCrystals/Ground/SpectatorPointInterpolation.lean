module

public import ThermalCrystals.Ground.SupercellPointValueHolder

/-!
# Point values between `L²` and `H^t` on supercells

On the supercell `S = Λ.supercell l hl` a sequence of Fourier coefficients with finite physical
`H^t` norm, `3/2 < t`, has point values bounded by

`‖P(θ)‖² ≤ C (s³ ‖P‖²_{L²} + s^(3 - 2t) ‖P‖²_{H^t})` for every integer `s ≥ 1`,

with `C` independent of `l`. The bound is the supremum bound on the larger supercell
`Λ.supercell (s * l)`: the same coefficients are the Fourier coefficients of the dilated function,
whose wavevectors are smaller by the factor `s`.
-/

@[expose] public noncomputable section

open Set

namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

/-- On the supercell of linear size `s * l` the Fourier weight is at most `1 + w / s²`, with `w`
the weight on the supercell of linear size `l`. -/
theorem supercellFourierWeight_supercell_mul_le (Λ : Lattice) {s l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l)
    (k : Modes) :
    supercellFourierWeight (Λ.supercell (s * l) (Nat.mul_pos hs hl)) k ≤
      1 + supercellFourierWeight (Λ.supercell l hl) k / (s : ℝ) ^ 2 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : 1 + supercellFourierWeight (Λ.supercell l hl) k / (s : ℝ) ^ 2 -
      supercellFourierWeight (Λ.supercell (s * l) (Nat.mul_pos hs hl)) k = 1 / (s : ℝ) ^ 2 := by
    unfold supercellFourierWeight
    rw [Interacting.kinetic_scale, Interacting.kinetic_scale, Nat.cast_mul]
    field_simp
    ring
  have : 0 ≤ 1 / (s : ℝ) ^ 2 := by positivity
  linarith

/-- **Point values between `L²` and `H^t`.** For `3/2 < t` the squared point value is at most
`C (s³ ‖P‖²_{L²} + s^(3 - 2t) ‖P‖²_{H^t})` for every integer `s ≥ 1`, with one constant for all
supercells. -/
theorem norm_spectatorPointValue_sq_le_interpolation (Λ : Lattice) {t : ℝ} (ht : 3 / 2 < t) :
    ∃ C, 0 ≤ C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      {l : ℕ} (hl : 1 ≤ l) (z : Modes → H),
      Summable (fun k => supercellFourierWeight (Λ.supercell l hl) k ^ t * ‖z k‖ ^ 2) →
      Summable (fun k => ‖z k‖ ^ 2) →
      ∀ s : ℕ, 1 ≤ s → ∀ x : Phys,
        ‖spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x)‖ ^ 2 ≤
          C * ((s : ℝ) ^ (3 : ℝ) * ((Λ.supercell l hl).vol * ∑' k, ‖z k‖ ^ 2) +
            (s : ℝ) ^ (3 - 2 * t) * supercellSobolevNormSq (Λ.supercell l hl) t z) := by
  obtain ⟨C, hC, hsup⟩ := spectatorPointValue_supercell_bounded Λ ht
  refine ⟨C ^ 2 * 2 ^ (t - 1), by positivity, ?_⟩
  intro H _ _ _ l hl z hz hz2 s hs x
  let S := Λ.supercell l hl
  let S' := Λ.supercell (s * l) (Nat.mul_pos hs hl)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hw (k : Modes) : supercellFourierWeight S' k ^ t * ‖z k‖ ^ 2 ≤
      2 ^ (t - 1) * (‖z k‖ ^ 2 +
        (s : ℝ) ^ (-(2 * t)) * (supercellFourierWeight S k ^ t * ‖z k‖ ^ 2)) := by
    have hpos := (supercellFourierWeight_pos S k).le
    have h : supercellFourierWeight S' k ^ t ≤
        2 ^ (t - 1) * (1 + (s : ℝ) ^ (-(2 * t)) * supercellFourierWeight S k ^ t) := by
      refine (Real.rpow_le_rpow (supercellFourierWeight_pos S' k).le
        (supercellFourierWeight_supercell_mul_le Λ hs hl k) (by linarith)).trans ?_
      have hconv := NNReal.rpow_add_le_mul_rpow_add_rpow 1
        (⟨supercellFourierWeight S k / (s : ℝ) ^ 2, by positivity⟩) (by linarith : 1 ≤ t)
      refine (show _ ≤ _ from by exact_mod_cast hconv : (1 + supercellFourierWeight S k /
        (s : ℝ) ^ 2) ^ t ≤ 2 ^ (t - 1) * (1 ^ t + (supercellFourierWeight S k /
        (s : ℝ) ^ 2) ^ t)).trans_eq ?_
      rw [Real.one_rpow, Real.div_rpow hpos (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul hs0.le, Real.rpow_neg hs0.le, Nat.cast_ofNat, div_eq_inv_mul]
    calc
      _ ≤ (2 ^ (t - 1) * (1 + (s : ℝ) ^ (-(2 * t)) * supercellFourierWeight S k ^ t)) *
          ‖z k‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := by ring
  have hmaj := (hz2.add (hz.mul_left ((s : ℝ) ^ (-(2 * t))))).mul_left ((2 : ℝ) ^ (t - 1))
  have hz' : Summable fun k => supercellFourierWeight S' k ^ t * ‖z k‖ ^ 2 :=
    hmaj.of_nonneg_of_le (fun k => mul_nonneg
      (Real.rpow_nonneg (supercellFourierWeight_pos S' k).le _) (sq_nonneg _)) hw
  have hnorm : supercellSobolevNormSq S' t z ≤
      2 ^ (t - 1) * ((s : ℝ) ^ (3 : ℝ) * (S.vol * ∑' k, ‖z k‖ ^ 2) +
        (s : ℝ) ^ (3 - 2 * t) * supercellSobolevNormSq S t z) := by
    have hvol : S'.vol = (s : ℝ) ^ (3 : ℝ) * S.vol := by
      rw [supercell_volume, supercell_volume, Nat.cast_mul, mul_pow, mul_assoc]
      norm_num
    have hsum := hz'.tsum_le_tsum hw hmaj
    rw [tsum_mul_left, hz2.tsum_add (hz.mul_left _), tsum_mul_left] at hsum
    unfold supercellSobolevNormSq
    refine (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans_eq ?_
    change S'.vol * _ = _
    rw [hvol, show (3 - 2 * t : ℝ) = 3 + -(2 * t) by ring, Real.rpow_add hs0]
    ring
  have hx : Interacting.reducePosition S' (Transport.chartPoint S' 0 (Interacting.reducePosition S x)) =
      Interacting.reducePosition S x := Transport.reducePosition_chartPoint S' 0 _
  have hval := hsup (Nat.mul_pos hs hl) z hz' (Transport.chartPoint S' 0 (Interacting.reducePosition S x))
  rw [hx] at hval
  calc
    ‖spectatorPointValue z (Interacting.reducePosition S x)‖ ^ 2
      ≤ (C * Real.sqrt (supercellSobolevNormSq S' t z)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hval 2
    _ = C ^ 2 * supercellSobolevNormSq S' t z := by
        rw [mul_pow, Real.sq_sqrt (supercellSobolevNormSq_nonneg S' t z)]
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnorm (sq_nonneg C)

/-- **The rate `ρ^(1/7)`.** If the squared `L²` norm is at most `A ρ²` with `0 < ρ ≤ 1` and the
squared `H^(7/4)` norm is at most `K`, then the point values are at most `C √(A + K) ρ^(1/7)`. -/
theorem norm_spectatorPointValue_le_rpow_seventh (Λ : Lattice) :
    ∃ C, 0 ≤ C ∧ ∀ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
      {l : ℕ} (hl : 1 ≤ l) (z : Modes → H) {A K ρ : ℝ}, 0 ≤ A → 0 < ρ → ρ ≤ 1 →
      Summable (fun k => supercellFourierWeight (Λ.supercell l hl) k ^ (7 / 4 : ℝ) * ‖z k‖ ^ 2) →
      supercellSobolevNormSq (Λ.supercell l hl) (7 / 4) z ≤ K →
      Summable (fun k => ‖z k‖ ^ 2) →
      (Λ.supercell l hl).vol * ∑' k, ‖z k‖ ^ 2 ≤ A * ρ ^ 2 →
      ∀ x : Phys, ‖spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x)‖ ≤
        C * Real.sqrt (A + K) * ρ ^ (1 / 7 : ℝ) := by
  obtain ⟨C, hC, hint⟩ := norm_spectatorPointValue_sq_le_interpolation Λ
    (t := 7 / 4) (by norm_num)
  refine ⟨Real.sqrt (8 * C), Real.sqrt_nonneg _, ?_⟩
  intro H _ _ _ l hl z A K ρ hA hρ hρ1 hz hK hz2 hL2 x
  have hK0 : 0 ≤ K := (supercellSobolevNormSq_nonneg _ _ _).trans hK
  -- the integer `s` with `ρ^(-4/7) ≤ s ≤ 2 ρ^(-4/7)`
  have hy : 1 ≤ ρ ^ (-(4 / 7) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by norm_num)
  have hy0 : 0 < ρ ^ (-(4 / 7) : ℝ) := by positivity
  let s : ℕ := ⌈ρ ^ (-(4 / 7) : ℝ)⌉₊
  have hs1 : ρ ^ (-(4 / 7) : ℝ) ≤ s := Nat.le_ceil _
  have hs2 : (s : ℝ) ≤ 2 * ρ ^ (-(4 / 7) : ℝ) := by linarith [Nat.ceil_lt_add_one hy0.le]
  have hs : 1 ≤ s := by exact_mod_cast hy.trans hs1
  have hlow : (s : ℝ) ^ (3 : ℝ) * (A * ρ ^ 2) ≤ 8 * A * ρ ^ (2 / 7 : ℝ) := by
    calc
      (s : ℝ) ^ (3 : ℝ) * (A * ρ ^ 2)
        ≤ (2 * ρ ^ (-(4 / 7) : ℝ)) ^ (3 : ℝ) * (A * ρ ^ 2) := by gcongr
      _ = 8 * A * ρ ^ (2 / 7 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hy0.le, ← Real.rpow_mul hρ.le, ← Real.rpow_natCast ρ 2,
          show (2 / 7 : ℝ) = -(4 / 7) * 3 + (2 : ℕ) by norm_num, Real.rpow_add hρ]
        norm_num
        ring
  have hhigh : (s : ℝ) ^ (3 - 2 * (7 / 4) : ℝ) * K ≤ 8 * K * ρ ^ (2 / 7 : ℝ) := by
    have h : (s : ℝ) ^ (3 - 2 * (7 / 4) : ℝ) ≤ ρ ^ (2 / 7 : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos hy0 hs1 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hρ.le]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right h hK0, mul_nonneg hK0 (Real.rpow_nonneg hρ.le (2 / 7))]
  have hsq : ‖spectatorPointValue z (Interacting.reducePosition (Λ.supercell l hl) x)‖ ^ 2 ≤
      (Real.sqrt (8 * C) * Real.sqrt (A + K) * ρ ^ (1 / 7 : ℝ)) ^ 2 := by
    refine (hint hl z hz hz2 s hs x).trans ?_
    calc
      _ ≤ C * ((s : ℝ) ^ (3 : ℝ) * (A * ρ ^ 2) + (s : ℝ) ^ (3 - 2 * (7 / 4) : ℝ) * K) := by
        gcongr
      _ ≤ C * (8 * A * ρ ^ (2 / 7 : ℝ) + 8 * K * ρ ^ (2 / 7 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hlow hhigh) hC
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (ρ ^ (1 / 7 : ℝ)) 2, ← Real.rpow_mul hρ.le]
        norm_num
        ring
  exact le_of_sq_le_sq hsq (by positivity)

end ThermalCrystals.Ground
