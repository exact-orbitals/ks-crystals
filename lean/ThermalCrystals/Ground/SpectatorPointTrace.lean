import ThermalCrystals.Ground.TaggedColumn
import ThermalCrystals.H2Cont

/-!
# Spectator point traces from fractional Fourier regularity

For coefficients `z m` in a spectator Hilbert space, the point trace is the squared norm of the
Fourier-series value.  If `(1 + |m|²)^t ‖z m‖²` is summable with `3/2 < t`, Cauchy--Schwarz and
the three-dimensional lattice sum give absolute convergence, a pointwise bound independent of the
point, and continuity of the trace.  Taking the coefficient fibre to be `ColumnSpace S n` gives
exactly an `n`-spectator vector; antisymmetry plays no part in this analytic step.
-/

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal ComplexConjugate BigOperators

namespace ThermalCrystals.Ground

local notation "Modes" => Fin 3 → ℤ

/-- The inhomogeneous three-dimensional Fourier weight. -/
def spectatorFourierWeight (m : Modes) : ℝ := 1 + ∑ i, (m i : ℝ) ^ 2

theorem spectatorFourierWeight_pos (m : Modes) : 0 < spectatorFourierWeight m := by
  unfold spectatorFourierWeight
  positivity

/-- The continuous Fourier representative of a spectator-valued vector at the point `R`. -/
def spectatorPointValue {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Modes → H) (R : Cell) : H :=
  ∑' m, UnitAddTorus.mFourier m R • z m

/-- The spectator density at `R`: the squared fibre norm of the Fourier representative. -/
def spectatorPointTrace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (z : Modes → H) (R : Cell) : ℝ :=
  ‖spectatorPointValue z R‖ ^ 2

private lemma summable_int_weight_neg {s : ℝ} (hs : 1 < 2 * s) :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-s) := by
  have hs0 : 0 < s := by linarith
  have habs : Summable fun k : ℤ => |(k : ℝ)| ^ (-2 * s) := by
    simpa only [neg_mul] using Real.summable_abs_int_rpow (b := 2 * s) hs
  have hone : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq 0 1).summable
  refine Summable.of_nonneg_of_le (fun _ => Real.rpow_nonneg (by positivity) _)
    (fun k => ?_) (habs.add hone)
  by_cases hk : k = 0
  · subst k
    simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), abs_zero, add_zero, Real.one_rpow,
      ite_true]
    norm_num [Real.zero_rpow, hs0.ne']
  · simp only [hk, ite_false, add_zero]
    have hsq : |(k : ℝ)| ^ 2 ≤ 1 + (k : ℝ) ^ 2 := by rw [sq_abs]; linarith
    calc
      (1 + (k : ℝ) ^ 2) ^ (-s) ≤ (|(k : ℝ)| ^ 2) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      _ = |(k : ℝ)| ^ (-2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        ring

set_option maxHeartbeats 400000 in
private lemma summable_prod_int_weight_neg {s : ℝ} (hs : 1 < 2 * s) :
    Summable fun n : Modes => ∏ i : Fin 3, (1 + (n i : ℝ) ^ 2) ^ (-s) := by
  let f : ℤ → ℝ := fun k => (1 + (k : ℝ) ^ 2) ^ (-s)
  have hf : Summable f := summable_int_weight_neg hs
  have hfn : ∀ k, 0 ≤ f k := fun _ => Real.rpow_nonneg (by positivity) _
  have h23 : Summable fun p : ℤ × ℤ => f p.1 * f p.2 :=
    hf.mul_of_nonneg hf hfn hfn
  have h123 : Summable fun p : ℤ × (ℤ × ℤ) => f p.1 * (f p.2.1 * f p.2.2) :=
    hf.mul_of_nonneg h23 hfn (fun p => mul_nonneg (hfn _) (hfn _))
  have hsum : Summable fun n : Modes => f (n 0) * (f (n 1) * (f (n 2))) :=
    (fin3IntEquivProd.summable_iff (f := fun p : ℤ × (ℤ × ℤ) =>
      f p.1 * (f p.2.1 * f p.2.2))).mpr h123
  refine hsum.congr fun n => ?_
  dsimp only [f]
  rw [Fin.prod_univ_three, mul_assoc]

private lemma summable_spectator_weight_neg {t : ℝ} (ht : 3 / 2 < t) :
    Summable fun m : Modes => spectatorFourierWeight m ^ (-t) := by
  have hprod : ∀ m : Modes,
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ≤ spectatorFourierWeight m ^ 3 := by
    intro m
    calc
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ≤ ∏ _i : Fin 3, spectatorFourierWeight m := by
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          have hi : (m i : ℝ) ^ 2 ≤ ∑ j, (m j : ℝ) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)
          unfold spectatorFourierWeight
          linarith
      _ = spectatorFourierWeight m ^ 3 := by simp
  have hpow : ∀ m : Modes, spectatorFourierWeight m ^ (-t) ≤
      ∏ i : Fin 3, (1 + (m i : ℝ) ^ 2) ^ (-(t / 3)) := by
    intro m
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    have heq : spectatorFourierWeight m ^ (-t) =
        (spectatorFourierWeight m ^ 3) ^ (-(t / 3)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (spectatorFourierWeight_pos m).le]
      congr 1
      ring
    rw [heq]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (hprod m) (by linarith)
  exact Summable.of_nonneg_of_le
    (fun m => Real.rpow_nonneg (spectatorFourierWeight_pos m).le _) hpow
    (summable_prod_int_weight_neg (by linarith : 1 < 2 * (t / 3)))

private theorem spectator_coefficient_cancel {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (t : ℝ) (z : Modes → H) (m : Modes) :
    (spectatorFourierWeight m ^ t * ‖z m‖ ^ 2) * spectatorFourierWeight m ^ (-t) =
      ‖z m‖ ^ 2 := by
  have hcancel : spectatorFourierWeight m ^ t * spectatorFourierWeight m ^ (-t) = 1 := by
    rw [← Real.rpow_add (spectatorFourierWeight_pos m)]
    simp
  calc
    (spectatorFourierWeight m ^ t * ‖z m‖ ^ 2) * spectatorFourierWeight m ^ (-t) =
        (spectatorFourierWeight m ^ t * spectatorFourierWeight m ^ (-t)) * ‖z m‖ ^ 2 := by ring
    _ = ‖z m‖ ^ 2 := by rw [hcancel, one_mul]

/-- Fractional `H^t` regularity in dimension three implies absolute Fourier convergence. -/
theorem summable_spectator_coefficient_norm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {t : ℝ} (ht : 3 / 2 < t) (z : Modes → H)
    (hz : Summable fun m => spectatorFourierWeight m ^ t * ‖z m‖ ^ 2) :
    Summable fun m => ‖z m‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
    ((hz.add (summable_spectator_weight_neg ht)).mul_left (1 / 2 : ℝ))
  have hprod := (spectator_coefficient_cancel t z m).ge
  have h := two_mul_le_add_of_sq_le_mul
    (mul_nonneg (Real.rpow_nonneg (spectatorFourierWeight_pos m).le _) (sq_nonneg ‖z m‖))
    (Real.rpow_nonneg (spectatorFourierWeight_pos m).le _) hprod
  change ‖z m‖ ≤ (1 / 2 : ℝ) *
    (spectatorFourierWeight m ^ t * ‖z m‖ ^ 2 + spectatorFourierWeight m ^ (-t))
  linarith

/-- The Fourier series defining the point value converges absolutely in the spectator fibre. -/
theorem summable_spectatorPointValue {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {t : ℝ} (ht : 3 / 2 < t) (z : Modes → H)
    (hz : Summable fun m => spectatorFourierWeight m ^ t * ‖z m‖ ^ 2) (R : Cell) :
    Summable fun m => UnitAddTorus.mFourier m R • z m := by
  apply Summable.of_norm
  simpa only [norm_smul, norm_mFourier_apply, one_mul] using
    summable_spectator_coefficient_norm ht z hz

end ThermalCrystals.Ground
