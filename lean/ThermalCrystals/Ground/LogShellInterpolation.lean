import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # Interpolation between derivative levels on logarithmic shells -/

noncomputable section
open Set Filter Topology

namespace ThermalCrystals.Ground

/-- A discretely convex finite sequence is bounded above by its endpoint maximum. -/
private theorem shell_maximum (a : ℕ → ℝ) (N : ℕ)
    (h : ∀ m, m+2 ≤ N → 2*a (m+1) ≤ a m + a (m+2)) {C : ℝ}
    (h0 : a 0 ≤ C) (hN : a N ≤ C) (i : ℕ) (hi : i ≤ N) : a i ≤ C := by
  have left (j : ℕ) (hj : j+1 ≤ N) (down : a (j+1) ≤ a j) : a j ≤ a 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hstep : a (j+1) ≤ a j := by linarith [h j (by omega)]
      exact hstep.trans (ih (by omega) hstep)
  induction N with
  | zero => simpa only [Nat.eq_zero_of_le_zero hi] using h0
  | succ N ih =>
    by_cases e : i = N+1
    · simpa only [e] using hN
    · have hlast : a N ≤ C := by
        by_cases d : a (N+1) ≤ a N
        · exact (left N (by omega) d).trans h0
        · exact (le_of_not_ge d).trans hN
      exact ih (fun m hm => h m (by omega)) hlast (by omega) (fun j hj hd => left j (by omega) hd)

private theorem interpolation_pos (a : ℕ → ℝ) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    (ha : ∀ m, 0 < a m)
    (hs : ∀ m, m+2 ≤ N → a (m+1)^2 ≤ a m * a (m+2)) :
    a i ≤ (a 0)^(1-(i:ℝ)/N) * (a N)^((i:ℝ)/N) := by
  let slope := (Real.log (a N)-Real.log (a 0)) / N
  let b (j : ℕ) := Real.log (a j) - (Real.log (a 0) + (j:ℝ)*slope)
  have h0 : b 0 ≤ 0 := by simp [b]
  have nonzero : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have htop : b N ≤ 0 := by
    dsimp [b,slope]
    field_simp
    linarith
  have convex (m : ℕ) (hm : m+2 ≤ N) : 2*b (m+1) ≤ b m + b (m+2) := by
    have z := Real.log_le_log (sq_pos_of_pos (ha (m+1))) (hs m hm)
    rw [Real.log_pow, Real.log_mul (ha m).ne' (ha (m+2)).ne'] at z
    dsimp [b]
    push_cast at *
    linarith only [z]
  have zz := shell_maximum b N convex h0 htop i hi
  rw [← Real.log_le_log_iff (ha i) (mul_pos (Real.rpow_pos_of_pos (ha 0) _) (Real.rpow_pos_of_pos (ha N) _)),
    Real.log_mul (Real.rpow_pos_of_pos (ha 0) _).ne' (Real.rpow_pos_of_pos (ha N) _).ne',
    Real.log_rpow (ha 0), Real.log_rpow (ha N)]
  dsimp only [b,slope] at zz
  calc Real.log (a i) ≤ Real.log (a 0) + (i:ℝ) * ((Real.log (a N)-Real.log (a 0))/N) := by linarith
    _ = _ := by ring

/-- Log-convexity of consecutive L² derivative norms interpolates from the chosen
base order. Zero endpoint norms and both endpoint orders are included. -/
theorem logShell_interpolate_norms (a : ℕ → ℝ) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    (ha : ∀ m, 0 ≤ a m)
    (hs : ∀ m, m+2 ≤ N → a (m+1)^2 ≤ a m * a (m+2)) :
    a i ≤ (a 0)^(1-(i:ℝ)/N) * (a N)^((i:ℝ)/N) := by
  have hθ : 0 ≤ (i:ℝ)/N := by positivity
  have hθ' : 0 ≤ 1-(i:ℝ)/N := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast hi))
  let P (e : ℝ) := (a 0 + e)^(1-(i:ℝ)/N) * (a N + e)^((i:ℝ)/N)
  have hp : Continuous P :=
    ((Real.continuous_rpow_const hθ').comp (continuous_const.add continuous_id)).mul
    ((Real.continuous_rpow_const hθ).comp (continuous_const.add continuous_id))
  have lim := (hp.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have bound (e : ℝ) (he : 0 < e) : a i ≤ P e := by
    refine (le_add_of_nonneg_right he.le).trans (interpolation_pos (fun m => a m + e) hN hi
      (fun m => add_pos_of_nonneg_of_pos (ha m) he) (fun m hm => ?_))
    have ham : 2*a (m+1) ≤ a m + a (m+2) := by
      apply (sq_le_sq₀ (mul_nonneg (by norm_num) (ha (m+1))) (add_nonneg (ha m) (ha (m+2)))).mp
      nlinarith [sq_nonneg (a m - a (m+2)), hs m hm]
    nlinarith [hs m hm, mul_nonneg he.le (sub_nonneg.mpr ham)]
  have hnear : ∀ᶠ e in 𝓝[>] (0:ℝ), a i ≤ P e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact bound e he
  have hz := ge_of_tendsto lim hnear
  simpa [P] using hz

end ThermalCrystals.Ground
