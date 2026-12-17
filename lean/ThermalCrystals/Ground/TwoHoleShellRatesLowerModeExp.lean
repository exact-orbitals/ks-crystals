import ThermalCrystals.Ground.TwoHoleShellRatesWindowPackaging

/-! # Shell rates, final assembly, part C: the exponential multiplier tower of one lower mode. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

namespace ThermalCrystals.Ground.ShellRates

/-- The Euler tower of `s ↦ exp (μ e^s) • F 0 s - c`, by the Leibniz rule. -/
def multTower {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : ℝ) (F : ℕ → ℝ → H)
    (c : H) (j : ℕ) (s : ℝ) : H :=
  (∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * expTower μ (j - i) s) • F i s) -
    (if j = 0 then c else 0)

theorem multTower_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : ℝ)
    (F : ℕ → ℝ → H) (c : H) (s : ℝ) :
    multTower μ F c 0 s = Real.exp (μ * Real.exp s) • F 0 s - c := by
  simp [multTower, expTower_zero]

private theorem locInt_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {I : Set ℝ}
    (hI : IsOpen I) {ι : Type*} (S : Finset ι) (e : ι → ℝ → ℝ) (G : ι → ℝ → H)
    (he : ∀ i ∈ S, Continuous (e i)) (hG : ∀ i ∈ S, LocallyIntegrableOn (G i) I) :
    LocallyIntegrableOn (fun s => ∑ i ∈ S, e i s • G i s) I := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (locallyIntegrableOn_const (0 : H) (s := I) (μ := volume))
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((hG a (by simp)).continuousOn_smul hI.isLocallyClosed
      (he a (by simp)).continuousOn).add
      (ih (fun i hi => he i (by simp [hi])) (fun i hi => hG i (by simp [hi])))

/-- Weak log derivatives of the multiplier tower. -/
theorem multTower_deriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {I : Set ℝ}
    (hI : IsOpen I) {N : ℕ} (μ : ℝ) (F : ℕ → ℝ → H) (c : H)
    (hloc : ∀ j ≤ N, LocallyIntegrableOn (F j) I)
    (hw : ∀ j < N, HasLogShellDerivativeOn I (F j) (F (j + 1))) :
    ∀ j < N, HasLogShellDerivativeOn I (multTower μ F c j) (multTower μ F c (j + 1)) := by
  intro j hj
  have hl := leibniz_tower hI (E := expTower μ) (fun m => expTower_contDiff μ m)
    (fun m => expTower_deriv μ m) hloc hw j hj
  have hS : LocallyIntegrableOn (fun s => ∑ i ∈ Finset.range (j + 1),
      ((j.choose i : ℝ) * expTower μ (j - i) s) • F i s) I :=
    locInt_sum hI _ _ _ (fun i _ => continuous_const.mul (expTower_contDiff μ _).continuous)
      (fun i hi => hloc i (by rw [Finset.mem_range] at hi; omega))
  have h2 := HasLogShellDerivativeOn.sub_const (if j = 0 then c else 0) hl hS
  have e : multTower μ F c (j + 1) = fun s => ∑ i ∈ Finset.range (j + 2),
      (((j + 1).choose i : ℝ) * expTower μ (j + 1 - i) s) • F i s := by
    funext s
    simp only [multTower, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, sub_zero]
  rw [e]
  exact h2

/-- Window rates of the multiplier tower: rate `3/4 - ε/2` through order `N`. -/
theorem mult_rates (N : ℕ) {ε T M : ℝ} (_hε : 0 < ε) (hε' : ε < 1 / 2) (hT : 0 < T)
    (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (F : ℕ → ℝ → H) (c : H) (A μ : ℝ), 0 ≤ A → |μ| ≤ M →
      (∀ j ≤ N, WinRate (F j) T A (-ε)) →
      (∀ j ≤ N, WinRate (fun s => F j s - (if j = 0 then c else 0)) T A (3 / 4 - ε / 2)) →
      ∀ j ≤ N, WinRate (multTower μ F c j) T (C * A) (3 / 4 - ε / 2) := by
  have hT2 : 0 < 2 * T := by positivity
  have hb := fun m => expTower_bound m M (2 * T) hM hT2
  choose Cm hCm0 hCm using hb
  obtain ⟨Cx, hCx⟩ : ∃ x : ℝ, x = ∑ m ∈ Finset.range (N + 1), Cm m := ⟨_, rfl⟩
  have hCx0 : 0 ≤ Cx := hCx ▸ Finset.sum_nonneg fun m _ => hCm0 m
  have hCmx : ∀ m ≤ N, Cm m ≤ Cx := fun m hm => hCx ▸
    Finset.single_le_sum (fun i _ => hCm0 i) (Finset.mem_range.2 (by omega))
  have hlog : ∀ s, s ≤ Real.log T + Real.log 2 → s ≤ Real.log (2 * T) := by
    intro s hs; rw [Real.log_mul two_ne_zero hT.ne']; linarith
  obtain ⟨Cw, hCw, hweak⟩ := WinRate.weaken (α := -ε + 1) (α' := 3 / 4 - ε / 2)
    (by linarith)
  have h2N : (0 : ℝ) ≤ 2 ^ N := by positivity
  refine ⟨2 * (Cw * (2 * Cx) + 1) +
    2 * ((2 : ℝ) ^ N * (N * (Cw * (2 * ((2 : ℝ) ^ N * Cx)))) + Cx), by positivity, ?_⟩
  intro H _ _ F c A μ hA hμ hin hgood j hj
  have P1 : 0 ≤ 2 * (Cw * (2 * Cx) + 1) := by positivity
  have P2 : 0 ≤ 2 * ((2 : ℝ) ^ N * (N * (Cw * (2 * ((2 : ℝ) ^ N * Cx)))) + Cx) := by positivity
  by_cases hj0 : j = 0
  · subst hj0
    have e : multTower μ F c 0 = (fun s => (expTower μ 0 s - 1) • F 0 s) +
        (fun s => F 0 s - (if (0 : ℕ) = 0 then c else 0)) := by
      funext s; simp [multTower, sub_smul]
    have t1 := WinRate.smul_exp (E := fun s => expTower μ 0 s - 1) (M := Cx)
      ((expTower_contDiff μ 0).continuous.sub continuous_const) hCx0
      (fun s hs => ((hCm 0 μ hμ s (hlog s hs)).2.1).trans
        (mul_le_mul_of_nonneg_right (hCmx 0 (Nat.zero_le _)) (Real.exp_pos s).le))
      (hin 0 (Nat.zero_le _))
    have t1' := hweak H _ _ (by positivity) t1
    have t2 := hgood 0 (Nat.zero_le _)
    rw [e]
    refine (t1'.add (by positivity) hA t2).mono le_rfl ?_ (by positivity)
    calc 2 * (Cw * (2 * Cx * A) + A) = 2 * (Cw * (2 * Cx) + 1) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA
  · have e : multTower μ F c j =
        (fun s => ∑ i ∈ Finset.range j, ((j.choose i : ℝ) * expTower μ (j - i) s) • F i s) +
        (fun s => expTower μ 0 s • F j s) := by
      funext s
      simp [multTower, hj0, Finset.sum_range_succ]
    have hterm : ∀ i ∈ Finset.range j, WinRate
        (fun s => ((j.choose i : ℝ) * expTower μ (j - i) s) • F i s) T
        (Cw * (2 * ((2 : ℝ) ^ N * Cx) * A)) (3 / 4 - ε / 2) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hch : (j.choose i : ℝ) ≤ 2 ^ N := by
        have := (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right two_pos hj)
        exact_mod_cast this
      have t := WinRate.smul_exp (E := fun s => (j.choose i : ℝ) * expTower μ (j - i) s)
        (M := 2 ^ N * Cx) (continuous_const.mul (expTower_contDiff μ _).continuous)
        (by positivity)
        (fun s hs => by
          rw [abs_mul, Nat.abs_cast]
          have h1 := (hCm (j - i) μ hμ s (hlog s hs)).2.2 (by omega)
          have h2 : Cm (j - i) * Real.exp s ≤ Cx * Real.exp s :=
            mul_le_mul_of_nonneg_right (hCmx _ (by omega)) (Real.exp_pos s).le
          calc (j.choose i : ℝ) * |expTower μ (j - i) s| ≤ 2 ^ N * (Cx * Real.exp s) :=
                mul_le_mul hch (h1.trans h2) (abs_nonneg _) h2N
            _ = _ := by ring)
        (hin i (by omega))
      exact hweak H _ _ (by positivity) t
    have hsum := WinRate.finset_sum (Finset.range j)
      (fun i _ => by positivity) hterm
    have hlast := WinRate.smul_bounded (E := expTower μ 0) (M := Cx)
      (expTower_contDiff μ 0).continuous
      (fun s hs => (hCm 0 μ hμ s (hlog s hs)).1.trans (hCmx 0 (Nat.zero_le _)))
      (by
        have := hgood j hj
        have e' : (fun s => F j s - (if j = 0 then c else 0)) = F j := by
          funext s; simp [hj0]
        rwa [e'] at this)
    rw [e]
    refine (hsum.add (by positivity) (by positivity) hlast).mono le_rfl ?_ (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
    have h2j : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hj
    have hQ : 0 ≤ Cw * (2 * ((2 : ℝ) ^ N * Cx) * A) := by positivity
    calc 2 * (2 ^ j * ((j : ℝ) * (Cw * (2 * (2 ^ N * Cx) * A))) + Cx * A)
        ≤ 2 * (2 ^ N * ((N : ℝ) * (Cw * (2 * (2 ^ N * Cx) * A))) + Cx * A) := by
          gcongr
      _ = 2 * ((2 : ℝ) ^ N * (N * (Cw * (2 * ((2 : ℝ) ^ N * Cx)))) + Cx) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hA

end ThermalCrystals.Ground.ShellRates
