import ThermalCrystals.Ground.TwoHoleShellRatesRadialJetHardy

/-! # Shell rates: pointwise Euler bound from the radial contraction -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground.ShellRates
open DyadicAssembly

/-- At a point where the Cartesian jet `K` is the jet of the Euler tower `u`, each Euler profile of
order `1 ≤ j ≤ p` is bounded by the weighted Cartesian words of orders `1..j`. -/
theorem pointwise_euler (p j : ℕ) (hj1 : 1 ≤ j) (hjp : j ≤ p) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (u : ℕ → ℝ → H) (K : List (Fin n) → EuclideanSpace ℝ (Fin n) → H)
      (x : EuclideanSpace ℝ (Fin n)), x ≠ 0 →
      (∀ v : List (Fin n), v.length ≤ p → K v x = jet u n v x) →
      ‖u j (Real.log ‖x‖)‖ ^ 2 ≤
        A * ∑ i ∈ Finset.Icc 1 j, ‖x‖ ^ (2 * i) * wordSum (fun v => ‖K v x‖ ^ 2) i := by
  obtain ⟨A, hA, hinv⟩ := stirling_inversion j hj1
  refine ⟨A ^ 2 * j, by positivity, ?_⟩
  intro n H _ _ u K x hx hK
  let R : ℕ → H := fun i => radialContract x (fun v => K v x) i
  have hR : ∀ m, m ≤ p → R m = ∑ l ∈ Finset.range (m + 1),
      ((stirling1 m l : ℤ) : ℝ) • u l (Real.log ‖x‖) := by
    intro m hm
    rw [← radialContract_jet hx m u]
    exact radialContract_congr x m _ _ fun v hv => hK v (hv ▸ hm)
  have step : ∀ m, 1 ≤ m → m ≤ j →
      ‖u m (Real.log ‖x‖)‖ ≤ ‖R m‖ + ∑ l ∈ Finset.range m,
        |((stirling1 m l : ℤ) : ℝ)| * ‖u l (Real.log ‖x‖)‖ := by
    intro m _ hm
    have h := hR m (hm.trans hjp)
    rw [Finset.sum_range_succ, stirling1_self, Int.cast_one, one_smul] at h
    have : u m (Real.log ‖x‖) = R m - ∑ l ∈ Finset.range m,
        ((stirling1 m l : ℤ) : ℝ) • u l (Real.log ‖x‖) := by rw [h]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    exact Finset.sum_le_sum fun l _ => by rw [norm_smul, Real.norm_eq_abs]
  have hb := hinv (fun i => ‖u i (Real.log ‖x‖)‖) (fun i => ‖R i‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) step
  have hS : 0 ≤ ∑ i ∈ Finset.Icc 1 j, ‖R i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsq : (∑ i ∈ Finset.Icc 1 j, ‖R i‖) ^ 2 ≤ j * ∑ i ∈ Finset.Icc 1 j, ‖R i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 j) (f := fun i => ‖R i‖)
    simpa using this
  have hcs : ∑ i ∈ Finset.Icc 1 j, ‖R i‖ ^ 2 ≤
      ∑ i ∈ Finset.Icc 1 j, ‖x‖ ^ (2 * i) * wordSum (fun v => ‖K v x‖ ^ 2) i :=
    Finset.sum_le_sum fun i _ => norm_radialContract_sq_le x i (fun v => K v x)
  calc ‖u j (Real.log ‖x‖)‖ ^ 2 ≤ (A * ∑ i ∈ Finset.Icc 1 j, ‖R i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = A ^ 2 * (∑ i ∈ Finset.Icc 1 j, ‖R i‖) ^ 2 := by ring
    _ ≤ A ^ 2 * (j * ∑ i ∈ Finset.Icc 1 j, ‖R i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ A ^ 2 * (j * ∑ i ∈ Finset.Icc 1 j, ‖x‖ ^ (2 * i) * wordSum (fun v => ‖K v x‖ ^ 2) i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity)) (by positivity)
    _ = _ := by ring

end ThermalCrystals.Ground.ShellRates
