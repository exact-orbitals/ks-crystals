import ThermalCrystals.Ground.TwoHoleShellRatesChartCutoff

/-! # Shell rates: a radial chart cutoff and its plateau -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

open private splits term chartCutoffJet_cons from ThermalCrystals.Ground.HilbertSobolevCutoff

namespace ShellRates

variable {n : ℕ}

/-- The one-dimensional profile of the radial cutoff, as a function of `‖x‖²`. -/
def radialBump {a b : ℝ} (ha : 0 < a) (hab : a < b) : ContDiffBump (0 : ℝ) :=
  ⟨a ^ 2, b ^ 2, by positivity, by nlinarith⟩

/-- A radial smooth cutoff equal to one on `closedBall 0 a` and supported in `closedBall 0 b`. -/
def radialCutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialBump ha hab (‖x‖ ^ 2)

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)
include ha hab

theorem radialCutoff_contDiff : ContDiff ℝ ∞ (radialCutoff (n := n) ha hab) :=
  (radialBump ha hab).contDiff.comp (contDiff_norm_sq ℝ)

theorem radialCutoff_eq_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ a) :
    radialCutoff ha hab x = 1 := by
  apply (radialBump ha hab).one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change ‖x‖ ^ 2 ≤ a ^ 2
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem radialCutoff_eventually_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < a) :
    radialCutoff ha hab =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin n) | ‖y‖ < a} :=
    isOpen_lt continuous_norm continuous_const
  filter_upwards [ho.mem_nhds hx] with y hy
  exact radialCutoff_eq_one ha hab (le_of_lt hy)

theorem radialCutoff_eq_zero {x : EuclideanSpace ℝ (Fin n)} (hx : b ≤ ‖x‖) :
    radialCutoff ha hab x = 0 := by
  apply (radialBump ha hab).zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  change b ^ 2 ≤ ‖x‖ ^ 2
  exact pow_le_pow_left₀ (by linarith) hx 2

theorem radialCutoff_tsupport :
    tsupport (radialCutoff (n := n) ha hab) ⊆ closedBall 0 b := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  rw [mem_closedBall_zero_iff, not_le] at hn
  exact hx (radialCutoff_eq_zero ha hab hn.le)

theorem radialCutoff_hasCompactSupport : HasCompactSupport (radialCutoff (n := n) ha hab) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (radialCutoff_tsupport ha hab)

end ShellRates

section Plateau
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Near a plateau point, every nonempty Cartesian derivative of the cutoff vanishes. -/
theorem ShellRates.hardyCartesianDerivative_plateau {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    ∀ v : List (Fin n), hardyCartesianDerivative χ v =ᶠ[𝓝 x]
      fun _ => if v = [] then (1 : ℝ) else 0
  | [] => by simpa [hardyCartesianDerivative] using h
  | j :: v => by
      have ih := ShellRates.hardyCartesianDerivative_plateau h v
      filter_upwards [ih.eventuallyEq_nhds] with y hy
      simp only [hardyCartesianDerivative, reduceCtorEq, ite_false]
      rw [hy.fderiv_eq]
      simp

/-- On the plateau of the cutoff, the cutoff jet is the original jet, at every order. -/
theorem ShellRates.chartCutoffJet_plateau {χ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ)) :
    ∀ (w : List (Fin n)) (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H),
      chartCutoffJet χ J w x = J w x
  | [], J => by
      rw [chartCutoffJet_nil, h.eq_of_nhds, one_smul]
  | j :: w, J => by
      have hd := ShellRates.hardyCartesianDerivative_plateau h
      rw [chartCutoffJet_cons]
      have key : ∀ t : List (Fin n) × List (Fin n),
          term χ J (j :: t.1, t.2) x + term χ J (t.1, j :: t.2) x =
            term χ (fun b => J (j :: b)) t x := by
        intro t
        have h0 : hardyCartesianDerivative χ (j :: t.1) x = 0 := by
          simpa using (hd (j :: t.1)).eq_of_nhds
        simp [term, h0]
      calc ((splits w).map fun (t : List (Fin n) × List (Fin n)) =>
              term χ J (j :: t.1, t.2) x + term χ J (t.1, j :: t.2) x).sum
          = ((splits w).map fun t => term χ (fun b => J (j :: b)) t x).sum := by
            congr 1
            exact List.map_congr_left fun t _ => key t
        _ = chartCutoffJet χ (fun b => J (j :: b)) w x := rfl
        _ = J (j :: w) x := ShellRates.chartCutoffJet_plateau h w (fun b => J (j :: b))

end Plateau

end ThermalCrystals.Ground
