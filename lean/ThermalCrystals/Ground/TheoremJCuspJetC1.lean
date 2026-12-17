import ThermalCrystals.Ground.TheoremJCuspLeavesStatements

/-! # Proof of the jet differentiability leaf

The one-point little-o Taylor expansion `jet_taylor_littleO_at` at `n = p = 3` has the remainder
`w ‖h‖ * ‖h‖^{3/2}` with `w r → 0` as `r → 0⁺`. Since `‖h‖^{3/2} ≤ ‖h‖` for `‖h‖ ≤ 1`, the
remainder is `o(‖h‖)`, which is Fréchet differentiability with the stated derivative.
-/

noncomputable section
open Set Metric Filter MeasureTheory Topology
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

/-- The ball-average representative of a Hilbert–Sobolev jet of order three in `ℝ³` is
differentiable everywhere, with derivative given by the first-order jet representatives. -/
theorem theoremJ_cusp_jetC1_holds : theoremJ_cusp_jetC1_statement := by
  intro H _ _ _ _ _ J hJ x
  obtain ⟨w, hmono, hnn, hlim, hb⟩ := jet_taylor_littleO_at 3 3 (by norm_num) H J hJ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hδw⟩ : ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ → w r ≤ c := by
    have := (hlim.eventually (gt_mem_nhds hc))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
    obtain ⟨δ, hδ, h⟩ := this
    exact ⟨δ, hδ, fun r hr hrδ => (h (by simpa [abs_of_pos hr] using hrδ) hr).le⟩
  have hball : ball (0 : Phys) (min δ 1) ∈ 𝓝 (0 : Phys) := ball_mem_nhds _ (lt_min hδ one_pos)
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff, lt_min_iff] at hh
  obtain ⟨hhδ, hh1⟩ := hh
  have key := hb x (x + h)
  have hxh : x + h - x = h := by abel
  rw [hxh] at key
  have hL : (∑ j : Fin 3, (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).smulRight
      (hilbertRep (J [j]) x)) h = ∑ j : Fin 3, h j • hilbertRep (J [j]) x := by
    simp
  rw [hL]
  rcases eq_or_ne h 0 with rfl | hne
  · simp
  have hpos : 0 < ‖h‖ := norm_pos_iff.2 hne
  have hpow : ‖h‖ ^ (3 / 2 : ℝ) ≤ ‖h‖ := by
    calc ‖h‖ ^ (3 / 2 : ℝ) = ‖h‖ * ‖h‖ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
      _ ≤ ‖h‖ * 1 := by
          gcongr
          exact Real.rpow_le_one hpos.le hh1.le (by norm_num)
      _ = ‖h‖ := mul_one _
  calc ‖hilbertRep (J []) (x + h) - hilbertRep (J []) x - ∑ j : Fin 3, h j • hilbertRep (J [j]) x‖
      ≤ w ‖h‖ * ‖h‖ ^ (3 / 2 : ℝ) := key
    _ ≤ c * ‖h‖ := by
        calc w ‖h‖ * ‖h‖ ^ (3 / 2 : ℝ) ≤ w ‖h‖ * ‖h‖ :=
              mul_le_mul_of_nonneg_left hpow (hnn _)
          _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (hδw _ hpos hhδ) hpos.le
    _ = c * ‖h‖ := rfl

end ThermalCrystals.Ground
