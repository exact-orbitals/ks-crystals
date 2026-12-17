import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Simultaneous good radii

The radius selection uses the
centered weak `(1,1)` bound. The proof below derives the needed bound from Mathlib's Vitali
covering lemma and applies it to closed intervals, so atoms on interval endpoints count.
-/

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace ThermalCrystals

/-- A radial measure of mass at most `3 A K` admits a measurable set of good radii in
`[D r, (D + 1) r]` of length at least `3 r / 4`. On that set every centered closed interval of
half-width `h > 0` has mass at most `96 A K h / r`. The same bound holds for non-atomic measures. -/
theorem good_radii_measure (μ : Measure ℝ) {D r A K : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hK : 0 < K) (hmass : μ univ ≤ ENNReal.ofReal (3 * A * K)) :
    ∃ G ⊆ Icc (D * r) ((D + 1) * r), MeasurableSet G ∧
      ENNReal.ofReal (3 / 4 * r) ≤ volume G ∧
      ∀ R ∈ G, ∀ h > 0, μ (closedBall R h) ≤ ENNReal.ofReal (96 * A * K * h / r) := by
  let t : Set (ℝ × ℝ) := {a | 0 < a.2 ∧ ENNReal.ofReal (96 * A * K * a.2 / r) <
    μ (closedBall a.1 a.2)}
  have htBound : ∀ a ∈ t, a.2 ≤ r := by
    intro a ha
    apply le_of_not_gt
    intro h
    have hthreshold : 3 * A * K ≤ 96 * A * K * a.2 / r := by
      apply (le_div_iff₀ hr).2
      have hAKr : 0 ≤ A * K * r := by positivity
      have hAKdiff : 0 ≤ (A * K) * (a.2 - r) :=
        mul_nonneg (mul_pos hA hK).le (sub_nonneg.mpr h.le)
      nlinarith
    exact (not_lt_of_ge ((measure_mono (subset_univ _)).trans
      (hmass.trans (ENNReal.ofReal_le_ofReal hthreshold)))) ha.2
  obtain ⟨u, hut, hdisj, hcover⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    t Prod.fst Prod.snd r htBound 4 (by norm_num)
  have huCount : u.Countable := hdisj.countable_of_nonempty_interior fun a ha =>
    ⟨a.1, ball_subset_interior_closedBall (mem_ball_self (hut ha).1)⟩
  let _ : Countable u := huCount.to_subtype
  let small (a : u) : Set ℝ := closedBall a.val.1 a.val.2
  let large (a : u) : Set ℝ := closedBall a.val.1 (4 * a.val.2)
  let excluded := ⋃ a, large a
  let factor := r / (12 * A * K)
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  have hvol (a : u) : volume (large a) ≤ ENNReal.ofReal factor * μ (small a) := by
    rw [show volume (large a) = ENNReal.ofReal (2 * (4 * a.val.2)) from Real.volume_closedBall _ _]
    have ha : a.val ∈ t := hut a.property
    calc
      _ = ENNReal.ofReal factor * ENNReal.ofReal (96 * A * K * a.val.2 / r) := by
        rw [← ENNReal.ofReal_mul hfactor]
        congr 1
        dsimp [factor]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha.2.le zero_le
  have hsum : (∑' a : u, μ (small a)) ≤ μ univ := by
    have hpair : Pairwise fun a b => Disjoint (small a) (small b) := by
      intro a b hab
      exact hdisj a.property b.property (fun h => hab (Subtype.ext h))
    rw [← measure_iUnion hpair (fun _ => measurableSet_closedBall)]
    exact measure_mono (subset_univ _)
  have hexcluded : volume excluded ≤ ENNReal.ofReal (r / 4) := calc
    _ ≤ ∑' a, volume (large a) := measure_iUnion_le large
    _ ≤ ∑' a, ENNReal.ofReal factor * μ (small a) := tsum_le_tsum hvol
    _ = ENNReal.ofReal factor * (∑' a, μ (small a)) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal factor * ENNReal.ofReal (3 * A * K) :=
      mul_le_mul_of_nonneg_left (hsum.trans hmass) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hfactor]
      congr 1
      dsimp [factor]
      field_simp
      ring
  let I := Icc (D * r) ((D + 1) * r)
  have hI : volume I = ENNReal.ofReal r := by
    rw [Real.volume_Icc]
    congr 1
    ring
  refine ⟨I \ excluded, sdiff_subset,
    measurableSet_Icc.diff (MeasurableSet.iUnion (fun _ => measurableSet_closedBall)), ?_, ?_⟩
  · calc
      ENNReal.ofReal (3 / 4 * r) = ENNReal.ofReal r - ENNReal.ofReal (r / 4) := by
        rw [← ENNReal.ofReal_sub r (by positivity : 0 ≤ r / 4)]
        congr 1
        ring
      _ ≤ volume I - volume excluded := by rw [hI]; exact tsub_le_tsub_left hexcluded _
      _ ≤ volume (I \ excluded) := le_measure_sdiff
  · intro R hR h hh
    apply le_of_not_gt
    intro hbad
    obtain ⟨b, hbu, hb⟩ := hcover (R, h) ⟨hh, hbad⟩
    exact hR.2 (mem_iUnion.mpr ⟨⟨b, hbu⟩, hb (mem_closedBall_self hh.le)⟩)

/-- For the empirical counting measure, the good-radius bound at `2 κ r / (B K)` makes
that closed strip empty when `2 · 96 · A · κ / B < 1`. Each tag contributes unit mass,
including when multiple tags share the same radius. -/
theorem good_radius_empty_strip {ι : Type*} [Fintype ι] (ρ : ι → ℝ)
    {R r A K κ B : ℝ} (hr : 0 < r) (hK : 0 < K) (hκ : 0 < κ) (hB : 0 < B)
    (hsmall : 2 * 96 * A * κ / B < 1)
    (hgood : ∀ h > 0, (∑ i, Measure.dirac (ρ i)) (closedBall R h) ≤
      ENNReal.ofReal (96 * A * K * h / r)) :
    ∀ i, ρ i ∉ closedBall R (2 * κ * r / (B * K)) := by
  classical
  let h := 2 * κ * r / (B * K)
  have hh : 0 < h := by dsimp [h]; positivity
  have hlt : ENNReal.ofReal (96 * A * K * h / r) < 1 := by
    have heq : 96 * A * K * h / r = 2 * 96 * A * κ / B := by
      dsimp [h]
      field_simp
    rw [heq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2 hsmall
  intro i hi
  have hone : 1 ≤ (∑ j, Measure.dirac (ρ j)) (closedBall R h) := by
    rw [sum_apply]
    calc
      1 = Measure.dirac (ρ i) (closedBall R h) := (Measure.dirac_apply_of_mem hi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => Measure.dirac (ρ j) (closedBall R h))
        (fun _ _ => zero_le) (Finset.mem_univ i)
  exact (not_lt_of_ge hone) ((hgood h hh).trans_lt hlt)

end ThermalCrystals
