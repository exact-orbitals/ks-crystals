import ThermalCrystals.QuotientOscillationHolder
import ThermalCrystals.QuotientBallShrinking

/-! The two alternatives for the real and reflected weak solution. -/
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal
namespace ThermalCrystals.Interior

/-- One high-level improvement inside a ball of radius 2r. The source is normalized
by the ellipticity floor. Tests for the solution and its negative will be used. -/
def UpperBallImprovement (U : Phys → ℝ) (c : Phys) (r δ J : ℝ) : Prop :=
  ∀ M w : ℝ, 0 < w → (∀ᵐ x ∂volume.restrict (ball c (2*r)), U x ≤ M) →
    volume.real (ball c r)/2 ≤ volume.real (ball c r ∩ {x | U x ≤ M-w/2}) →
    J*r^2 ≤ δ*w → ∀ᵐ x ∂volume.restrict (ball c (r/2)), U x ≤ M-δ*w

private theorem either_half (U : Phys → ℝ) (c : Phys) (r t : ℝ)
    (hU : AEStronglyMeasurable U (volume.restrict (ball c r))) :
    volume.real (ball c r)/2 ≤ volume.real (ball c r ∩ {x | U x ≤ t}) ∨
    volume.real (ball c r)/2 ≤ volume.real (ball c r ∩ {x | t ≤ U x}) := by
  let μ := volume.restrict (ball c r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hnm : NullMeasurableSet {x | t < U x} μ := aestronglyMeasurable_const.nullMeasurableSet_lt hU
  have hd : Disjoint {x | U x ≤ t} {x | t < U x} :=
    Set.disjoint_left.mpr (fun x (hx : U x ≤ t) (hy : t < U x) => (not_lt_of_ge hx) hy)
  have hsub : {x | U x ≤ t} ∪ {x | t < U x} = univ := by ext x; simp [le_or_gt]
  have h := measureReal_union₀ hnm hd.aedisjoint
  rw [hsub] at h
  have h' : μ.real {x | t < U x} ≤ μ.real {x | t ≤ U x} := measureReal_mono (fun x (hx : t < U x) => (show t ≤ U x from hx.le))
  change (volume.restrict (ball c r)).real univ = _ at h
  rw [measureReal_restrict_apply_univ] at h
  by_cases hl : volume.real (ball c r)/2 ≤ μ.real {x | U x ≤ t}
  · left; simpa only [μ,measureReal_restrict_apply' measurableSet_ball,inter_comm] using hl
  · right
    have hge : volume.real (ball c r)/2 ≤ μ.real {x | t ≤ U x} := by linarith
    simpa only [μ,measureReal_restrict_apply' measurableSet_ball,inter_comm] using hge

/-- Either the real component or its negative has at least half the mass below the
midlevel. The forcing alternative loses exactly Jr² in the new width. -/
theorem interval_reduction_of_halves {U : Phys → ℝ} {c : Phys} {r δ J l w : ℝ}
    (hr : 0 < r) (hJ : 0 ≤ J) (hw : 0 ≤ w)
    (hU : AEStronglyMeasurable U (volume.restrict (ball c r)))
    (hin : BallInterval U c (2*r) l w)
    (hp : UpperBallImprovement U c r δ J) (hm : UpperBallImprovement (-U) c r δ J) :
    ∃ l', BallInterval U c (r/2) l' ((1-δ)*w + J*r^2) := by
  have hsmall : ball c (r/2) ⊆ ball c (2*r) := ball_subset_ball (by linarith)
  have hI : ∀ᵐ x ∂volume.restrict (ball c (2*r)), l ≤ U x ∧ U x ≤ l+w :=
    (ae_restrict_iff' measurableSet_ball).mpr hin
  have hf : 0 ≤ J*r^2 := mul_nonneg hJ (sq_nonneg _)
  by_cases hforce : J*r^2 ≤ δ*w ∧ 0 < w
  · rcases either_half U c r (l+w/2) hU with h|h
    · have he := hp (l+w) w hforce.2 (hI.mono fun _ hx => hx.2)
        (by rwa [show l+w-w/2=l+w/2 by ring]) hforce.1
      refine ⟨l,?_⟩
      filter_upwards [hin,(ae_restrict_iff' measurableSet_ball).mp he] with x hx hy
      intro hB
      exact ⟨(hx (hsmall hB)).1,by linarith only [hy hB,hf]⟩
    · have hlow : {x | (-U) x ≤ -l-w/2} = {x | l+w/2 ≤ U x} := by ext x; change (-U x ≤ -l-w/2) ↔ l+w/2 ≤ U x; constructor <;> intro hy <;> linarith
      have he := hm (-l) w hforce.2 (hI.mono fun x hx => by change -U x ≤ -l; linarith only [hx.1])
        (by rwa [hlow]) hforce.1
      refine ⟨l+δ*w,?_⟩
      filter_upwards [hin,(ae_restrict_iff' measurableSet_ball).mp he] with x hx hy
      intro hB
      have hh : -U x ≤ -l-δ*w := hy hB
      exact ⟨by linarith only [hh],by linarith only [(hx (hsmall hB)).2,hf]⟩
  · have hwidth : w ≤ (1-δ)*w+J*r^2 := by
      by_cases hw' : 0 < w
      · have h' : ¬ J*r^2 ≤ δ*w := fun h => hforce ⟨h,hw'⟩
        linarith
      · have := le_antisymm (le_of_not_gt hw') hw
        simp [this,hf]
    refine ⟨l,?_⟩
    filter_upwards [hin] with x hx
    intro hb
    exact ⟨(hx (hsmall hb)).1,(hx (hsmall hb)).2.trans (add_le_add_right hwidth _)⟩

end ThermalCrystals.Interior
