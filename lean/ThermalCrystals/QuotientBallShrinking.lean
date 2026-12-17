import ThermalCrystals.QuotientDyadicLevels

/-! Dyadic shrinking on actual physical ball superlevels, with an explicit source scale. -/
noncomputable section
open MeasureTheory Filter Metric Set
open scoped ENNReal
namespace ThermalCrystals.Interior

private lemma strip_mass {μ : Measure Phys} [IsFiniteMeasure μ] {U : Phys → ℝ}
    (hU : AEStronglyMeasurable U μ) {k l : ℝ} (hkl : k ≤ l) :
    μ.real {x | k < U x ∧ U x ≤ l} = μ.real {x | k < U x} - μ.real {x | l < U x} := by
  have hl : NullMeasurableSet {x | l < U x} μ :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hU
  have hd : Disjoint {x | k < U x ∧ U x ≤ l} {x | l < U x} :=
    Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge hx.2) hy
  have he : {x | k < U x ∧ U x ≤ l} ∪ {x | l < U x} = {x | k < U x} := by
    ext x
    change ((_ ∧ _) ∨ _) ↔ _
    constructor
    · exact fun h => h.elim And.left (lt_of_le_of_lt hkl)
    · intro h
      by_cases h' : l < U x
      · exact Or.inr h'
      · exact Or.inl ⟨h,le_of_not_gt h'⟩
  have hs := measureReal_union₀ hl hd.aedisjoint
  rw [he] at hs
  linarith

/-- Adjacent levels approach the upper bound in geometric steps. -/
def levelDistance (w : ℝ) (i : ℕ) : ℝ := (w/2)/(2:ℝ)^i

theorem levelDistance_succ (w : ℝ) (i : ℕ) : levelDistance w i = 2*levelDistance w (i+1) := by
  simp only [levelDistance,pow_succ]
  ring

theorem levelDistance_pos {w : ℝ} (hw : 0 < w) (i : ℕ) : 0 < levelDistance w i := by
  unfold levelDistance
  positivity

theorem levelDistance_antitone {w : ℝ} (hw : 0 ≤ w) : Antitone (levelDistance w) := by
  apply antitone_nat_of_succ_le
  intro i
  have hz : 0 ≤ levelDistance w (i+1) := by unfold levelDistance; positivity
  linarith only [hz,levelDistance_succ w i]

/-- Exercise the De Giorgi strip and energy inequalities for successive levels of U.
Their scale factors cancel, leaving a count chosen before the center, radius, and levels.
Here K is the forcing after division by the ellipticity floor. -/
theorem shrink_half_levels {C ν : ℝ} (hC : 0 ≤ C) (hν : 0 < ν) :
    ∃ N : ℕ, 0 < N ∧ ∀ (c : Phys) {r M w K : ℝ} (_hr : 0 < r) (_hw : 0 < w)
      (U : Phys → ℝ) (E : ℝ → ℝ),
      let μ := volume.restrict (ball c r)
      let V := volume.real (ball c r)
      AEStronglyMeasurable U μ → V/2 ≤ μ.real {x | U x ≤ M-w/2} →
      K*r^2 ≤ levelDistance w (N+1) →
      (∀ k l, k < l → (l-k)*μ.real {x | U x ≤ k}*μ.real {x | l < U x} ≤
        16*r*V*Real.sqrt (E k)*Real.sqrt (μ.real {x | k<U x ∧ U x≤l})) →
      (∀ k, k < M → K*r^2 ≤ (M-k)/2 → 0 ≤ E k ∧ E k ≤ C*((M-k)/2)^2*r) →
      μ.real {x | M-levelDistance w N < U x} ≤ ν*r^3 := by
  obtain ⟨N,hN,hcount⟩ := choose_level_count (C := 1024*C) hν
  refine ⟨N,hN,?_⟩
  intro c r M w K hr hw U E μ V hU hhalf hsrc hstrip henergy
  let : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (ball c r)) univ < ⊤
    simpa only [Measure.restrict_apply_univ] using (measure_ball_lt_top : volume (ball c r) < ⊤)⟩
  have hVr : V = (Real.pi*4/3)*r^3 := physical_ball_volume c hr.le
  have hV : 0 < V := by rw [hVr]; positivity
  let k := fun i => M-levelDistance w i
  let a := fun i => μ.real {x | k i < U x}
  have hk : Monotone k := fun i j hij => sub_le_sub_left (levelDistance_antitone hw.le hij) M
  have ha : Antitone a := fun i j hij => measureReal_mono (fun _ h => lt_of_le_of_lt (hk hij) h)
  have hfirst : a 0 ≤ (Real.pi*4/3)*r^3 := by
    rw [← hVr]
    change μ.real _ ≤ volume.real _
    rw [← measureReal_restrict_apply_univ (μ := volume) (ball c r)]
    exact measureReal_mono (Set.subset_univ _)
  apply hcount hr ha (fun _ => measureReal_nonneg) hfirst
  intro i hi
  let s := levelDistance w (i+1)
  have hs : 0 < s := levelDistance_pos hw _
  have he : levelDistance w i = 2*s := levelDistance_succ w i
  have hkl : k (i+1)-k i = s := by dsimp [k]; linarith only [he]
  have hki : k i < M := sub_lt_self _ (levelDistance_pos hw _)
  have hlow : V/2 ≤ μ.real {x | U x ≤ k i} := by
    refine hhalf.trans (measureReal_mono ?_)
    intro x hx
    exact (show U x ≤ k 0 by simpa [k,levelDistance] using hx).trans (hk (Nat.zero_le _))
  have hf : K*r^2 ≤ (M-k i)/2 := by
    have hs' := hsrc.trans (levelDistance_antitone hw.le (Nat.succ_le_succ hi.le))
    dsimp [k]
    linarith only [he,hs']
  obtain ⟨hE, hEc⟩ := henergy _ hki hf
  have hstrip' := hstrip (k i) (k (i+1)) (by linarith only [hkl,hs])
  rw [hkl,strip_mass hU (hk (Nat.le_succ i))] at hstrip'
  have h := one_level_shrink hr hs hV (show 0 ≤ a (i+1) from measureReal_nonneg)
    (sub_nonneg.mpr (ha (Nat.le_succ i))) hE hC
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hs.le) measureReal_nonneg).trans hstrip') (by
      have hh : (M-k i)/2 = s := by dsimp [k]; linarith only [he]
      rwa [hh] at hEc)
  exact h

end ThermalCrystals.Interior
