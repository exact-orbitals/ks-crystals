import ThermalCrystals.Ground.ShellExcision

/-! # Placement of disjoint annuli and their local count budget -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ShellExcision
open PhysicalBoundary RadialCountGate

def width (b : ℝ) (J : ℕ) : ℝ := b / (16 * J)

def radius (b : ℝ) {J : ℕ} (i : Fin J) : ℝ :=
  b / 2 + (4 * (i.val : ℝ) + 2) * width b J

theorem width_pos {b : ℝ} {J : ℕ} (hb : 0 < b) (hJ : 0 < J) : 0 < width b J := by
  unfold width
  positivity

theorem radius_bounds {b : ℝ} {J : ℕ} (hb : 0 < b) (i : Fin J) :
    2 * width b J < radius b i ∧ radius b i + width b J < b := by
  have Jpos : 0 < J := Nat.zero_lt_of_lt i.isLt
  have hw := width_pos hb Jpos
  have h : (i.val : ℝ) + 1 ≤ J := by exact_mod_cast i.isLt
  have mass : 16 * J * width b J = b := by
    unfold width
    field_simp
  unfold radius
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg i.val) hw.le]
  · nlinarith [mul_le_mul_of_nonneg_right h hw.le]

theorem disjoint_intervals {b : ℝ} {J : ℕ} (hb : 0 < b) {i k : Fin J} {t : ℝ}
    (hi : |t-radius b i| < width b J) (hk : |t-radius b k| < width b J) : i = k := by
  have hw := width_pos hb (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨hi₁,hi₂⟩ := abs_lt.mp hi
  obtain ⟨hk₁,hk₂⟩ := abs_lt.mp hk
  unfold radius at *
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · have h' : (i.val : ℝ)+1 ≤ k.val := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_right h' hw.le, hi₂, hk₁, hw]
  · have h' : (k.val : ℝ)+1 ≤ i.val := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_right h' hw.le, hk₂, hi₁, hw]

def shellBump (S : Lattice) (y : Phys) {b : ℝ} (hb : 0 < b) {J : ℕ} (i : Fin J) :
    WardPilot.Profile S :=
  bumpProfile S y (width_pos hb (Nat.zero_lt_of_lt i.isLt))
    (by have := (radius_bounds hb i).1; have := width_pos hb (Nat.zero_lt_of_lt i.isLt); linarith :
      width b J < radius b i)

def hole (S : Lattice) (y : Phys) {b : ℝ} (hb : 0 < b) {J : ℕ} (i : Fin J) :
    WardPilot.Profile S := excise (shellBump S y hb i)

/-- A radial core given in the receiver-minus-particle convention for the physical packet. -/
theorem hole_zero_on_core (S : Lattice) (y : Phys) {b : ℝ} (hb : 0 < b)
    (L : Cell → Phys) (left : ∀ x ∈ closedBall y (2*b), L (greenProjection S x) = x)
    {J : ℕ} (i : Fin J) {θ : Cell} (core : greenProjection S y - θ ∈
      greenProjection S '' {v : Phys | |‖v‖-radius b i| ≤ width b J / 2}) :
    (hole S y hb i).val θ = 0 := by
  obtain ⟨v, hv, he⟩ := core
  change |‖v‖ - radius b i| ≤ width b J / 2 at hv
  obtain ⟨lo,hi⟩ := radius_bounds hb i
  have hw := width_pos hb (Nat.zero_lt_of_lt i.isLt)
  have vs : y-v ∈ closedBall y (2*b) := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    linarith [(abs_le.mp hv).2]
  have proj : greenProjection S (y-v) = θ := by
    rw [PhysicalBoundary.greenProjection_sub, he]
    abel
  have ch := (bumpProfile_chart S y hw (by linarith : width b J < radius b i)
    (by linarith : radius b i + width b J ≤ 2*b) L left θ 0).1
  have ec : (shellBump S y hb i).val θ = 1 := by
    unfold shellBump
    rw [ch, ← proj, indicator_of_mem (mem_image_of_mem _ vs), left _ vs]
    apply annulusBump_core y hw
    simpa using hv
  change 1 - (shellBump S y hb i).val θ * (shellBump S y hb i).val θ = 0
  rw [ec]; norm_num

/-- At a single particle at most one shell at a fixed level can lose amplitude.
The smooth ball count dominates that loss, including across a cell seam. -/
theorem hole_deficit (S : Lattice) (y : Phys) {b : ℝ} (hb : 0 < b)
    (L : Cell → Phys) (left : ∀ x ∈ closedBall y (2*b), L (greenProjection S x) = x)
    (J : ℕ) (θ : Cell) :
    (∑ i : Fin J, (1 - ((hole S y hb i).val θ)^2)) ≤ (physicalCountProfile S y hb).val θ := by
  classical
  let D := closedBall y (2*b)
  let V := greenProjection S '' D
  let H := hole S y hb (J := J)
  let P := shellBump S y hb (J := J)
  have C := (countProfile_chart S y hb L left θ 0).1
  change (∑ i : Fin J, (1 - ((H i).val θ) ^ 2)) ≤ _
  have localize (i : Fin J) :
      (P i).val θ = V.indicator (fun t => annulusBump y (radius b i) (width b J) (L t)) θ := by
    obtain ⟨lo,hi⟩ := radius_bounds hb i
    have hw := width_pos hb (Nat.zero_lt_of_lt i.isLt)
    exact (bumpProfile_chart S y hw (by linarith : width b J < radius b i)
      (by linarith : radius b i + width b J ≤ 2*b) L left θ 0).1
  have zero (i : Fin J) (h : (P i).val θ = 0) : 1-(H i).val θ ^ 2 = 0 := by
    change 1-(1-(P i).val θ*(P i).val θ)^2 = 0
    simp [h]
  rw [C]
  by_cases inside : θ ∈ V
  · rw [indicator_of_mem inside]
    have active (i : Fin J) (hh : (P i).val θ ≠ 0) :
        |‖L θ-y‖-radius b i| < width b J := by
      apply lt_of_not_ge
      intro h
      exact hh ((localize i).trans (by
        rw [indicator_of_mem inside]; exact annulusBump_zero y (width_pos hb (Nat.zero_lt_of_lt i.isLt)) h))
    by_cases ex : ∃ i, (P i).val θ ≠ 0
    · obtain ⟨i, hii⟩ := ex
      rw [Finset.sum_eq_single i]
      · have hi := active i hii
        have d : L θ ∈ closedBall y b := by
          rw [mem_closedBall, dist_eq_norm]
          linarith [(abs_lt.mp hi).2, (radius_bounds hb i).2]
        rw [ballCount_plateau y hb d]
        nlinarith [sq_nonneg ((H i).val θ)]
      · intro k _ hki
        apply zero
        by_contra h
        exact hki (disjoint_intervals hb (active k h) (active i hii))
      · simp
    · push Not at ex
      simp only [fun i => zero i (ex i), Finset.sum_const_zero]
      exact (ballCount_range y b (L θ)).1
  · rw [indicator_of_notMem inside]
    have e (i : Fin J) : (P i).val θ = 0 := by rw [localize, indicator_of_notMem inside]
    simp only [fun i => zero i (e i), Finset.sum_const_zero, le_refl]

/-- The count cutoff costs one power of the local count and two inverse powers
of its radius. All estimates use the same embedded physical ball. -/
theorem count_bounds : ∃ C ≥ (0 : ℝ), ∀ (S : Lattice) (y : Phys) {b : ℝ} (hb : 0 < b),
    2*b < greenInjectivityRadius S → ∀ {n : ℕ} (q : SectorConfig n),
    let P := physicalCountProfile S y hb
    let k := profileCount P.val q
    0 ≤ k ∧ k ≤ n ∧ k ≤ taggedCount (radialCoreBall S y (2*b)) q ∧
    (∑ i, ∑ j, (P.d j (q i).1)^2) ≤ C/b^2*k := by
  obtain ⟨C,hC,cost⟩ := ballCount_budget
  refine ⟨C,hC,?_⟩
  intro S y b hb fit n q P k
  obtain ⟨_,L,_,left,_⟩ := BlobBudget.windowGate_lift S y (by positivity : 0 ≤ 2*b) fit
  have cover := physical_ball_count S y L left hb le_rfl q
  have chart (θ : Cell) : 0 ≤ P.val θ ∧ P.val θ ≤ 1 := by
    rw [(countProfile_chart S y hb L left θ 0).1]
    by_cases h : θ ∈ greenProjection S '' closedBall y (2*b)
    · rw [indicator_of_mem h]
      exact ballCount_range _ _ _
    · simp [indicator_of_notMem h]
  have kv : k = ∑ i, P.val (q i).1 := profileCount_value P.val q
  refine ⟨kv ▸ Finset.sum_nonneg fun i _ => (chart (q i).1).1, ?_, cover.2, ?_⟩
  · rw [kv]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => (chart (q i).1).2)
  · have each (i : Fin n) : ∑ j, (b * P.d j (q i).1)^2 ≤ C * P.val (q i).1 :=
      (chart_profile_gradient S (ballCount_smooth y b)
        ((isCompact_closedBall y (2*b)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support y hb))
        L left (ballCount_support y hb) b C (fun x => (ballCount_range y b x).1)
        (cost y hb le_rfl) (q i).1).2
    have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
    simp only [mul_pow, ← Finset.mul_sum, ← kv] at total
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hb)]
    linarith

/-- Uniform one-particle exclusion estimate in terms of the number of shell intervals. -/
theorem hole_bounds : ∃ C ≥ (0 : ℝ), ∀ (S : Lattice) (y : Phys) {b : ℝ} (hb : 0 < b),
    2*b < greenInjectivityRadius S → ∀ {J : ℕ} (i : Fin J) (θ : Cell),
    let H := hole S y hb i
    0 ≤ H.val θ ∧ H.val θ ≤ 1 ∧
    (∑ a, (H.d a θ)^2) ≤ (C/b^2)*(J:ℝ)^2*(1-(H.val θ)^2) := by
  obtain ⟨C,hC,cost⟩ := shell_cost
  refine ⟨256*C, by positivity, ?_⟩
  intro S y b hb fit J i θ H
  obtain ⟨_,L,_,left,_⟩ := BlobBudget.windowGate_lift S y (by positivity : 0 ≤ 2*b) fit
  have hw := width_pos hb (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨lo,hi⟩ := radius_bounds hb i
  obtain ⟨h0,h1,der⟩ := cost S y hw (by linarith : width b J < radius b i)
    (by linarith : radius b i + width b J ≤ 2*b) L left θ
  refine ⟨h0,h1,?_⟩
  change (∑ a, (width b J * H.d a θ)^2) ≤ C * (1 - (H.val θ)^2) at der
  simp only [mul_pow, ← Finset.mul_sum] at der
  have Jpos : 0 < (J:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  calc
    _ ≤ C * (1 - (H.val θ)^2) / (width b J)^2 :=
      (le_div_iff₀ (sq_pos_of_pos hw)).2 (by linarith)
    _ = _ := by unfold width; field_simp; ring

end ThermalCrystals.Ground.ShellExcision
