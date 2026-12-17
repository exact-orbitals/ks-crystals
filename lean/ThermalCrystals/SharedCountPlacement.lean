import ThermalCrystals.SharedCountPhysicalRadius

/-! # Accepted physical lists in the empty-strip factorization

The chart proofs for the strip and clipped radii are adapted from
`DirectCountGibbsCollar.lean`.
The physical gate here is the positive lower multiplier.
-/
noncomputable section
open MeasureTheory Finset Set Metric
open scoped Classical
namespace ThermalCrystals.RadialCountGate
open PhysicalBoundary

private theorem collar_zero {d : ℝ} (hi : 1/2 ≤ d) : upperCountGate (1/4) d = 0 :=
  upperCountGate_zero (by norm_num) (by linarith)

/-- With the whole tested strip in the injective outer chart, success excludes
every old tag from the closed projected strip, including both endpoints. -/
theorem chartCollar_empty {N : ℕ} (S : Lattice) (z : Phys) {Rbig R r ℓ : ℝ}
    (L : Cell → Phys) (left : ∀ q ∈ closedBall z Rbig, L (greenProjection S q)=q)
    (hl : 0 < ℓ) (scale : ℓ ≤ r) (pad : R+ℓ ≤ Rbig) (x : SectorConfig N) :
    let V := greenProjection S '' closedBall z Rbig
    chartCollar V L z r ℓ R x ≠ 0 →
    ∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-R| ≤ ℓ} := by
  classical
  intro V success i
  rintro ⟨q,close,project⟩
  change |‖q-z‖-R| ≤ ℓ at close
  have inBig : q ∈ closedBall z Rbig := by rw [mem_closedBall,dist_eq_norm]; linarith [(abs_le.mp close).2]
  let tags := univ.filter (fun i => (x i).1∈V)
  let w := fun j => collarWeight r ℓ (‖L (x j).1-z‖-R)
  have mem : i ∈ tags := mem_filter.mpr ⟨mem_univ _,⟨q,inBig,project⟩⟩
  have term : 1/2 < w i := by
    dsimp only [w]
    rw [← project,left q inBig,collarWeight_plateau (hl.trans_le scale) _ _ (close.trans scale)]
    exact collarProfile_strip (by rw [abs_div,abs_of_pos hl]; exact (div_le_one hl).2 close)
  have total := single_le_sum (f:=w) (fun j _ => (collarWeight_range r ℓ _).1) mem
  exact success (collar_zero (term.le.trans total))

/-- Every inside sublist of a successful old configuration gets the raw
inverse-six-fifths budget for the actual clipped radii at the same center. -/
theorem chartCollar_inside_widths {N n : ℕ} (S : Lattice) (z : Phys) {Rbig R W r ℓ : ℝ}
    (L : Cell → Phys) (left : ∀ q ∈ closedBall z Rbig, L (greenProjection S q)=q)
    (hl : 0 < ℓ) (hr : 0 < r) (hW : 1 ≤ W) (pad : R ≤ Rbig)
    (x : SectorConfig N) (e : Fin n ↪ Fin N)
    (inside : ∀ i, (x (e i)).1 ∈ greenProjection S '' closedBall z R) :
    let a := fun i => BlobBudget.clippedRadius z R W r (L (x (e i)).1)
    chartCollar (greenProjection S '' closedBall z Rbig) L z r ℓ R x ≠ 0 →
      (∀ i, 0 < a i) ∧ (∑ i, (2*a i/ℓ)^(-(6/5):ℝ)) ≤ 1+n*(r/ℓ)^(-(6/5):ℝ) := by
  classical
  intro a success
  let V := greenProjection S '' closedBall z Rbig
  let T := univ.filter fun j => (x j).1∈V
  let w := fun j => collarWeight r ℓ (‖L (x j).1-z‖-R)
  have maxD : (∑ j ∈ T, w j) ≤ 1/2 := by
    by_contra! bad
    exact success (collar_zero bad.le)
  let y := fun i => L (x (e i)).1
  let d := fun i => R-‖y i-z‖
  have data i : (x (e i)).1∈V ∧ ‖y i-z‖ ≤ R := by
    obtain ⟨q,hq,eqn⟩ := inside i
    have big := closedBall_subset_closedBall pad hq
    refine ⟨⟨q,big,eqn⟩,?_⟩
    change ‖L (x (e i)).1-z‖ ≤ R
    rw [← eqn,left q big,← dist_eq_norm]
    exact mem_closedBall.mp hq
  let near := univ.filter fun i => d i ≤ r
  have image : near.map e ⊆ T := by
    intro j mem
    obtain ⟨i,_,rfl⟩ := mem_map.mp mem
    exact mem_filter.mpr ⟨mem_univ _,(data i).1⟩
  have budget : (∑ i ∈ near, collarProfile (d i/ℓ)) ≤ 1/2 := calc
    _ = ∑ j ∈ near.map e, w j := by
      rw [sum_map]
      apply sum_congr rfl
      intro i hi
      have h := (mem_filter.mp hi).2
      have dep : 0 ≤ d i := sub_nonneg.mpr (data i).2
      change _ = collarWeight r ℓ (‖y i-z‖-R)
      rw [show ‖y i-z‖-R = -(d i) by dsimp [d]; ring,collarWeight_plateau hr _ _ (by simpa [abs_of_nonneg dep] using h)]
      simp [collarProfile,neg_div]
    _ ≤ ∑ j ∈ T, w j := sum_le_sum_of_subset_of_nonneg image fun j _ _ => (collarWeight_range r ℓ _).1
    _ ≤ _ := maxD
  have estimate := collarProfile_clipped_widths z y hr hl hW (fun i => (data i).2) budget le_rfl
  simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using estimate


/-- Each successful placement uses the original tags, the same radius and the
same seam chart as the computed gate. Even an empty interior is included.
Beside the empty strip and the size of the old list, one gets its individual
radius floor and its inverse-six-fifths moment for the finite-rank trial. -/
theorem physical_gate_inside_lists (S : Lattice) (z : Phys) {r a t : ℝ} (hr : 0 < r)
    (ha : 0 < a) (ht : 2*r < t) (pad : t+2*r ≤ a) (fit : 2*a < greenInjectivityRadius S)
    (K α b W : ℝ) (hb : 0 < b) (hW : 1 ≤ W) :
    let ℓ := r/(32*(1+b)*(1+∫ s, collarProfile s))
    let χ := physicalCountProfile S z hr
    let ξ := physicalCountProfile S z ha
    let ρ := physicalCollarProfile S z ℓ hr ht
    ∃ L : Cell → Phys, Measurable L ∧ (∀ q ∈ closedBall z (2*a), L (greenProjection S q)=q) ∧
      ∀ {N : ℕ} (x : SectorConfig N), gate K α b χ ξ ρ x ≠ 0 →
      (∀ i, (x i).1 ∉ greenProjection S '' {q : Phys | |‖q-z‖-t| ≤ ℓ}) ∧
      ∀ {n : ℕ} (e : Fin n ↪ Fin N), (∀ i, (x (e i)).1 ∈ radialCoreBall S z t) →
        let aᵢ := fun i => BlobBudget.clippedRadius z t W r (L (x (e i)).1)
        (n : ℝ) < 2*b ∧ (n : ℝ) ≤ r/ℓ ∧
        (∀ i, greenProjection S (L (x (e i)).1) = (x (e i)).1 ∧ ℓ/2 ≤ aᵢ i) ∧
        (∑ i, (2*aᵢ i/ℓ)^(-(6/5):ℝ)) ≤ 1 + n*(r/ℓ)^(-(6/5):ℝ) := by
  intro ℓ χ ξ ρ
  obtain ⟨_, L, mL, left, _⟩ := BlobBudget.windowGate_lift S z (by linarith : 0 ≤ 2*a) fit
  refine ⟨L, mL, left, ?_⟩
  intro N x hit
  let V := greenProjection S '' closedBall z a
  have small (q) (hq : q ∈ closedBall z a) := left q (closedBall_subset_closedBall (by linarith) hq)
  obtain ⟨lh, lr, _⟩ := physical_collar_width hr hb
  have cap : profileCount ξ.val x < 2*b := by
    by_contra! fail
    exact hit (by change _ * upperCountGate b _ * _ = 0; rw [upperCountGate_zero hb fail]; ring)
  have val : upperCountGate (1/4) (profileCount ρ.val x) = chartCollar V L z r ℓ t x := by
    rw [profileCount_value]
    unfold chartCollar
    congr 1
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    change periodizedSmear S (radialCollar z t r ℓ) (x i).1 = _
    rw [chart_periodized S L small ((radialCollar_support z hr).trans (closedBall_subset_closedBall pad))]
    rfl
  have success : chartCollar V L z r ℓ t x ≠ 0 := by
    intro zero
    exact hit (by change _ * upperCountGate (1/4) (profileCount ρ.val x) = 0; rw [val, zero, mul_zero])
  have room : t+ℓ ≤ a := by linarith
  have strip := chartCollar_empty S z L small lh lr room x success
  refine ⟨strip, ?_⟩
  intro n e inside aᵢ
  let tags := univ.filter fun i => (x i).1 ∈ V
  have sub : univ.map e ⊆ tags := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _, image_mono (closedBall_subset_closedBall (by linarith)) (inside i)⟩
  have nc : (n : ℝ) ≤ taggedCount V x := by
    apply Nat.cast_le.mpr
    simpa using Finset.card_le_card sub
  have upper := (nc.trans (physical_ball_count S z L left ha le_rfl x).1).trans_lt cap
  have nn : 0 ≤ ∫ s, collarProfile s := integral_nonneg fun s => (collarProfile_range s).1.le
  have countWidth : 2*b ≤ r/ℓ := by
    have eqn : r/ℓ = 32*(1+b)*(1+∫ s, collarProfile s) := by
      dsimp only [ℓ]
      field_simp
    rw [eqn]
    nlinarith only [hb, nn, mul_nonneg hb.le nn]
  have widths := chartCollar_inside_widths S z L small lh hr hW (by linarith : t ≤ a) x e inside success
  refine ⟨upper, upper.le.trans countWidth, ?_, widths.2⟩
  intro i
  obtain ⟨q, hq, pos⟩ := inside i
  have finite := closedBall_subset_closedBall (by linarith : t ≤ a) hq
  have lift : L (x (e i)).1 = q := pos ▸ small q finite
  change greenProjection S (L (x (e i)).1) = (x (e i)).1 ∧
    ℓ/2 ≤ BlobBudget.clippedRadius z t W r (L (x (e i)).1)
  rw [lift]
  refine ⟨pos, le_min ?_ ?_⟩
  · have sep : ¬ |‖q-z‖-t| ≤ ℓ := fun near => strip (e i) ⟨q,near,pos⟩
    have dep := mem_closedBall.mp hq
    rw [dist_eq_norm] at dep
    rw [abs_of_nonpos (sub_nonpos.mpr dep)] at sep
    unfold BlobBudget.tagRadius
    linarith
  · linarith [le_mul_of_one_le_left hr.le hW]

end ThermalCrystals.RadialCountGate
