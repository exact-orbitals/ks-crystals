import Mathlib
import ThermalCrystals.Defs

/-!
# From a capped count event to the uniform-center recurrence

The ball regions may use the supercell's local lift. The counting argument
uses their covering inclusions and never uses independence of counts.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ThermalCrystals

/-- One volume, center, and probability law in the uniform tail supremum. -/
structure CoverTailIndex (S : Type*) [MeasurableSpace S] where
  L : ℕ
  center : Phys
  law : Measure S
  probability : IsProbabilityMeasure law

variable {S Y : Type*} [MeasurableSpace S]

/-- The number of tags in a region, cast to the real threshold scale. -/
def regionTagCount {N : ℕ} (position : S → Fin N → Y) (U : Set Y) (ω : S) : ℝ := by
  classical
  exact Nat.cast (Finset.univ.filter (fun a => position ω a ∈ U)).card

/-- Supremum over the admissible indexed supercell laws and physical centers. -/
def coverCountTail (Q : Set (CoverTailIndex S)) (n : ℕ → Phys → S → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ i : Q, i.val.law {ω | s ≤ n i.val.L i.val.center ω}

/-- A finite radius-`r` cover of the larger region at an admissible index.
Every cover center is admissible for the same volume and law. -/
def HasRadiusCountCover (Q : Set (CoverTailIndex S)) (ball : ℕ → Phys → ℝ → Set Y)
    (r R : ℝ) (M : ℕ) (i : CoverTailIndex S) : Prop :=
  ∃ centers : Fin M → Phys,
    (∀ j, {i with center := centers j} ∈ Q) ∧
    ball i.L i.center R ⊆ ⋃ j, ball i.L (centers j) r

/-- Uniform event estimate after transfer from gate mass to the
capped-event probability. Its threshold and
constants are uniform in volume, center and law. -/
def CoverPressureEventBound (Q : Set (CoverTailIndex S)) (Nr Nbig : ℕ → Phys → S → ℝ)
    (A α : ℝ) : Prop :=
  ∃ K₀ ≥ (4 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ (i : Q) (K : ℝ), K₀ ≤ K →
      i.val.law {ω | K ≤ Nr i.val.L i.val.center ω ∧ Nbig i.val.L i.val.center ω ≤ A * K} ≤
        ENNReal.ofReal (C * K ^ (-3 : ℝ)) * i.val.law {ω | K / 2 ≤ Nr i.val.L i.val.center ω} +
          ENNReal.ofReal (C * Real.exp (-c * K ^ (1 + α)))

omit [MeasurableSpace S] in
private theorem regionTagCount_le_total {N : ℕ} (position : S → Fin N → Y) (U : Set Y) (ω : S) :
    regionTagCount position U ω ≤ (N : ℝ) := by
  classical
  unfold regionTagCount
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun a => position ω a ∈ U)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

omit [MeasurableSpace S] in
private theorem regionTagCount_le_cover {N M : ℕ} (position : S → Fin N → Y)
    {U : Set Y} {V : Fin M → Set Y} (hcover : U ⊆ ⋃ j, V j) (ω : S) :
    regionTagCount position U ω ≤ ∑ j, regionTagCount position (V j) ω := by
  classical
  let tags (W : Set Y) := Finset.univ.filter (fun a => position ω a ∈ W)
  have hsub : tags U ⊆ Finset.univ.biUnion (fun j => tags (V j)) := by
    intro a ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcover (Finset.mem_filter.mp ha).2)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hj⟩⟩
  change ((tags U).card : ℝ) ≤ ∑ j, ((tags (V j)).card : ℝ)
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le

variable {tagCount : ℕ → ℕ} {position : ∀ L, S → Fin (tagCount L) → Y}
variable {ball : ℕ → Phys → ℝ → Set Y} {Q : Set (CoverTailIndex S)}

/-- A large-region threshold implies a radius-`r` threshold in some member of its cover.
The probability estimate is a union bound on the same law. -/
theorem cover_count_tail {r R K : ℝ} {M : ℕ} (hM : 0 < M) (i : CoverTailIndex S)
    (hcover : HasRadiusCountCover Q ball r R M i) :
    i.law {ω | K ≤ regionTagCount (position i.L) (ball i.L i.center R) ω} ≤
      (M : ℝ≥0∞) * coverCountTail Q (fun L x => regionTagCount (position L) (ball L x r))
        (K / (M : ℝ)) := by
  classical
  obtain ⟨centers, hin, hregions⟩ := hcover
  let events (j : Fin M) :=
    {ω | K / (M : ℝ) ≤ regionTagCount (position i.L) (ball i.L (centers j) r) ω}
  have hsub : {ω | K ≤ regionTagCount (position i.L) (ball i.L i.center R) ω} ⊆
      ⋃ j, events j := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rw [Set.mem_iUnion]
    by_contra! hall
    have hlt j : regionTagCount (position i.L) (ball i.L (centers j) r) ω < K / (M : ℝ) :=
      lt_of_not_ge (hall j)
    have hnonempty : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hsum := Finset.sum_lt_sum_of_nonempty hnonempty (fun j _ => hlt j)
    have hK : (∑ _ : Fin M, K / (M : ℝ)) = K := by
      have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm,
        div_mul_cancel₀ _ hm]
    exact (not_lt_of_ge (hω.trans (regionTagCount_le_cover (position i.L) hregions ω)))
      (hsum.trans_eq hK)
  refine (measure_mono hsub).trans ((measure_iUnion_le events).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin M, coverCountTail Q (fun L x => regionTagCount (position L) (ball L x r))
        (K / (M : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact le_iSup (fun i' : Q => i'.val.law
        {ω | K / (M : ℝ) ≤ regionTagCount (position i'.val.L) (ball i'.val.L i'.val.center r) ω})
        ⟨{i with center := centers j}, hin j⟩
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem cover_tail_split_at {r R A K : ℝ} {M : ℕ} (hM : 0 < M)
    (i : CoverTailIndex S) {Nr Nbig : ℕ → Phys → S → ℝ}
    (hlower : ∀ ω, regionTagCount (position i.L) (ball i.L i.center r) ω ≤ Nr i.L i.center ω)
    (hbig : ∀ ω, Nbig i.L i.center ω ≤ regionTagCount (position i.L) (ball i.L i.center R) ω)
    (hcover : HasRadiusCountCover Q ball r R M i) :
    i.law {ω | K ≤ regionTagCount (position i.L) (ball i.L i.center r) ω} ≤
      (M : ℝ≥0∞) * coverCountTail Q (fun L x => regionTagCount (position L) (ball L x r))
        (A / (M : ℝ) * K) +
      i.law {ω | K ≤ Nr i.L i.center ω ∧ Nbig i.L i.center ω ≤ A * K} := by
  let B := {ω | A * K ≤ regionTagCount (position i.L) (ball i.L i.center R) ω}
  let E := {ω | K ≤ Nr i.L i.center ω ∧ Nbig i.L i.center ω ≤ A * K}
  have hsub : {ω | K ≤ regionTagCount (position i.L) (ball i.L i.center r) ω} ⊆ B ∪ E := by
    intro ω hω
    rcases le_total (A * K) (Nbig i.L i.center ω) with h | h
    · exact Or.inl (h.trans (hbig ω))
    · exact Or.inr ⟨hω.trans (hlower ω), h⟩
  refine (measure_mono hsub).trans ((measure_union_le B E).trans (add_le_add_left ?_ _))
  rw [div_mul_eq_mul_div]
  exact cover_count_tail (position := position) hM i hcover

/-- Recurrence (Rec) over all admissible volumes, centers and laws. The two covers are
used on large supercells, and the bounded total count excludes small supercells
above a common threshold. -/
theorem cover_tail_rec {r D A α B : ℝ} {M M₁ : ℕ}
    (hM : 0 < M) (hM₁ : 0 < M₁) (_hscale : max (4 : ℝ) (√(M : ℝ) + 1) < A / (M : ℝ))
    {Nr Nbig : ℕ → Phys → S → ℝ} (large : ℕ → Prop)
    (hsmall : ∀ L, ¬ large L → (tagCount L : ℝ) ≤ B)
    (hlower : ∀ (i : Q) ω,
      regionTagCount (position i.val.L) (ball i.val.L i.val.center r) ω ≤ Nr i.val.L i.val.center ω)
    (hupper : ∀ (i : Q) ω,
      Nr i.val.L i.val.center ω ≤ regionTagCount (position i.val.L) (ball i.val.L i.val.center (2 * r)) ω)
    (hbig : ∀ (i : Q) ω,
      Nbig i.val.L i.val.center ω ≤
        regionTagCount (position i.val.L) (ball i.val.L i.val.center ((D + 4) * r)) ω)
    (hcover : ∀ i : Q, large i.val.L →
      HasRadiusCountCover Q ball r ((D + 4) * r) M i.val)
    (hcover₁ : ∀ i : Q, large i.val.L → HasRadiusCountCover Q ball r (2 * r) M₁ i.val)
    (pressure : CoverPressureEventBound {i ∈ Q | large i.L} Nr Nbig A α) :
    let P := coverCountTail Q (fun L x => regionTagCount (position L) (ball L x r))
    ∃ K₀ ≥ (4 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ K ≥ K₀,
      P K ≤ (M : ℝ≥0∞) * P (A / (M : ℝ) * K) +
        ENNReal.ofReal (C * K ^ (-3 : ℝ)) * P (K / (2 * (M₁ : ℝ))) +
        ENNReal.ofReal (C * Real.exp (-c * K ^ (1 + α))) := by
  intro P
  obtain ⟨K₀, hK₀, C, hC, c, hc, hpressure⟩ := pressure
  have hm : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have hm_pos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  refine ⟨max K₀ (B + 1), hK₀.trans (le_max_left _ _), C * (M₁ : ℝ),
    mul_pos hC hm_pos, c, hc, fun K hK => ?_⟩
  apply iSup_le
  intro i
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (hK₀.trans ((le_max_left _ _).trans hK))
  by_cases hi : large i.val.L
  · let E := {ω | K ≤ Nr i.val.L i.val.center ω ∧ Nbig i.val.L i.val.center ω ≤ A * K}
    have hhalf : i.val.law {ω | K / 2 ≤ Nr i.val.L i.val.center ω} ≤
        (M₁ : ℝ≥0∞) * P (K / (2 * (M₁ : ℝ))) := by
      rw [← div_div]
      exact (measure_mono (fun ω hω => (show K / 2 ≤ Nr i.val.L i.val.center ω from hω).trans
        (hupper i ω))).trans (cover_count_tail (position := position) hM₁ i.val (hcover₁ i hi))
    have hD := hpressure ⟨i.val, i.property, hi⟩ K ((le_max_left _ _).trans hK)
    have hcoefficient : ENNReal.ofReal (C * K ^ (-3 : ℝ)) * (M₁ : ℝ≥0∞) =
        ENNReal.ofReal ((C * (M₁ : ℝ)) * K ^ (-3 : ℝ)) := by
      rw [← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hKpos.le _))]
      congr 1
      ring
    have herror : ENNReal.ofReal (C * Real.exp (-c * K ^ (1 + α))) ≤
        ENNReal.ofReal ((C * (M₁ : ℝ)) * Real.exp (-c * K ^ (1 + α))) := by
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC.le hm) (Real.exp_nonneg _))
    have hE : i.val.law E ≤
        ENNReal.ofReal ((C * (M₁ : ℝ)) * K ^ (-3 : ℝ)) * P (K / (2 * (M₁ : ℝ))) +
          ENNReal.ofReal ((C * (M₁ : ℝ)) * Real.exp (-c * K ^ (1 + α))) := by
      refine hD.trans (add_le_add ?_ herror)
      rw [← hcoefficient, mul_assoc]
      exact mul_le_mul_right hhalf _
    exact (cover_tail_split_at hM i.val (hlower i) (hbig i) (hcover i hi)).trans
      ((add_le_add_right hE _).trans_eq (add_assoc _ _ _).symm)
  · have hNK : (tagCount i.val.L : ℝ) < K :=
      (hsmall i.val.L hi).trans_lt (lt_of_lt_of_le (by linarith : B < B + 1)
        ((le_max_right _ _).trans hK))
    have hempty : {ω | K ≤ regionTagCount (position i.val.L) (ball i.val.L i.val.center r) ω} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω =>
        (not_le_of_gt hNK) ((show K ≤ _ from hω).trans (regionTagCount_le_total _ _ ω))
    rw [hempty, measure_empty]
    exact bot_le

end ThermalCrystals
