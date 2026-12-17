import ThermalCrystals.Defs

/-!
# Canonical finite occupation mixtures
Every atom has the same exact integer total.
-/

open Finset

noncomputable section

namespace ThermalCrystals.CanonicalOccupations

/-- Finite probability table of integer occupations. Repeated vectors are allowed;
summing their weights gives the associated finitely supported probability. -/
structure OccupationMixture {ι : Type} [Fintype ι] (Z : ι → ℝ) (q : ℤ) where
  Atom : Type
  [finiteAtom : Fintype Atom]
  weight : Atom → ℝ
  occupation : Atom → ι → ℤ
  nonneg : ∀ a, 0 ≤ weight a
  mass : (∑ a, weight a) = 1
  canonical : ∀ a, (∑ i, occupation a i) = q
  bounds : ∀ a i, ⌊Z i⌋ ≤ occupation a i ∧ occupation a i ≤ ⌈Z i⌉
  mean : ∀ i, (∑ a, weight a * (occupation a i : ℝ)) = Z i

attribute [instance] OccupationMixture.finiteAtom

/-- Coordinates that have not reached an integer. -/
def fractionalSites {ι : Type} [Fintype ι] (Z : ι → ℝ) : Finset ι :=
  univ.filter fun i => (⌊Z i⌋ : ℝ) ≠ Z i

/-- Integer-coordinate data has a single canonical atom. -/
theorem pure_mixture {ι : Type} [Fintype ι] (Z : ι → ℝ) (q : ℤ)
    (hsum : (∑ i, Z i) = (q : ℝ)) (hint : ∀ i, (⌊Z i⌋ : ℝ) = Z i) :
    Nonempty (OccupationMixture Z q) := by
  classical
  refine ⟨{ Atom := Unit
            weight := fun _ => 1
            occupation := fun _ i => ⌊Z i⌋
            nonneg := fun _ => zero_le_one
            mass := by simp
            canonical := fun _ => ?_
            bounds := fun _ i => ⟨le_rfl, Int.floor_le_ceil (Z i)⟩
            mean := fun i => by simpa using hint i }⟩
  have hcast : ((∑ i, ⌊Z i⌋ : ℤ) : ℝ) = (q : ℝ) := by
    push_cast
    simpa only [hint] using hsum
  exact_mod_cast hcast

/-- Combine two finite tables, preserving canonical count and coordinate means. -/
theorem interpolate_mixtures {ι : Type} [Fintype ι] {X Y Z : ι → ℝ} {q : ℤ} {t : ℝ}
    (μ : OccupationMixture Y q) (ν : OccupationMixture Z q)
    (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hY : ∀ i, ⌊X i⌋ ≤ ⌊Y i⌋ ∧ ⌈Y i⌉ ≤ ⌈X i⌉)
    (hZ : ∀ i, ⌊X i⌋ ≤ ⌊Z i⌋ ∧ ⌈Z i⌉ ≤ ⌈X i⌉)
    (hX : ∀ i, X i = t * Y i + (1 - t) * Z i) :
    Nonempty (OccupationMixture X q) := by
  classical
  refine ⟨{ Atom := μ.Atom ⊕ ν.Atom
            weight := Sum.elim (fun a => t * μ.weight a) (fun b => (1 - t) * ν.weight b)
            occupation := Sum.elim μ.occupation ν.occupation
            nonneg := ?_
            mass := ?_
            canonical := ?_
            bounds := ?_
            mean := ?_ }⟩
  · intro a
    cases a with
    | inl a => exact mul_nonneg ht (μ.nonneg a)
    | inr b => exact mul_nonneg (sub_nonneg.mpr ht1) (ν.nonneg b)
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, μ.mass, ν.mass]
    ring
  · intro a
    cases a with
    | inl a => exact μ.canonical a
    | inr b => exact ν.canonical b
  · intro a i
    cases a with
    | inl a => exact ⟨(hY i).1.trans (μ.bounds a i).1, (μ.bounds a i).2.trans (hY i).2⟩
    | inr b => exact ⟨(hZ i).1.trans (ν.bounds b i).1, (ν.bounds b i).2.trans (hZ i).2⟩
  · intro i
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← mul_sum, μ.mean, ν.mean]
    exact (hX i).symm

/-- Opposite coordinate shifts preserve the total count. -/
def pairShift {ι : Type} (X : ι → ℝ) (i j : ι) (t : ℝ) : ι → ℝ :=
  by
    classical
    exact fun k => X k + (if k = i then t else 0) - (if k = j then t else 0)

theorem pairShift_sum {ι : Type} [Fintype ι] (X : ι → ℝ) (i j : ι) (t : ℝ) :
    (∑ k, pairShift X i j t k) = ∑ k, X k := by
  classical
  simp only [pairShift, sum_sub_distrib, sum_add_distrib]
  simp

/-- Integer total excludes exactly one fractional coordinate. -/
theorem second_fractional_site {ι : Type} [Fintype ι] {X : ι → ℝ} {q : ℤ}
    (hsum : (∑ k, X k) = (q : ℝ)) {i : ι} (hi : (⌊X i⌋ : ℝ) ≠ X i) :
    ∃ j, j ≠ i ∧ (⌊X j⌋ : ℝ) ≠ X j := by
  classical
  by_contra h
  have hother : ∀ j, j ≠ i → (⌊X j⌋ : ℝ) = X j := by
    simpa only [not_exists, not_and, not_not] using h
  let z : ℤ := q - ∑ j ∈ univ.erase i, ⌊X j⌋
  have hrest : ((∑ j ∈ univ.erase i, ⌊X j⌋ : ℤ) : ℝ) =
      ∑ j ∈ univ.erase i, X j := by
    push_cast
    apply sum_congr rfl
    intro j hj
    exact hother j (mem_erase.mp hj).1
  have hz : (z : ℝ) = X i := by
    dsimp only [z]
    rw [Int.cast_sub, hrest]
    have he := sum_erase_add univ (fun j => X j) (mem_univ i)
    linarith
  apply hi
  rw [← hz]
  simp

/-- The first-boundary interval can only tighten floor and ceiling constraints. -/
theorem nested_integer_bounds {x y : ℝ}
    (h : (⌊x⌋ : ℝ) ≤ y ∧ y ≤ (⌈x⌉ : ℝ)) :
    ⌊x⌋ ≤ ⌊y⌋ ∧ ⌈y⌉ ≤ ⌈x⌉ :=
  ⟨Int.le_floor.mpr h.1, Int.ceil_le.mpr h.2⟩

/-- A coordinate already integral cannot move within its floor/ceiling interval. -/
theorem integer_preserved {x y : ℝ}
    (h : (⌊x⌋ : ℝ) ≤ y ∧ y ≤ (⌈x⌉ : ℝ))
    (hx : (⌊x⌋ : ℝ) = x) : (⌊y⌋ : ℝ) = y := by
  have hc : ⌈x⌉ = ⌊x⌋ := by rw [← hx]; simp
  have hy : y = (⌊x⌋ : ℝ) := le_antisymm (by simpa only [hc] using h.2) h.1
  rw [hy]
  simp

/-- Reaching an integer boundary strictly decreases the induction measure. -/
theorem fractional_count_decreases {ι : Type} [Fintype ι] {X Y : ι → ℝ}
    (hb : ∀ k, (⌊X k⌋ : ℝ) ≤ Y k ∧ Y k ≤ (⌈X k⌉ : ℝ))
    {i : ι} (hi : (⌊X i⌋ : ℝ) ≠ X i) (hyi : (⌊Y i⌋ : ℝ) = Y i) :
    (fractionalSites Y).card < (fractionalSites X).card := by
  classical
  have hsub : fractionalSites Y ⊆ fractionalSites X := by
    intro k hk
    simp only [fractionalSites, mem_filter, mem_univ, true_and] at hk ⊢
    exact fun hx => hk (integer_preserved (hb k) hx)
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
  intro heq
  have hx : i ∈ fractionalSites X := by simp [fractionalSites, hi]
  have hy : i ∉ fractionalSites Y := by simp [fractionalSites, hyi]
  exact hy (heq.symm ▸ hx)

/-- The positive move stops at the first integer boundary. At least one of the two
fractional coordinates is removed, and no integral coordinate becomes fractional. -/
theorem first_boundary_move {ι : Type} [Fintype ι] {X : ι → ℝ} {i j : ι}
    (hij : i ≠ j) (hi : (⌊X i⌋ : ℝ) ≠ X i) (hj : (⌊X j⌋ : ℝ) ≠ X j) :
    let p := min ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ))
    0 < p ∧
    (∀ k, (⌊X k⌋ : ℝ) ≤ pairShift X i j p k ∧
      pairShift X i j p k ≤ (⌈X k⌉ : ℝ)) ∧
    (fractionalSites (pairShift X i j p)).card < (fractionalSites X).card := by
  classical
  dsimp only
  let p := min ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ))
  have hli : (⌊X i⌋ : ℝ) ≤ X i := Int.floor_le _
  have hui : X i ≤ (⌈X i⌉ : ℝ) := Int.le_ceil _
  have hlj : (⌊X j⌋ : ℝ) ≤ X j := Int.floor_le _
  have huj : X j ≤ (⌈X j⌉ : ℝ) := Int.le_ceil _
  have his : X i < (⌈X i⌉ : ℝ) := lt_of_le_of_ne hui (by
    intro he
    apply hi
    rw [he]
    simp)
  have hjs : (⌊X j⌋ : ℝ) < X j := lt_of_le_of_ne hlj hj
  have hp : 0 < p := lt_min (sub_pos.mpr his) (sub_pos.mpr hjs)
  have hp1 : p ≤ (⌈X i⌉ : ℝ) - X i := min_le_left _ _
  have hp2 : p ≤ X j - (⌊X j⌋ : ℝ) := min_le_right _ _
  have hb : ∀ k, (⌊X k⌋ : ℝ) ≤ pairShift X i j p k ∧
      pairShift X i j p k ≤ (⌈X k⌉ : ℝ) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp only [pairShift, ite_true, ite_eq_right hij, sub_zero]
      constructor <;> linarith
    · by_cases hkj : k = j
      · subst k
        simp only [pairShift, ite_eq_right hij.symm, ite_true, add_zero]
        constructor <;> linarith
      · simp only [pairShift, ite_eq_right hki, ite_eq_right hkj, add_zero, sub_zero]
        exact ⟨Int.floor_le _, Int.le_ceil _⟩
  refine ⟨hp, hb, ?_⟩
  rcases le_total ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ)) with hle | hle
  · apply fractional_count_decreases hb hi
    have he : pairShift X i j p i = (⌈X i⌉ : ℝ) := by
      simp only [pairShift, ite_true, ite_eq_right hij, sub_zero, p, min_eq_left hle]
      ring
    rw [he]
    simp
  · apply fractional_count_decreases hb hj
    have he : pairShift X i j p j = (⌊X j⌋ : ℝ) := by
      simp only [pairShift, ite_eq_right hij.symm, ite_true, add_zero, p, min_eq_right hle]
      ring
    rw [he]
    simp

/-- A finite canonical occupation table exists for every finite real vector with integer
sum. Positivity is unnecessary: shifting by the integer floors gives the same two-fraction
argument in the unit cube. Every atom lies between the original floors and ceilings. -/
theorem exists_exact_occupation_table {ι : Type} [Fintype ι]
    (X : ι → ℝ) (q : ℤ) (hsum : (∑ i, X i) = (q : ℝ)) :
    Nonempty (OccupationMixture X q) := by
  classical
  suffices h : ∀ n : ℕ, ∀ (X : ι → ℝ) (q : ℤ),
      (fractionalSites X).card = n → (∑ i, X i) = (q : ℝ) →
        Nonempty (OccupationMixture X q) from h _ X q rfl hsum
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X q hcard hsum
    by_cases hint : ∀ i, (⌊X i⌋ : ℝ) = X i
    · exact pure_mixture X q hsum hint
    push Not at hint
    obtain ⟨i, hi⟩ := hint
    obtain ⟨j, hji, hj⟩ := second_fractional_site hsum hi
    have hij : i ≠ j := hji.symm
    let p := min ((⌈X i⌉ : ℝ) - X i) (X j - (⌊X j⌋ : ℝ))
    let s := min ((⌈X j⌉ : ℝ) - X j) (X i - (⌊X i⌋ : ℝ))
    let Y := pairShift X i j p
    let Z := pairShift X j i s
    have hy := first_boundary_move hij hi hj
    have hz := first_boundary_move hji hj hi
    have hp : 0 < p := hy.1
    have hs : 0 < s := hz.1
    have hycard : (fractionalSites Y).card < n := by rw [← hcard]; exact hy.2.2
    have hzcard : (fractionalSites Z).card < n := by rw [← hcard]; exact hz.2.2
    have hysum : (∑ k, Y k) = (q : ℝ) := (pairShift_sum X i j p).trans hsum
    have hzsum : (∑ k, Z k) = (q : ℝ) := (pairShift_sum X j i s).trans hsum
    obtain ⟨μ⟩ := ih _ hycard Y q rfl hysum
    obtain ⟨ν⟩ := ih _ hzcard Z q rfl hzsum
    have hden : 0 < p + s := add_pos hp hs
    apply interpolate_mixtures μ ν (t := s / (p + s))
    · exact div_nonneg hs.le hden.le
    · apply (div_le_one hden).2
      linarith
    · exact fun k => nested_integer_bounds (hy.2.1 k)
    · exact fun k => nested_integer_bounds (hz.2.1 k)
    · intro k
      dsimp only [Y, Z, pairShift]
      by_cases hki : k = i
      · subst k
        simp only [ite_true, ite_eq_right hij, sub_zero, add_zero]
        field_simp [hden.ne']
        ring
      · by_cases hkj : k = j
        · subst k
          simp only [ite_true, ite_eq_right hji, sub_zero, add_zero]
          field_simp [hden.ne']
          ring
        · simp only [ite_eq_right hki, ite_eq_right hkj, add_zero, sub_zero]
          ring

/-- Aggregate repeated atoms into a finite probability on the integer vectors themselves. -/
def OccupationMixture.distribution {ι : Type} [Fintype ι] {X : ι → ℝ} {q : ℤ}
    (μ : OccupationMixture X q) : (ι → ℤ) →₀ ℝ :=
  ∑ a, Finsupp.single (μ.occupation a) (μ.weight a)

theorem OccupationMixture.distribution_nonneg {ι : Type} [Fintype ι]
    {X : ι → ℝ} {q : ℤ} (μ : OccupationMixture X q) (n : ι → ℤ) :
    0 ≤ μ.distribution n := by
  classical
  simp only [OccupationMixture.distribution, Finset.sum_apply']
  apply sum_nonneg
  intro a _
  by_cases h : μ.occupation a = n
  · simp [h, μ.nonneg a]
  · simp [h]

/-- Every finite expectation agrees before and after aggregation of repeated atoms. -/
theorem OccupationMixture.distribution_expectation {ι : Type} [Fintype ι]
    {X : ι → ℝ} {q : ℤ} (μ : OccupationMixture X q) (f : (ι → ℤ) → ℝ) :
    (∑ n ∈ μ.distribution.support, μ.distribution n * f n) =
      ∑ a, μ.weight a * f (μ.occupation a) := by
  have h : Finsupp.linearCombination ℝ f μ.distribution =
      ∑ a, μ.weight a * f (μ.occupation a) := by
    simp [OccupationMixture.distribution, map_sum, smul_eq_mul]
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using h

theorem OccupationMixture.distribution_mass {ι : Type} [Fintype ι]
    {X : ι → ℝ} {q : ℤ} (μ : OccupationMixture X q) :
    (∑ n ∈ μ.distribution.support, μ.distribution n) = 1 := by
  simpa only [mul_one, μ.mass] using μ.distribution_expectation (fun _ => 1)

theorem OccupationMixture.distribution_mean {ι : Type} [Fintype ι]
    {X : ι → ℝ} {q : ℤ} (μ : OccupationMixture X q) (i : ι) :
    (∑ n ∈ μ.distribution.support, μ.distribution n * (n i : ℝ)) = X i := by
  rw [μ.distribution_expectation (fun n => (n i : ℝ)), μ.mean]

theorem OccupationMixture.distribution_support {ι : Type} [Fintype ι]
    {X : ι → ℝ} {q : ℤ} (μ : OccupationMixture X q) {n : ι → ℤ}
    (hn : n ∈ μ.distribution.support) :
    (∑ i, n i) = q ∧ ∀ i, ⌊X i⌋ ≤ n i ∧ n i ≤ ⌈X i⌉ := by
  classical
  have hex : ∃ a, μ.occupation a = n := by
    by_contra h
    push Not at h
    have hz : μ.distribution n = 0 := by
      simp [OccupationMixture.distribution, h]
    exact Finsupp.mem_support_iff.mp hn hz
  obtain ⟨a, rfl⟩ := hex
  exact ⟨μ.canonical a, μ.bounds a⟩

/-- The requested finitely supported probability, with all support-point constraints and
all expectations stated directly on integer vectors. -/
theorem exists_exact_occupation_mixture {ι : Type} [Fintype ι]
    (X : ι → ℝ) (q : ℤ) (hsum : (∑ i, X i) = (q : ℝ)) :
    ∃ p : (ι → ℤ) →₀ ℝ,
      (∀ n, 0 ≤ p n) ∧ (∑ n ∈ p.support, p n) = 1 ∧
      (∀ n ∈ p.support, (∑ i, n i) = q ∧ ∀ i, ⌊X i⌋ ≤ n i ∧ n i ≤ ⌈X i⌉) ∧
      (∀ i, (∑ n ∈ p.support, p n * (n i : ℝ)) = X i) := by
  obtain ⟨μ⟩ := exists_exact_occupation_table X q hsum
  exact ⟨μ.distribution, μ.distribution_nonneg, μ.distribution_mass,
    fun _ hn => μ.distribution_support hn, μ.distribution_mean⟩

end ThermalCrystals.CanonicalOccupations
