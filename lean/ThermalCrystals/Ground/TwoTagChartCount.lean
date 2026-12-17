import ThermalCrystals.Ground.TwoTagCount

/-! # Ground two-tag count moments on fixed physical charts

A finite cover by moment balls controls the two tagged counts and the spectator
count together. The resulting constant is uniform over the supercell size,
the ground ensemble, and the three chart centres.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground
open PhysicalBoundary

/-- One nonempty collection of physical offsets covers the projected ball on every
lattice and at every centre. This includes charts crossing a periodic seam. -/
theorem exists_radialCoreBall_chart_cover (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ D : Finset Phys, D.Nonempty ∧ ∀ (S : Lattice) (z : Phys),
      radialCoreBall S z R ⊆ ⋃ d ∈ D, radialCoreBall S (z + d) r := by
  classical
  obtain ⟨V, _, cover⟩ := (isCompact_closedBall (0 : Phys) R).elim_nhds_subcover
    (fun d => closedBall d r) (fun d _ => closedBall_mem_nhds d hr)
  refine ⟨insert 0 V, Finset.insert_nonempty _ _, ?_⟩
  rintro S z _ ⟨p, hp, rfl⟩
  have shift : p - z ∈ closedBall (0 : Phys) R := by
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact mem_closedBall.mp hp
  obtain ⟨d, hd, near⟩ := mem_iUnion₂.mp (cover shift)
  refine mem_iUnion₂.mpr ⟨d, Finset.mem_insert_of_mem hd, p, ?_, rfl⟩
  rw [mem_closedBall, dist_eq_norm] at near ⊢
  rwa [show p - (z + d) = p - z - d by abel]

/-- Counting with multiplicity on a finite cover dominates counting each electron once. -/
theorem taggedCount_le_sum_cover {ι : Type*} {s : Finset ι} {V : Set Cell}
    {W : ι → Set Cell} (cover : V ⊆ ⋃ j ∈ s, W j) {N : ℕ} (x : Fin N → Cell × Fin 2) :
    taggedCount V x ≤ ∑ j ∈ s, taggedCount (W j) x := by
  classical
  simp only [taggedCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  by_cases hv : (x i).1 ∈ V
  · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (cover hv)
    refine (show V.indicator (fun _ => (1 : ℝ)) (x i).1 =
      (W j).indicator (fun _ => (1 : ℝ)) (x i).1 by simp [hv, hx]).le.trans ?_
    exact Finset.single_le_sum (fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hj
  · rw [Set.indicator_of_notMem hv]
    exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

/-- A uniform pure moment on a finite, possibly overlapping cover controls the shifted
count on the whole window. The loss only depends on the degree and covering cardinality. -/
theorem count_pow_lintegral_le_cover {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {V : Set Cell} {W : ι → Set Cell} (cover : V ⊆ ⋃ j ∈ s, W j)
    (hW : ∀ j ∈ s, MeasurableSet (W j)) (m : ℕ) {C : ℝ≥0∞}
    (bound : ∀ j ∈ s, ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (W j) x) ^ m)
      ∂E.configurationLaw ≤ C) :
    ∫⁻ x, ENNReal.ofReal ((1 + taggedCount V x) ^ m) ∂E.configurationLaw ≤
      (s.card : ℝ≥0∞) ^ (m + 1) * C := by
  classical
  let F (j : ι) (x : Fin (M.q * l ^ 3) → Cell × Fin 2) :=
    ENNReal.ofReal ((1 + taggedCount (W j) x) ^ m)
  have fm (j) (hj : j ∈ s) : Measurable (F j) :=
    ENNReal.measurable_ofReal.comp (((measurable_taggedCount (hW j hj)).const_add 1).pow_const m)
  have point (x : Fin (M.q * l ^ 3) → Cell × Fin 2) : ENNReal.ofReal ((1 + taggedCount V x) ^ m) ≤
      (s.card : ℝ≥0∞) ^ m * ∑ j ∈ s, F j x := by
    obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => taggedCount (W j) x) hs
    have count := (taggedCount_le_sum_cover cover x).trans (Finset.sum_le_sum hmax)
    have card : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have shift : 1 + taggedCount V x ≤ (s.card : ℝ) * (1 + taggedCount (W k) x) := by
      simp only [Finset.sum_const, nsmul_eq_mul] at count
      linarith
    have p := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (show 0 ≤ 1 + taggedCount V x by linarith [taggedCount_nonneg' V x]) shift m)
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg s.card),
      ENNReal.ofReal_natCast] at p
    refine p.trans ?_
    exact mul_le_mul_right (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ F j x)) hk) _
  calc
    _ ≤ ∫⁻ x, (s.card : ℝ≥0∞) ^ m * ∑ j ∈ s, F j x ∂E.configurationLaw := lintegral_mono point
    _ = (s.card : ℝ≥0∞) ^ m * ∑ j ∈ s, ∫⁻ x, F j x ∂E.configurationLaw := by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum s fm), lintegral_finsetSum s fm]
    _ ≤ (s.card : ℝ≥0∞) ^ m * ∑ _j ∈ s, C := mul_le_mul_right (Finset.sum_le_sum bound) _
    _ = _ := by simp [pow_succ, mul_assoc, nsmul_eq_mul]

/-- Both tagged factors and the spectator factor are controlled by one shifted count. -/
theorem twoTagCountLaw_le_count_pow {A B U V : Set Cell} (hA : A ⊆ V) (hB : B ⊆ V)
    (hU : U ⊆ V) (b : ℕ) :
    E.twoTagCountLaw A B U b ≤
      ∫⁻ x, ENNReal.ofReal ((1 + taggedCount V x) ^ (2 * b + 2)) ∂E.configurationLaw := by
  apply lintegral_mono
  intro x
  dsimp only
  rw [configCountE_eq_ofReal, configCountE_eq_ofReal, ← ENNReal.ofReal_mul (taggedCount_nonneg' A x),
    ← ENNReal.ofReal_mul (mul_nonneg (taggedCount_nonneg' A x) (taggedCount_nonneg' B x))]
  apply ENNReal.ofReal_le_ofReal
  have v0 : 0 ≤ 1 + taggedCount V x := by linarith [taggedCount_nonneg' V x]
  have tags : taggedCount A x * taggedCount B x ≤ (1 + taggedCount V x) ^ 2 := by
    rw [sq]
    exact mul_le_mul (by linarith [taggedCount_mono' hA x]) (by linarith [taggedCount_mono' hB x])
      (taggedCount_nonneg' _ _) v0
  rw [pow_add, mul_comm ((1 + taggedCount V x) ^ (2 * b))]
  exact mul_le_mul tags (pow_le_pow_left₀ (by linarith [taggedCount_nonneg' U x])
    (by linarith [taggedCount_mono' hU x]) _)
    (pow_nonneg (by linarith [taggedCount_nonneg' U x]) _) (sq_nonneg _)

/-- Uniform two-tag chart moment under any cover of bounded cardinality by moment balls. -/
theorem twoTag_count_moment_cover (moment : GroundCountExpMoment M) :
    ∃ r > (0 : ℝ), ∀ b K : ℕ, ∃ C : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
      (hN : 2 ≤ M.q * l ^ 3) {ι : Type*} (s : Finset ι) (z : ι → Phys), s.Nonempty → s.card ≤ K →
      ∀ {A B U : Set Cell}, MeasurableSet A → MeasurableSet B → MeasurableSet U →
      A ∪ B ∪ U ⊆ ⋃ j ∈ s, radialCoreBall (Λ.supercell l hl) (z j) r →
      ∫⁻ xy in A ×ˢ B, ‖twoCountMul (Λ.supercell l hl) (M.q * l ^ 3 - 2) U b (Γ.twoColumn hN xy)‖ₑ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) ≤
        ENNReal.ofReal C := by
  obtain ⟨r, hr, c, hc, D, _, hm⟩ := moment
  refine ⟨r, hr, fun b K => ?_⟩
  let m := 2 * b + 2
  refine ⟨(K : ℝ) ^ (m + 1) * twoTagMomentConst c D m, ?_⟩
  intro l hl Γ hN ι s z hs hK A B U hA hB hU cover
  let W := fun j => radialCoreBall (Λ.supercell l hl) (z j) r
  have single (j : ι) (_ : j ∈ s) : ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (W j) x) ^ m)
      ∂Γ.configurationLaw ≤ ENNReal.ofReal (twoTagMomentConst c D m) :=
    Γ.count_pow_lintegral_le m (by linarith : 0 < c / 2) Subset.rfl (hm Γ (z j)).2
  refine (Γ.twoTag_count_le_law hN hA hB hU b).trans <|
    (Γ.twoTagCountLaw_le_count_pow (V := A ∪ B ∪ U) (fun _ h => Or.inl (Or.inl h))
      (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inr h) b).trans <|
    (Γ.count_pow_lintegral_le_cover hs cover
      (fun j _ => measurableSet_radialCoreBall _ _ _) m single).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg K), ENNReal.ofReal_natCast]
  exact mul_le_mul_left (pow_le_pow_left' (by exact_mod_cast hK) _) _

/-- The squared norm of the spectator-weighted two-tag column, integrated on the
tag charts, is uniformly bounded for three independently prescribed physical
radii. The charts may have different centres and may overlap. -/
theorem twoTag_count_moment_fixed_charts (moment : GroundCountExpMoment M)
    (R₁ R₂ R₃ : ℝ) (b : ℕ) :
    ∃ C : ℝ, ∀ {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
      (z₁ z₂ z₃ : Phys) {A B U : Set Cell}, MeasurableSet A → MeasurableSet B → MeasurableSet U →
      A ⊆ radialCoreBall (Λ.supercell l hl) z₁ R₁ →
      B ⊆ radialCoreBall (Λ.supercell l hl) z₂ R₂ →
      U ⊆ radialCoreBall (Λ.supercell l hl) z₃ R₃ →
      ∫⁻ xy in A ×ˢ B, ‖twoCountMul (Λ.supercell l hl) (M.q * l ^ 3 - 2) U b (Γ.twoColumn hN xy)‖ₑ ^ 2
        ∂((cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))) ≤
        ENNReal.ofReal C := by
  classical
  obtain ⟨r, hr, momentCover⟩ := twoTag_count_moment_cover moment
  let R := max R₁ (max R₂ R₃)
  obtain ⟨D, ⟨d₀, hd₀⟩, cover⟩ := exists_radialCoreBall_chart_cover R hr
  obtain ⟨C, bound⟩ := momentCover b (3 * D.card)
  refine ⟨C, ?_⟩
  intro l hl Γ hN z₁ z₂ z₃ A B U hA hB hU subA subB subU
  let S := Λ.supercell l hl
  let z : Fin 3 → Phys := ![z₁, z₂, z₃]
  let s := (Finset.univ : Finset (Fin 3 × ↥D))
  let center (j : Fin 3 × ↥D) := z j.1 + j.2.val
  have covered (i : Fin 3) {R' : ℝ} (leR : R' ≤ R) :
      radialCoreBall S (z i) R' ⊆ ⋃ j ∈ s, radialCoreBall S (center j) r := by
    intro x hx
    have large : x ∈ radialCoreBall S (z i) R :=
      Set.image_mono (closedBall_subset_closedBall leR) hx
    obtain ⟨d, hd, near⟩ := mem_iUnion₂.mp (cover S (z i) large)
    exact mem_iUnion₂.mpr ⟨(i, ⟨d, hd⟩), Finset.mem_univ _, near⟩
  apply bound Γ hN s center ⟨(0, ⟨d₀, hd₀⟩), Finset.mem_univ _⟩ (by simp [s]) hA hB hU
  intro x hx
  rcases hx with (ha | hb) | hu
  · exact covered 0 (le_max_left _ _) (subA ha)
  · exact covered 1 ((le_max_left _ _).trans (le_max_right _ _)) (subB hb)
  · exact covered 2 ((le_max_right _ _).trans (le_max_right _ _)) (subU hu)

end GroundCell
end ThermalCrystals.Ground
