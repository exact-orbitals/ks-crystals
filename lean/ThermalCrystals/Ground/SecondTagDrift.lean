module

public import ThermalCrystals.Ground.LocalHardy

/-! # The drift from the cusp factor in the second tag

The factor `exp (ζ |y|)` leaves the drift `ζ e · ∇_y`, with `e = y / |y|`. A derivative of `e` costs
`|y|⁻¹`, which Hardy's inequality controls by one derivative in `y`. Thus the drift of a column with
`t + 1 ≤ 2` derivatives in `y` has `t` derivatives in `y`, and the first tag is not affected.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The derivatives of the components of `y / |y|`, off the axis `y = 0`. -/
structure IsUnitField (C : ℝ) (e : Fin 3 → Multiset (Fin 6) → Euclid 6 → ℝ) : Prop where
  nonneg : 0 ≤ C
  value : ∀ k z, tagY z ≠ 0 → e k 0 z = tagY z k / ‖tagY z‖
  cont : ∀ k c, ContinuousOn (e k c) {z | tagY z ≠ 0}
  deriv : ∀ k i c z, tagY z ≠ 0 →
    HasDerivAt (fun t : ℝ => e k c (z + t • EuclideanSpace.single i (1:ℝ))) (e k (i ::ₘ c) z) 0
  zero : ∀ k c, orderX c ≠ 0 → ∀ z, tagY z ≠ 0 → e k c z = 0
  bound : ∀ k c, orderY c ≤ 1 → ∀ z, tagY z ≠ 0 → |e k c z| ≤ C * ‖tagY z‖⁻¹ ^ orderY c

private theorem single_ne_zero (i : Fin 3) : EuclideanSpace.single i (1:ℝ) ≠ 0 := fun h => by
  have := congrArg (fun v : Phys => v i) h
  simp at this

theorem tagY_letterY_ne_zero (i : Fin 3) : tagY (EuclideanSpace.single (letterY i) (1:ℝ)) ≠ 0 :=
  tagY_single_letterY i ▸ single_ne_zero i

theorem tagX_letterX_ne_zero (i : Fin 3) : tagX (EuclideanSpace.single (letterX i) (1:ℝ)) ≠ 0 :=
  tagX_single_letterX i ▸ single_ne_zero i

theorem tagY_ne_zero : tagY ≠ 0 := fun h => tagY_letterY_ne_zero 0 (by rw [h]; rfl)

theorem tagX_ne_zero : tagX ≠ 0 := fun h => tagX_letterX_ne_zero 0 (by rw [h]; rfl)

theorem ae_ne_zero {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Euclid n →L[ℝ] V} (hL : L ≠ 0) : ∀ᵐ z ∂(volume : Measure (Euclid n)), L z ≠ 0 := by
  have proper : LinearMap.ker L.toLinearMap ≠ ⊤ := fun h =>
    hL (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp h))
  have := Measure.addHaar_submodule (volume : Measure (Euclid n)) _ proper
  exact measure_mono_null (fun z hz => by simpa using hz) this

/-- The Leibniz family of `∑ₖ eₖ ∂_{yₖ} f`. -/
def driftJet (e : Fin 3 → Multiset (Fin 6) → Euclid 6 → ℝ) (J : Multiset (Fin 6) → Euclid 6 → H)
    (c : Multiset (Fin 6)) (z : Euclid 6) : H :=
  ∑ k, (c.antidiagonal.map fun p => e k p.1 z • J (letterY k ::ₘ p.2) z).sum

variable {C : ℝ} {e : Fin 3 → Multiset (Fin 6) → Euclid 6 → ℝ} {U : Set (Euclid 6)} {p t : ℕ}
  {J : Multiset (Fin 6) → Euclid 6 → H}

section Terms

/-- Two derivatives in `y` control the pole of a first derivative in `y`. -/
private theorem pole_drift (jet : LocalJet U (tagOrder p 2) J) (k : Fin 3)
    {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p 0) :
    LocallyL2 U (fun z => ‖tagY z‖⁻¹ • J (letterY k ::ₘ c) z) ∧
      ∀ ψ : Cutoff 6, tsupport (⇑ψ) ⊆ U →
        ‖cutFunction ψ fun z => ‖tagY z‖⁻¹ • J (letterY k ::ₘ c) z‖ ≤
          2 * ∑ m, (‖cutFunction (cutDeriv (letterY m) ψ) (J (letterY k ::ₘ c))‖ +
            ‖cutFunction ψ (J (letterY m ::ₘ letterY k ::ₘ c))‖) := by
  have two (m : Fin 3) : letterY m ::ₘ letterY k ::ₘ c ∈ tagOrder p 2 := by
    refine ⟨?_, ?_⟩ <;> simp only [orderX_cons_letterY, orderY_cons_letterY]
    · exact hc.1
    · have := hc.2
      omega
  have one : letterY k ::ₘ c ∈ tagOrder p 2 :=
    isLowerSet_tagOrder p 2 (Multiset.le_cons_self _ (letterY 0)) (two 0)
  exact hardy_tagY (jet.mem _ one) (fun m => jet.mem _ (two m)) fun m => jet.step (two m)

private theorem split_cases {b : Multiset (Fin 6)} (hb : b ∈ tagOrder p t) (ht : t ≤ 1)
    {q : Multiset (Fin 6) × Multiset (Fin 6)} (hq : q ∈ b.antidiagonal) :
    q.2 ∈ tagOrder p t ∧ (orderX q.1 ≠ 0 ∨ (orderX q.2 = orderX b ∧ (q.1 = 0 ∨
      (orderY q.1 = 1 ∧ t = 1 ∧ q.2 ∈ tagOrder p 0)))) := by
  have eq := Multiset.mem_antidiagonal.mp hq
  have hx := orderX_add q.1 q.2
  have hy := orderY_add q.1 q.2
  have card := orderX_add_orderY q.1
  rw [eq] at hx hy
  have h₁ := hb.1
  have h₂ := hb.2
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  by_cases h : orderX q.1 = 0
  · refine .inr ⟨by omega, ?_⟩
    by_cases h' : orderY q.1 = 0
    · exact .inl (Multiset.card_eq_zero.mp (by omega))
    · exact .inr ⟨by omega, by omega, by omega, by omega⟩
  · exact .inl h

private theorem term_measurable (he : IsUnitField C e) (openU : IsOpen U) (k : Fin 3)
    (c : Multiset (Fin 6)) {f : Euclid 6 → H} (hf : LocallyL2 U f) :
    AEStronglyMeasurable (fun z => e k c z • f z) (volume.restrict U) := by
  have off : MeasurableSet {z : Euclid 6 | tagY z ≠ 0} :=
    (isOpen_ne_fun tagY.continuous continuous_const).measurableSet
  have m : AEStronglyMeasurable (e k c) (volume : Measure (Euclid 6)) := by
    have := (he.cont k c).aestronglyMeasurable (μ := volume) off
    rwa [Measure.restrict_eq_self_of_ae_mem (ae_ne_zero tagY_ne_zero)] at this
  exact m.restrict.smul (hf.aestronglyMeasurable openU)

/-- The size of one term of the drift. -/
private theorem term_bound (he : IsUnitField C e) (openU : IsOpen U)
    (jet : LocalJet U (tagOrder p (t + 1)) J) (ht : t ≤ 1) {b : Multiset (Fin 6)}
    (hb : b ∈ tagOrder p t) (k : Fin 3) {q : Multiset (Fin 6) × Multiset (Fin 6)}
    (hq : q ∈ b.antidiagonal) :
    LocallyL2 U (fun z => e k q.1 z • J (letterY k ::ₘ q.2) z) ∧
      ∀ (ψ : Cutoff 6) (Q : Set (Euclid 6)) (B Λ : ℝ), tsupport (⇑ψ) ⊆ U → tsupport (⇑ψ) ⊆ Q →
        1 ≤ Λ → (∀ z, |ψ z| ≤ 1) → (∀ i z, |cutDeriv i ψ z| ≤ Λ) →
        (∀ c, orderX c = orderX b → orderY c ≤ t + 1 → SquareBound Q B (J c)) →
        ‖cutFunction ψ fun z => e k q.1 z • J (letterY k ::ₘ q.2) z‖ ≤ C * (12 * Λ * B) := by
  obtain ⟨mem, cases⟩ := split_cases hb ht hq
  have low : letterY k ::ₘ q.2 ∈ tagOrder p (t + 1) := by
    refine ⟨?_, ?_⟩ <;> simp only [orderX_cons_letterY, orderY_cons_letterY]
    · exact mem.1
    · have := mem.2
      omega
  have hJ := jet.mem _ low
  have meas := term_measurable he openU k q.1 hJ
  rcases cases with h | ⟨hx, h | ⟨h, rfl, h₀⟩⟩
  · have le : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
        ‖e k q.1 z • J (letterY k ::ₘ q.2) z‖ ≤ 0 * ‖J (letterY k ::ₘ q.2) z‖ := by
      filter_upwards [ae_ne_zero tagY_ne_zero] with z hz _
      rw [he.zero k _ h z hz, zero_smul, norm_zero, zero_mul]
    have loc := LocallyL2.of_norm_le openU hJ meas le
    refine ⟨loc, fun ψ Q B Λ hψ _ hΛ _ _ hB => ?_⟩
    refine (norm_cutFunction_le_mul loc hJ hψ le).trans ?_
    have := (hB b rfl (hb.2.trans t.le_succ)).1
    have := he.nonneg
    rw [zero_mul]
    positivity
  · have le : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
        ‖e k q.1 z • J (letterY k ::ₘ q.2) z‖ ≤ C * ‖J (letterY k ::ₘ q.2) z‖ := by
      filter_upwards [ae_ne_zero tagY_ne_zero] with z hz _
      rw [norm_smul, h, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using he.bound k 0 (by simp) z hz
    have loc := LocallyL2.of_norm_le openU hJ meas le
    refine ⟨loc, fun ψ Q B Λ hψ hQ hΛ small _ hB => ?_⟩
    refine (norm_cutFunction_le_mul loc hJ hψ le).trans (mul_le_mul_of_nonneg_left ?_ he.nonneg)
    have bd := hB (letterY k ::ₘ q.2) (by rwa [orderX_cons_letterY]) low.2
    refine (bd.norm_cutFunction_le hQ zero_le_one small).trans ?_
    nlinarith [bd.1]
  · obtain ⟨hP, pay⟩ := pole_drift jet k h₀
    have le : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U →
        ‖e k q.1 z • J (letterY k ::ₘ q.2) z‖ ≤ C * ‖‖tagY z‖⁻¹ • J (letterY k ::ₘ q.2) z‖ := by
      filter_upwards [ae_ne_zero tagY_ne_zero] with z hz _
      have := he.bound k q.1 h.le z hz
      rw [h, pow_one] at this
      rw [norm_smul, norm_smul, Real.norm_eq_abs, norm_inv, norm_norm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    have loc := LocallyL2.of_norm_le openU hP meas le
    refine ⟨loc, fun ψ Q B Λ hψ hQ hΛ small slope hB => ?_⟩
    refine (norm_cutFunction_le_mul loc hP hψ le).trans (mul_le_mul_of_nonneg_left ?_ he.nonneg)
    have one := hB (letterY k ::ₘ q.2) (by rwa [orderX_cons_letterY]) low.2
    have two (m : Fin 3) := hB (letterY m ::ₘ letterY k ::ₘ q.2)
      (by rwa [orderX_cons_letterY, orderX_cons_letterY]) (by
      simp only [orderY_cons_letterY]
      have := h₀.2
      omega)
    have each (m : Fin 3) : ‖cutFunction (cutDeriv (letterY m) ψ) (J (letterY k ::ₘ q.2))‖ +
        ‖cutFunction ψ (J (letterY m ::ₘ letterY k ::ₘ q.2))‖ ≤ 2 * Λ * B := by
      have a₁ := one.norm_cutFunction_le ((tsupport_cutDeriv (letterY m) ψ).trans hQ)
        (zero_le_one.trans hΛ) (slope _)
      have a₂ := (two m).norm_cutFunction_le hQ zero_le_one small
      nlinarith [one.1]
    refine (pay ψ hψ).trans ?_
    have := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => each m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith

private theorem component_jet (he : IsUnitField C e) (openU : IsOpen U)
    (jet : LocalJet U (tagOrder p (t + 1)) J) (ht : t ≤ 1) (k : Fin 3) :
    LocalJet U (tagOrder p t) fun c z =>
      (c.antidiagonal.map fun q => e k q.1 z • J (letterY k ::ₘ q.2) z).sum := by
  have up {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p t) : letterY k ::ₘ c ∈ tagOrder p (t +
      1) := by
    refine ⟨?_, ?_⟩ <;> simp only [orderX_cons_letterY, orderY_cons_letterY]
    · exact hc.1
    · exact Nat.add_le_add_right hc.2 1
  have openO : IsOpen {z : Euclid 6 | tagY z ≠ 0} := isOpen_ne_fun tagY.continuous continuous_const
  have mem (c : Multiset (Fin 6)) (hc : c ∈ tagOrder p t) : LocallyL2 U fun z =>
      (c.antidiagonal.map fun q => e k q.1 z • J (letterY k ::ₘ q.2) z).sum :=
    .multisetSum _ fun q hq => (term_bound he openU jet ht hc k hq).1
  refine .of_punctured openU tagY tagY_ne_zero ?_ mem inv_tagY_memLp
  have base : LocalJet (U ∩ {z | tagY z ≠ 0}) (tagOrder p t) fun c => J (letterY k ::ₘ c) :=
    (jet.shift (letterY k)).mono inter_subset_left (isLowerSet_tagOrder p t) fun c hc => up hc
  exact base.field (openU.inter openO)
    (m := fun c z => e k c z • ContinuousLinearMap.id ℝ H)
    (fun c _ => ((he.cont k c).mono inter_subset_right).smul continuousOn_const)
    fun i c _ z hz => (he.deriv k i c z hz.2).smul_const (ContinuousLinearMap.id ℝ H)

/-- The drift has one derivative in `y` fewer than the column, and none of its derivatives in `x`
are lost. -/
theorem drift_jet (he : IsUnitField C e) (openU : IsOpen U)
    (jet : LocalJet U (tagOrder p (t + 1)) J) (ht : t ≤ 1) :
    LocalJet U (tagOrder p t) (driftJet e J) := by
  have := ((component_jet he openU jet ht 0).add (component_jet he openU jet ht 1)).add
    (component_jet he openU jet ht 2)
  have eq : driftJet e J = fun b z =>
      (b.antidiagonal.map fun q => e 0 q.1 z • J (letterY 0 ::ₘ q.2) z).sum +
        (b.antidiagonal.map fun q => e 1 q.1 z • J (letterY 1 ::ₘ q.2) z).sum +
        (b.antidiagonal.map fun q => e 2 q.1 z • J (letterY 2 ::ₘ q.2) z).sum := by
    funext b z
    exact Fin.sum_univ_three _
  rwa [eq]

/-- The size of a derivative of the drift. -/
theorem norm_drift_le (he : IsUnitField C e) (openU : IsOpen U)
    (jet : LocalJet U (tagOrder p (t + 1)) J) (ht : t ≤ 1) {b : Multiset (Fin 6)}
    (hb : b ∈ tagOrder p t) {ψ : Cutoff 6} {Q : Set (Euclid 6)} {B Λ : ℝ}
    (hψ : tsupport (⇑ψ) ⊆ U) (hQ : tsupport (⇑ψ) ⊆ Q) (hΛ : 1 ≤ Λ) (small : ∀ z, |ψ z| ≤ 1)
    (slope : ∀ i z, |cutDeriv i ψ z| ≤ Λ)
    (hB : ∀ c, orderX c = orderX b → orderY c ≤ t + 1 → SquareBound Q B (J c)) :
    ‖cutFunction ψ (driftJet e J b)‖ ≤ 36 * 2 ^ b.card * C * Λ * B := by
  have term (k : Fin 3) := norm_cutFunction_multisetSum_le b.antidiagonal
    (fun q hq => (term_bound he openU jet ht hb k hq).1) hψ
    fun q hq => (term_bound he openU jet ht hb k hq).2 ψ Q B Λ hψ hQ hΛ small slope hB
  have loc (k : Fin 3) := LocallyL2.multisetSum b.antidiagonal
    fun q hq => (term_bound he openU jet ht hb k hq).1
  rw [Multiset.card_antidiagonal] at term
  have eq : driftJet e J b = fun z =>
      (b.antidiagonal.map fun q => e 0 q.1 z • J (letterY 0 ::ₘ q.2) z).sum +
        (b.antidiagonal.map fun q => e 1 q.1 z • J (letterY 1 ::ₘ q.2) z).sum +
        (b.antidiagonal.map fun q => e 2 q.1 z • J (letterY 2 ::ₘ q.2) z).sum := by
    funext z
    exact Fin.sum_univ_three _
  rw [eq]
  have h₁ := norm_cutFunction_add_le ((loc 0).add (loc 1)) (loc 2) hψ
  have h₂ := norm_cutFunction_add_le (loc 0) (loc 1) hψ
  have h₃ := term 0
  have h₄ := term 1
  have h₅ := term 2
  push_cast at h₃ h₄ h₅
  linarith

end Terms

end ThermalCrystals.Ground.LiftRegularity
