module

public import ThermalCrystals.Ground.BasicEnergy
public import ThermalCrystals.Ground.TailInduction

/-! # All derivatives of the angular tails in the first tag

The start of the induction and its result. A square integral of the column with the first mask
bounds its energy with the second mask, which gives one derivative in either tag
(`exists_basic_order`). Two applications of the energy step with derivatives in the second tag only
give the state of order one, and the induction gives every order (`exists_tail_state`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

/-- One derivative in the first tag and `s` in the second, or `s + 1` in the second. -/
def firstOrder (s : ℕ) : Set (Multiset (Fin 6)) := tagOrder 1 s ∪ tagOrder 0 (s + 1)

theorem isLowerSet_firstOrder (s : ℕ) : IsLowerSet (firstOrder s) :=
  (isLowerSet_tagOrder 1 s).union (isLowerSet_tagOrder 0 (s + 1))

theorem zero_mem_firstOrder (s : ℕ) : (0 : Multiset (Fin 6)) ∈ firstOrder s :=
  .inl (zero_mem_tagOrder 1 s)

section Energy

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H}

attribute [local instance] GraphTransport.graphInner in
/-- The tail does not increase the energy. -/
theorem norm_tailEnergy_le (inj : Function.Injective I) (d : ℕ) (w : energyGraph 6 I) :
    ‖tailEnergy I d w‖ ≤ ‖w‖ := by
  have idem : tailEnergy I d (tailEnergy I d w) = tailEnergy I d w :=
    energyValue_injective I inj (by rw [tailEnergy_value, tailEnergy_value, twoTagTail_idem])
  have eq : inner ℝ (tailEnergy I d w) (tailEnergy I d w) = inner ℝ w (tailEnergy I d w) := by
    rw [inner_tailEnergy, idem]
  have le := real_inner_le_norm w (tailEnergy I d w)
  rw [← eq, real_inner_self_eq_norm_sq] at le
  by_contra h
  have := (norm_nonneg w).trans_lt (not_le.mp h)
  nlinarith

/-- The first derivatives of a tail. -/
theorem energy_firstOrder (inj : Function.Injective I) (contractive : ∀ f, ‖I f‖ ≤ ‖f‖)
    (w : energyGraph 6 I) (d : ℕ) (U : Set (Euclid 6)) (openU : IsOpen U) :
    JetBound U (firstOrder 0) (2 * ‖w‖) (twoTagTail d (energyValue I w)) := by
  have hw := norm_tailEnergy_le inj d w
  have pos := norm_nonneg w
  rw [← tailEnergy_value]
  refine .of_each openU (isLowerSet_firstOrder 0) (Lp.locallyL2 _) fun a ha => ?_
  have card : a.card ≤ 1 := by
    rw [← orderX_add_orderY]
    rcases ha with ha | ha
    · exact add_le_add ha.1 ha.2
    · exact add_le_add ha.1 ha.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp card with h | h
  · rw [Multiset.card_eq_zero.mp h]
    exact ⟨_, .refl _, (Lp.squareBound _).mono subset_rfl
      (((energyValue_norm_le I contractive _).trans hw).trans (by linarith))⟩
  · obtain ⟨i, rfl⟩ := Multiset.card_eq_one.mp h
    refine ⟨energyGradient I i (tailEnergy I d w), ?_, (Lp.squareBound _).mono subset_rfl ?_⟩
    · exact hasWeakDerivative_single.mpr fun φ _ => (HasCoordinateDerivative.of_weakGradient
        (energyValue_gradient I (tailEnergy I d w)) i).weak φ
    · refine ((energyGradient I i).le_of_opNorm_le (energyGradient_norm_le I i) _).trans ?_
      refine mul_le_mul ?_ hw (norm_nonneg _) zero_le_two
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num

end Energy

/-- **The basic energy bound.** The square integral with the first mask gives one derivative of
every tail with the second mask. -/
theorem exists_basic_order.{u, v} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (c M κ ζ Z : ℝ)
    (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
      (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w), 1 ≤ L →
      SquareBound (tagBall ρ σ) B (fun z => K 0 (energyValue I w z)) → ∀ d,
        JetBound (tagBall (ρ / 2) (σ / 2)) (firstOrder 0) (C * B)
          (maskedTail (K 1) d (energyValue I w)) := by
  obtain ⟨Λ, χ, ψ, cut, one⟩ := exists_ball_cutoffs (half_lt_self hρ) (half_lt_self hσ)
  have hΛ := cut.slope_one
  have hC : 0 ≤ basicConstant c M κ ζ Z := by
    rw [basicConstant]
    positivity
  refine ⟨2 * (basicConstant c M κ ζ Z * Λ), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S hL hB d
  obtain ⟨z, value, bound⟩ := basic_energy_step S.injective S.contractive (S.mask 0 hL)
    (isOpen_tagBall ρ σ)
    S.regular_cont (fun z hz f => by
      rw [S.regular_mask 0 hL z hz]
      exact (S.regularFamily 0 0 z).le_of_opNorm_le ((S.regular 0 hL).bound 0 (by simp) z hz) _)
    S.equation hM (cut.nested.trans cut.inside) (cut.nested.trans cut.region) cut.small hΛ
    cut.slope hB
  have openV := isOpen_tagBall (ρ / 2) (σ / 2)
  refine ((energy_firstOrder S.injective S.contractive z d _ openV).mono subset_rfl
    (isLowerSet_firstOrder 0) subset_rfl (show _ ≤ 2 * (basicConstant c M κ ζ Z * Λ) * B by
      linarith)).congr (zero_mem_firstOrder 0) openV ?_
  have near : ∀ᵐ x ∂(volume : Measure (Euclid 6)), x ∈ tagBall (ρ / 2) (σ / 2) →
      (K 1).compLpL 2 volume (energyValue I w) x = energyValue I z x := by
    rw [value]
    filter_upwards [(K 1).coeFn_compLpL (energyValue I w), cutFunction_ae (U := univ)
      ((Lp.locallyL2 (energyValue I w)).fibre (K 1)) (subset_univ (tsupport (⇑χ)))] with x h₁ h₂ hx
    rw [h₁, h₂, one x hx, one_smul]
  filter_upwards [twoTagTail_local (d := d) (tagProduct_tagBall _ _) near,
    twoTagTail_fibre (K 1) (energyValue I w) (d := d)] with x h₁ h₂ hx
  exact h₂.symm.trans (h₁ hx)

/-- A new word is a letter followed by `s + 1` letters of the second tag. -/
private theorem split_firstOrder {s : ℕ} {a : Multiset (Fin 6)} (ha : a ∈ firstOrder (s + 1))
    (new : a ∉ firstOrder s) : ∃ k i e, a = k ::ₘ letterY i ::ₘ e ∧
      letterY i ::ₘ e ∈ tagOrder 0 (s + 1) ∧ e ∈ tagOrder 0 s := by
  simp only [firstOrder, tagOrder, mem_union, mem_ofPred_eq, not_or, not_and, not_le] at ha new
  obtain ⟨k, b, rfl, hb, hb'⟩ : ∃ k b, a = k ::ₘ b ∧ orderX b = 0 ∧ orderY b = s + 1 := by
    by_cases hx : orderX a = 0
    · obtain ⟨k, b, rfl⟩ := exists_letterY (c := a) (by omega)
      rw [orderX_cons_letterY, orderY_cons_letterY] at ha new
      rw [orderX_cons_letterY] at hx
      exact ⟨_, b, rfl, hx, by omega⟩
    · obtain ⟨k, b, rfl⟩ := exists_letterX hx
      rw [orderX_cons_letterX, orderY_cons_letterX] at ha new
      exact ⟨_, b, rfl, by omega, by omega⟩
  obtain ⟨i, e, rfl⟩ := exists_letterY (c := b) (by omega)
  refine ⟨k, i, e, rfl, ⟨hb.le, hb'.le⟩, ?_, ?_⟩
  · rw [orderX_cons_letterY] at hb; exact hb.le
  · rw [orderY_cons_letterY] at hb'; exact (Nat.succ_injective hb').le

/-- The first derivatives make every tail vanish on the axis. -/
private theorem exists_first_classes.{u} (s d : ℕ) {ρ σ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hσ : 0 < σ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {K : H →L[ℝ] H} {v : Column 6 H}
          {B : ℝ},
      0 ≤ B → (∀ e ≤ d, JetBound (tagBall ρ σ) (firstOrder s) B (maskedTail K e v)) →
        ∀ e ≤ d, Weighted (3 / 4 * ρ) (3 / 4 * σ) (min 1 (e + 1) : ℕ) 1 s (C * B)
          (maskedTail K e v) := by
  choose C hC order using fun e => exists_tail_order.{u} e 1 s (show 0 < 3 / 4 * ρ by linarith)
    (show 0 < 3 / 4 * σ by linarith) (show 3 / 4 * ρ < ρ by linarith)
    (show 3 / 4 * σ < σ by linarith) hρ₁
  refine ⟨1 + ∑ e ∈ Finset.range (d + 1), C e,
    le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => hC e), ?_⟩
  intro H _ _ _ _ K v B hB h e he
  obtain ⟨J, jet, start, bound⟩ := (h e he).mono subset_rfl (isLowerSet_tagOrder 1 s)
    subset_union_left le_rfl
  have := order e jet bound (by rw [start]; exact maskedTail_fixed K v)
  rw [start] at this
  refine this.mono le_rfl le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_right ?_ hB)
  have := Finset.single_le_sum (f := C) (fun e _ => hC e)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  linarith

/-- One more derivative in the second tag. -/
private theorem exists_second_step.{u, v} (s d : ℕ) (hs : s ≤ 1) {ρ σ : ℝ} (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1)
    (hσ : 0 < σ) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (j : ℕ), j < L →
      1 + s + d ≤ R → 0 ≤ B →
      (∀ e ≤ d, JetBound (tagBall ρ σ) (firstOrder s) B (maskedTail (K j) e (energyValue I w))) →
        JetBound (tagBall (ρ / 2) (σ / 2)) (firstOrder (s + 1)) (C * B)
          (maskedTail (K (j + 1)) d (energyValue I w)) := by
  obtain ⟨A, hA, classes⟩ := exists_first_classes.{u} s d hρ hρ₁ hσ
  obtain ⟨C₂, hC₂, gain⟩ := exists_tail_ball_gain.{u, v} 1 1 s d 0 s 0 hs zero_le_one (by omega)
    (show ρ / 2 < 3 / 4 * ρ by linarith) (show σ / 2 < 3 / 4 * σ by linarith) (by linarith)
    (by linarith) c M κ ζ Z hc hM
  have hCA : 0 ≤ C₂ * A := by positivity
  refine ⟨c + C₂ * A, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR hB h
  have mask := S.mask j hj
  have ball := (h d le_rfl).mono (tagBall_mono (show 3 / 4 * ρ ≤ ρ by linarith)
    (show 3 / 4 * σ ≤ σ by linarith)) (isLowerSet_tagOrder 0 (s + 1)) subset_union_right
      (show B ≤ A * B from le_mul_of_one_le_left hB hA)
  have next := gain (S.mono (by linarith) (by linarith)) j hj hR (classes hB h) ball
  have old := (h d le_rfl).fibre mask.factor hc mask.factor_norm
  rw [masked_factor mask] at old
  have sub := tagBall_mono (show ρ / 2 ≤ ρ by linarith) (show σ / 2 ≤ σ by linarith)
  refine .of_each (isOpen_tagBall _ _) (isLowerSet_firstOrder _)
    ((old.locallyL2 (zero_mem_firstOrder s)).mono sub) fun a ha => ?_
  by_cases mem : a ∈ firstOrder s
  · obtain ⟨f, weak, bound⟩ := old.derivative mem
    exact ⟨f, weak.mono sub, bound.mono sub (mul_le_mul_of_nonneg_right (by linarith) hB)⟩
  obtain ⟨k, i, e, rfl, hb, he⟩ := split_firstOrder ha mem
  obtain ⟨f, weak, bound⟩ := next _ hb (letterY i) e rfl he k
  refine ⟨f, weak, bound.mono subset_rfl ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hB

private theorem le_sum {C : ℕ → ℝ} (hC : ∀ d, 0 ≤ C d) {d D : ℕ} (hd : d ≤ D) {B : ℝ} (hB : 0 ≤ B) :
    C d * B ≤ (∑ e ∈ Finset.range (D + 1), C e) * B :=
  mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun e _ => hC e)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))) hB

/-- One more derivative in the second tag for all degrees up to `D`. -/
private theorem exists_uniform_step.{u, v} (s D : ℕ) (hs : s ≤ 1) {ρ σ : ℝ} (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hσ : 0 < σ) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (j : ℕ), j < L →
      1 + s + D ≤ R → 0 ≤ B →
      (∀ e ≤ D, JetBound (tagBall ρ σ) (firstOrder s) B (maskedTail (K j) e (energyValue I w))) →
        ∀ e ≤ D, JetBound (tagBall (ρ / 2) (σ / 2)) (firstOrder (s + 1)) (C * B)
          (maskedTail (K (j + 1)) e (energyValue I w)) := by
  choose C hC step using fun d => exists_second_step.{u, v} s d hs hρ hρ₁ hσ c M κ ζ Z hc hM
  refine ⟨∑ e ∈ Finset.range (D + 1), C e, Finset.sum_nonneg fun e _ => hC e, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR hB h e he
  exact (step e S j hj (by omega) hB fun e' he' => h e' (he'.trans he)).mono subset_rfl
    (isLowerSet_firstOrder _) subset_rfl (le_sum hC he hB)

/-- The state of order one. -/
private theorem exists_first_state.{u, v} (D : ℕ) {ρ σ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hσ : 0 < σ) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
      (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w), 3 ≤ L → D + 2 ≤ R →
      SquareBound (tagBall ρ σ) B (fun z => K 0 (energyValue I w z)) →
      ∀ d ≤ D, TailState (K 3) (energyValue I w) 1 d (ρ / 16) (σ / 16) (C * B) := by
  obtain ⟨C₀, hC₀, zero⟩ := exists_basic_order.{u, v} hρ hσ c M κ ζ Z hc hM
  obtain ⟨C₁, hC₁, one⟩ := exists_uniform_step.{u, v} 0 D zero_le_one (half_pos hρ)
    ((half_le_self hρ.le).trans hρ₁) (half_pos hσ) c M κ ζ Z hc hM
  obtain ⟨C₂, hC₂, two⟩ := exists_uniform_step.{u, v} 1 D le_rfl (half_pos (half_pos hρ))
    ((half_le_self (half_pos hρ).le).trans ((half_le_self hρ.le).trans hρ₁))
    (half_pos (half_pos hσ)) c M κ ζ Z hc hM
  choose C₃ hC₃ state using fun d => exists_state_of_ball.{u} (ρ' := ρ / 16) (σ' := σ / 16)
    (ρ := ρ / 2 / 2 / 2) (σ := σ / 2 / 2 / 2) 1 d (by omega) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  refine ⟨(∑ e ∈ Finset.range (D + 1), C₃ e) * (C₂ * (C₁ * C₀)),
    mul_nonneg (Finset.sum_nonneg fun e _ => hC₃ e) (mul_nonneg hC₂ (mul_nonneg hC₁ hC₀)), ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S hL hR hB d hd
  have B₁ : 0 ≤ C₀ * B := mul_nonneg hC₀ hB.1
  have B₂ : 0 ≤ C₁ * (C₀ * B) := mul_nonneg hC₁ B₁
  have h₁ := one (S.mono (by linarith) (by linarith)) 1 (by omega) (by omega) B₁
    fun e _ => zero S (by omega) hB e
  have h₂ := two (S.mono (by linarith) (by linarith)) 2 (by omega) (by omega) B₂ h₁ d hd
  refine (state d (h₂.mono subset_rfl (isLowerSet_tagOrder 1 2) subset_union_left le_rfl)).mono
    le_rfl le_rfl ((le_sum hC₃ hd (mul_nonneg hC₂ B₂)).trans_eq ?_)
  simp only [mul_assoc]

/-- **All derivatives of the tails.** For every order `J` in the first tag and every degree `d ≤ D`,
the derivatives of the tail of degree `d` with at most two letters of the second tag are bounded by
the square integral of the column with the first mask, with the weight `‖x‖ ^ (J - d - 2)₊` for the
order `J`. Neither the constant nor the radii depend on the spaces of values. -/
theorem exists_tail_state.{u, v} (D J : ℕ) (hJ : 1 ≤ J) {ρ σ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hσ : 0 < σ) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ} {w : energyGraph 6 I}
      (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w), J + 2 ≤ L → J + 1 + D ≤ R →
      SquareBound (tagBall ρ σ) B (fun z => K 0 (energyValue I w z)) →
      ∀ d ≤ D, TailState (K (J + 2)) (energyValue I w) J d (ρ / 2 ^ (J + 3)) (σ / 2 ^ (J + 3))
        (C * B) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    obtain ⟨C, hC, state⟩ := exists_first_state.{u, v} D hρ hρ₁ hσ c M κ ζ Z hc hM
    refine ⟨C, hC, ?_⟩
    intro F H _ _ _ _ _ _ _ _ I N K L R B w S hL hR hB d hd
    have := state S hL (by omega) hB d hd
    norm_num at this ⊢
    exact this
  | succ J hJ ih =>
    obtain ⟨C, hC, state⟩ := ih
    have pos : (0:ℝ) < 2 ^ (J + 3) := by positivity
    have one : (1:ℝ) ≤ 2 ^ (J + 3) := one_le_pow₀ (by norm_num)
    have small : ρ / 2 ^ (J + 3) ≤ ρ := div_le_self hρ.le one
    choose C' hC' step using fun d => exists_state_step.{u, v} J d hJ (div_pos hρ pos)
      (small.trans hρ₁) (div_pos hσ pos) c M κ ζ Z hc hM
    refine ⟨(∑ e ∈ Finset.range (D + 1), C' e) * C,
      mul_nonneg (Finset.sum_nonneg fun e _ => hC' e) hC, ?_⟩
    intro F H _ _ _ _ _ _ _ _ I N K L R B w S hL hR hB d hd
    have := step d (S.mono small (div_le_self hσ.le one)) (J + 2) (by omega) (by omega)
      fun e he => state S (by omega) (by omega) hB e (he.trans hd)
    rw [div_div, div_div, ← pow_succ] at this
    rw [mul_assoc]
    exact this.mono le_rfl le_rfl (le_sum hC' hd (mul_nonneg hC hB.1))

end ThermalCrystals.Ground.LiftRegularity
