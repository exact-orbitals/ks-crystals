module

public import ThermalCrystals.Ground.TailSystem

/-! # The derivatives of the angular tails in the first tag

The induction over the order `J` of the derivatives in the first tag, for all tails of degree `d ≤
D` at once and with two derivatives in the second tag. The state of order `J` says that the tail of
degree `d` vanishes on the axis to the order `min J (d + 1)`, that its derivatives of order `J` are
square integrable with the weight `‖x‖ ^ (J - d - 2)₊`, and that for `J ≤ d + 2` they are
derivatives on the ball. Each step uses one mask. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

section State

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {K K' : H →L[ℝ] H} {v : Column 6 H} {J d : ℕ}
  {ρ σ ρ' σ' B B' : ℝ}

/-- The bounds for the tail of degree `d` of the column `v` with the mask `K`, for the order `J` in
the first tag. -/
structure TailState (K : H →L[ℝ] H) (v : Column 6 H) (J d : ℕ) (ρ σ B : ℝ) : Prop where
  order : Weighted ρ σ (min J (d + 1) : ℕ) J 2 B (maskedTail K d v)
  top : ∀ a, orderX a = J → orderY a ≤ 2 → ∃ f,
    HasWeakDerivative (punctured ρ σ) a (maskedTail K d v) f ∧
      SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ (J - d - 2) • f z
  ball : J ≤ d + 2 → JetBound (tagBall ρ σ) (tagOrder J 2) B (maskedTail K d v)

theorem TailState.mono (h : TailState K v J d ρ σ B) (hρ : ρ' ≤ ρ) (hσ : σ' ≤ σ) (hB : B ≤ B') :
    TailState K v J d ρ' σ' B' where
  order := h.order.mono hρ hσ le_rfl le_rfl hB
  top := fun a ha ha' => by
    obtain ⟨f, weak, bound⟩ := h.top a ha ha'
    exact ⟨f, weak.mono (punctured_mono hρ hσ), bound.mono (punctured_mono hρ hσ) hB⟩
  ball := fun hJ => (h.ball hJ).mono (tagBall_mono hρ hσ) (isLowerSet_tagOrder _ _) subset_rfl hB

/-- The tail of a masked tail. -/
theorem maskedTail_fixed (K : H →L[ℝ] H) (v : Column 6 H) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ σ →
      regionTail (tagBall ρ σ) d (maskedTail K d v) z = maskedTail K d v z := by
  filter_upwards [regionTail_masked (d := d) (tagProduct_tagBall ρ σ) K (twoTagTail d v)] with z h
      hz
  refine (h hz).trans ?_
  rw [maskedTail, twoTagTail_idem, maskedTail]

/-- Square-integrable derivatives on a ball give the state for the orders `J ≤ d + 2`. -/
theorem exists_state_of_ball.{u} (J d : ℕ) (hJ : J ≤ d + 2) (hρ₀ : 0 < ρ') (hσ₀ : 0 < σ')
    (hρ : ρ' < ρ) (hσ : σ' < σ) (hρ₁ : ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] {K : H →L[ℝ] H} {v : Column 6 H} {B : ℝ},
      JetBound (tagBall ρ σ) (tagOrder J 2) B (maskedTail K d v) →
        TailState K v J d ρ' σ' (C * B) := by
  obtain ⟨C, hC, order⟩ := exists_tail_order.{u} d J 2 hρ₀ hσ₀ hρ hσ hρ₁
  refine ⟨C + 1, by positivity, ?_⟩
  intro H _ _ _ _ K v B h
  have sub : punctured ρ' σ' ⊆ tagBall ρ σ :=
    inter_subset_left.trans (tagBall_mono hρ.le hσ.le)
  obtain ⟨j, jet, start, bound⟩ := h
  have hB := (bound 0 (zero_mem_tagOrder _ _)).1
  have le₁ : C * B ≤ (C + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB
  have le₂ : B ≤ (C + 1) * B := le_mul_of_one_le_left hB (by linarith)
  refine ⟨?_, fun a ha ha' => ?_, fun _ => ?_⟩
  · have := order jet bound (by rw [start]; exact maskedTail_fixed K v)
    rw [start] at this
    exact this.mono le_rfl le_rfl le_rfl le_rfl le₁
  · have mem : a ∈ tagOrder J 2 := ⟨ha.le, ha'⟩
    refine ⟨j a, (start ▸ jet.weak a mem).mono sub, ?_⟩
    rw [show J - d - 2 = 0 by omega]
    simp only [pow_zero, one_smul]
    exact (bound a mem).mono sub le₂
  · exact JetBound.mono ⟨j, jet, start, bound⟩ (tagBall_mono hρ.le hσ.le) (isLowerSet_tagOrder _ _)
      subset_rfl le₂

end State

/-- The words of order `J + 1` in the first tag. -/
private theorem split_top {J : ℕ} {a : Multiset (Fin 6)} (ha : orderX a = J + 1)
    (ha' : orderY a ≤ 2) : ∃ k b, a = letterX k ::ₘ b ∧ orderX b = J ∧ orderY b ≤ 2 := by
  obtain ⟨k, b, rfl⟩ := exists_letterX (c := a) (by omega)
  rw [orderX_cons_letterX] at ha
  rw [orderY_cons_letterX] at ha'
  exact ⟨k, b, rfl, by omega, ha'⟩

theorem masked_factor {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {c : ℝ}
    (mask : MaskStep I N K K' c) (d : ℕ) (v : Column 6 H) :
    (fun z => mask.factor (maskedTail K' d v z)) = maskedTail K d v :=
  funext fun _ => (mask.split _).symm

/-- The induction step for the derivatives that are square integrable on a ball. -/
private theorem exists_low_step.{u, v} (J d : ℕ) (hJ : 1 ≤ J) (low : J + 1 ≤ d + 2) {ρ σ : ℝ}
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hσ : 0 < σ) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (j : ℕ), j < L →
      J + 2 + d ≤ R → (∀ e ≤ d, TailState (K j) (energyValue I w) J e ρ σ B) →
        JetBound (tagBall (3 / 4 * ρ) (3 / 4 * σ)) (tagOrder (J + 1) 2) (C * B)
          (maskedTail (K (j + 1)) d (energyValue I w)) := by
  obtain ⟨C₁, hC₁, gain⟩ := exists_tail_ball_gain.{u, v} J J 2 d J 1 (J - 1) le_rfl (by omega)
    (by omega) (show 3 / 4 * ρ < ρ by linarith) (show 3 / 4 * σ < σ by linarith) hρ hρ₁ c M κ ζ Z
    hc hM
  refine ⟨c + C₁, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR h
  have mask := S.mask j hj
  have ball := (h d le_rfl).ball (by omega)
  have hB := (h d le_rfl).order.nonneg
  have old := ball.fibre mask.factor hc mask.factor_norm
  rw [masked_factor mask] at old
  refine (old.mono (tagBall_mono (by linarith) (by linarith)) (isLowerSet_tagOrder J 2) subset_rfl
    (mul_le_mul_of_nonneg_right (by linarith) hB)).grow (isOpen_tagBall _ _) fun a ha ha' => ?_
  obtain ⟨k, b, rfl, hb, hb'⟩ := split_top ha ha'
  obtain ⟨i, e, rfl⟩ := exists_letterX (c := b) (by omega)
  obtain ⟨f, weak, bound⟩ := gain S j hj hR (fun e he => (h e he).order) ball _ ⟨hb.le, hb'⟩
    (letterX i) e rfl ⟨by rw [orderX_cons_letterX] at hb; omega,
      by rwa [orderY_cons_letterX] at hb'⟩ (letterX k)
  exact ⟨f, weak, bound.mono subset_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)⟩

/-- The induction step for the derivatives with a weight. -/
private theorem exists_high_step.{u, v} (d p : ℕ) {ρ σ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hσ : 0 < σ)
    (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (j : ℕ), j < L →
      d + p + 2 + 2 + d ≤ R → (∀ e ≤ d, TailState (K j) (energyValue I w) (d + p + 2) e ρ σ B) →
        TailState (K (j + 1)) (energyValue I w) (d + p + 2 + 1) d (ρ / 2) (σ / 2) (C * B) := by
  obtain ⟨C₁, hC₁, gain⟩ := exists_tail_annular_gain.{u, v} d p hρ hρ₁
    (show σ / 2 < σ by linarith) c M κ ζ Z hc hM
  refine ⟨c + C₁, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR h
  have mask := S.mask j hj
  have hB := (h d le_rfl).order.nonneg
  have start := (h d le_rfl).top
  rw [show d + p + 2 - d - 2 = p by omega] at start
  have top := gain S j hj hR (fun e he => (h e he).order) start
  have old := ((h d le_rfl).order.fibre mask.factor hc mask.factor_norm).mono
    (show ρ / 2 ≤ ρ by linarith) (show σ / 2 ≤ σ by linarith) le_rfl le_rfl
    (show c * B ≤ (c + C₁) * B from mul_le_mul_of_nonneg_right (by linarith) hB)
  rw [masked_factor mask, show min (d + p + 2) (d + 1) = min (d + p + 2 + 1) (d + 1) by omega]
    at old
  have next (a) (ha : orderX a = d + p + 2 + 1) (ha' : orderY a ≤ 2) : ∃ f,
      HasWeakDerivative (punctured (ρ / 2) (σ / 2)) a (maskedTail (K (j + 1)) d (energyValue I w)) f
          ∧
        SquareBound (punctured (ρ / 2) (σ / 2)) ((c + C₁) * B) fun z =>
          ‖tagX z‖ ^ (p + 1) • f z := by
    obtain ⟨k, b, rfl, hb, hb'⟩ := split_top ha ha'
    obtain ⟨f, weak, bound⟩ := top b hb hb' (letterX k)
    exact ⟨f, weak, bound.mono subset_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)⟩
  refine ⟨old.grow fun a ha ha' => ?_, fun a ha ha' => ?_, fun le => absurd le (by omega)⟩
  · obtain ⟨f, weak, bound⟩ := next a ha ha'
    simp only [← zpow_natCast] at bound
    exact ⟨f, weak, bound.weaken (by linarith) (by push_cast; omega)⟩
  · rw [show d + p + 2 + 1 - d - 2 = p + 1 by omega]
    exact next a ha ha'

/-- **The induction step.** -/
theorem exists_state_step.{u, v} (J d : ℕ) (hJ : 1 ≤ J) {ρ σ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hσ : 0 < σ) (c M κ ζ Z : ℝ) (hc : 0 ≤ c) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
      {I : F →L[ℝ] H} {N : H →L[ℝ] H} {K : ℕ → H →L[ℝ] H} {L R : ℕ} {B : ℝ}
      {w : energyGraph 6 I} (_ : TwoTagSystem I N K L R ρ σ c M κ ζ Z w) (j : ℕ), j < L →
      J + 2 + d ≤ R → (∀ e ≤ d, TailState (K j) (energyValue I w) J e ρ σ B) →
        TailState (K (j + 1)) (energyValue I w) (J + 1) d (ρ / 2) (σ / 2) (C * B) := by
  by_cases low : J + 1 ≤ d + 2
  · obtain ⟨C₁, hC₁, gain⟩ := exists_low_step.{u, v} J d hJ low hρ hρ₁ hσ c M κ ζ Z hc hM
    obtain ⟨C₂, hC₂, state⟩ := exists_state_of_ball.{u} (ρ' := ρ / 2) (σ' := σ / 2) (ρ := 3 / 4 * ρ)
      (σ := 3 / 4 * σ) (J + 1) d low (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
    refine ⟨C₂ * C₁, by positivity, ?_⟩
    intro F H _ _ _ _ _ _ _ _ I N K L R B w S j hj hR h
    rw [mul_assoc]
    exact state (gain S j hj hR h)
  · obtain ⟨p, rfl⟩ : ∃ p, J = d + p + 2 := ⟨J - d - 2, by omega⟩
    exact exists_high_step.{u, v} d p hρ hρ₁ hσ c M κ ζ Z hc hM

end ThermalCrystals.Ground.LiftRegularity
