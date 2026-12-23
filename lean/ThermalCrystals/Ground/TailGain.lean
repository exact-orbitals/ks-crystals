module

public import ThermalCrystals.Ground.JetBound
public import ThermalCrystals.Ground.UnitField
public import ThermalCrystals.Ground.WeightedGain

/-! # One more derivative, on balls and with a weight

The two forms in which the energy step enters the induction. On a ball the next derivative is square
integrable (`exists_ball_gain`). Off the axis a weight `‖x‖ ^ p` on the present order and `‖x‖ ^ (p
+ 1)` on the source give the weight `‖x‖ ^ (p + 1)` on the next order (`exists_annular_gain`). The
constants do not depend on the spaces of values. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

theorem ColumnEquation.mono {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H} {N : H →L[ℝ] H} {U U' : Set (Euclid 6)} {κ ζ : ℝ}
    {g g' : Euclid 6 → H} {w : energyGraph 6 I} (h : ColumnEquation I N U κ ζ g w) (sub : U' ⊆ U)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ U' → g z = g' z) :
    ColumnEquation I N U' κ ζ g' w := by
  obtain ⟨G, source, law⟩ := h.source
  refine ⟨G, ?_, fun θ ⟨C, compact, le, zero⟩ fixed => law θ ⟨C, compact, le.trans sub, zero⟩ fixed⟩
  filter_upwards [source, same] with z h₁ h₂ hz
  rw [h₁ (sub hz), h₂ hz]

/-- **The gain on a ball.** -/
theorem exists_ball_gain.{u, v} (m t : ℕ) (ht : t ≤ 1) {ρ₀ ρ₁ σ₀ σ₁ : ℝ} (hρ : ρ₀ < ρ₁)
    (hσ : σ₀ < σ₁)
    (c κ ζ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {g : Euclid 6 → H} {w : energyGraph 6 I}
      {S : Set (Multiset (Fin 6))} {B : ℝ}, Function.Injective I → (∀ f, ‖I f‖ ≤ ‖f‖) →
      MaskStep I N K K' c → ColumnEquation I N (tagBall ρ₁ σ₁) κ ζ g w → 0 ≤ B →
      JetBound (tagBall ρ₁ σ₁) (tagOrder m (t + 1)) B (fun z => K' (energyValue I w z)) →
      JetBound (tagBall ρ₁ σ₁) S B (fun z => K (g z)) →
      ∀ a ∈ tagOrder m (t + 1), ∀ i b, a = i ::ₘ b → b ∈ S → ∀ j, ∃ v,
        HasWeakDerivative (tagBall ρ₀ σ₀) (j ::ₘ a) (fun z => K (energyValue I w z)) v ∧
          SquareBound (tagBall ρ₀ σ₀) (C * B) v := by
  obtain ⟨Ce, e, he⟩ := exists_unitField
  obtain ⟨Λ, χ, ψ, cut, one⟩ := exists_ball_cutoffs hρ hσ
  have hΛ := cut.slope_one
  refine ⟨(∑ n ∈ Finset.range (m + t + 2), |gainConstant c Ce κ ζ n|) * (Λ + 1), by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I N K K' g w S B inj contractive mask eq hB h hG a ha i b split hb j
  obtain ⟨J, jet, start, bound⟩ := h
  obtain ⟨JG, jetG, startG, boundG⟩ := hG
  obtain ⟨v, hv, weak, gain⟩ := two_tag_gain inj contractive mask he ht (isOpen_tagBall ρ₁ σ₁) eq
      jet
    (.of_forall fun z _ => (congrFun start z).symm) jetG (.of_forall fun z _ =>
        (congrFun startG z).symm)
    ha split hb j
  have sub := tagBall_mono hρ.le hσ.le
  refine ⟨v, weak.mono sub, SquareBound.of_cutFunction hv (cut.nested.trans cut.inside)
    (isOpen_tagBall ρ₀ σ₀).measurableSet one ?_⟩
  refine (gain cut (fun c hc hc' => bound c ⟨hc.trans_le ha.1, hc'⟩) (boundG b hb)).trans ?_
  have card : a.card ∈ Finset.range (m + t + 2) := by
    rw [Finset.mem_range, ← orderX_add_orderY]
    have := ha.1
    have := ha.2
    omega
  have le := (le_abs_self (gainConstant c Ce κ ζ a.card)).trans
    (Finset.single_le_sum (f := fun n => |gainConstant c Ce κ ζ n|) (fun _ _ => abs_nonneg _) card)
  calc _ ≤ _ := mul_le_mul_of_nonneg_right le (by positivity)
    _ = _ := by ring

/-- **The gain with a weight.** -/
theorem exists_annular_gain.{u, v} (J p : ℕ) (hJ : 1 ≤ J) {ρ σ₀ σ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hσ : σ₀ < σ₁) (c κ ζ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Type v} {H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {I : F →L[ℝ] H} {N K K' : H →L[ℝ] H} {g : Euclid 6 → H} {w : energyGraph 6 I}
      {B : ℝ} {q r : ℤ} {l : ℕ}, Function.Injective I → (∀ f, ‖I f‖ ≤ ‖f‖) →
      MaskStep I N K K' c → ColumnEquation I N (punctured ρ σ₁) κ ζ g w →
      Weighted ρ σ₁ q J 2 B (fun z => K' (energyValue I w z)) →
      (∀ a, orderX a = J → orderY a ≤ 2 → ∃ f,
        HasWeakDerivative (punctured ρ σ₁) a (fun z => K' (energyValue I w z)) f ∧
          SquareBound (punctured ρ σ₁) B fun z => ‖tagX z‖ ^ p • f z) →
      J ≤ l + 1 → (J : ℤ) = r + p + 2 → Weighted ρ σ₁ r l 2 B (fun z => K (g z)) →
      ∀ a, orderX a = J → orderY a ≤ 2 → ∀ j, ∃ v,
        HasWeakDerivative (punctured (ρ / 2) σ₀) (j ::ₘ a) (fun z => K (energyValue I w z)) v ∧
          SquareBound (punctured (ρ / 2) σ₀) (C * B) fun z => ‖tagX z‖ ^ (p + 1) • v z := by
  classical
  obtain ⟨Ce, e, he⟩ := exists_unitField
  let words := (finite_words (n := 6) (J + 2)).toFinset.filter fun c => orderX c = J ∧ orderY c ≤ 2
  obtain ⟨C, hC, sum⟩ := weighted_gain.{u} hρ hρ₁ hσ p words.card
  refine ⟨C * (∑ n ∈ Finset.range (J + 3), |gainConstant c Ce κ ζ n|) * 2, by positivity, ?_⟩
  intro F H _ _ _ _ _ _ I N K K' g w B q r l inj contractive mask eq h top hl hr hG a ha ha' j
  have openU := isOpen_punctured ρ σ₁
  have hB := h.nonneg
  obtain ⟨i, b, rfl⟩ := exists_letterX (c := a) (by omega)
  have hbX : orderX b + 1 = J := by rw [← ha, orderX_cons_letterX]
  have hbY : orderY b ≤ 2 := by rwa [orderY_cons_letterX] at ha'
  have hb : b ∈ tagOrder l 2 := ⟨by omega, hbY⟩
  obtain ⟨j₀, jet, start, -⟩ := h
  obtain ⟨JG, jetG, startG, boundG⟩ := hG
  obtain ⟨v, hv, weak, gain⟩ := two_tag_gain (t := 1) inj contractive mask he le_rfl openU eq jet
    (.of_forall fun z _ => (congrFun start z).symm) jetG (.of_forall fun z _ =>
        (congrFun startG z).symm)
    (a := letterX i ::ₘ b) ⟨ha.le, ha'⟩ rfl hb j
  have card : (letterX i ::ₘ b).card ∈ Finset.range (J + 3) := by
    rw [Finset.mem_range, ← orderX_add_orderY]
    omega
  have le := (le_abs_self (gainConstant c Ce κ ζ (letterX i ::ₘ b).card)).trans
    (Finset.single_le_sum (f := fun n => |gainConstant c Ce κ ζ n|) (fun _ _ => abs_nonneg _) card)
  refine ⟨v, weak.mono (punctured_mono (by linarith) hσ.le), ?_⟩
  have key := sum words j₀ (JG b) v (∑ n ∈ Finset.range (J + 3), |gainConstant c Ce κ ζ n|) B B
      le_rfl
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) hB hv ?_ ?_ ?_
  · refine key.mono subset_rfl (le_of_eq (by ring))
  · intro Q Λ B₁ B₂ χ ψ cut hB₁ hf hG'
    have := cut.slope_one
    have := hG'.1
    refine (gain cut (fun c hc hc' => hf c ?_) hG').trans
      (mul_le_mul_of_nonneg_right le (by positivity))
    refine Finset.mem_filter.mpr ⟨(finite_words _).mem_toFinset.mpr ?_, hc.trans ha, hc'⟩
    change c.card ≤ J + 2
    rw [← orderX_add_orderY]
    omega
  · intro c hc
    obtain ⟨-, hc, hc'⟩ := Finset.mem_filter.mp hc
    obtain ⟨f, hf, bound⟩ := top c hc hc'
    refine bound.congr ?_
    have loc : LocallyL2 (punctured ρ σ₁) f := by
      simp only [← zpow_natCast] at bound
      exact bound.locallyL2_of_weight
    have mem : c ∈ tagOrder J 2 := ⟨hc.le, hc'⟩
    have := (start ▸ jet.weak c mem).unique openU (jet.mem c mem) loc hf
    filter_upwards [ae_restrict_of_ae this, ae_restrict_mem openU.measurableSet] with z e hz
    rw [e hz]
  · have := boundG b hb
    rw [show (orderX b : ℤ) - r = ((p + 1 : ℕ) : ℤ) by push_cast; omega] at this
    simpa only [zpow_natCast] using this

end ThermalCrystals.Ground.LiftRegularity
