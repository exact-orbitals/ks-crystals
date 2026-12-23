module

public import ThermalCrystals.Ground.WeightedGain
public import ThermalCrystals.Ground.HomogeneousFamily

/-! # Classes with homogeneous weights at the axis of the first tag

`Weighted ρ σ q p s B f` states that `f` has, off the axis `x = 0` of the chart `‖x‖ < ρ`, `‖y‖ <
σ`, weak derivatives of order at most `p` in the first tag and `s` in the second, and that `‖x‖ ^ (i
- q) ∂ₓⁱ ∂_yʲ f` is bounded by `B` in `L²`. Such functions vanish on the axis to the order `q` in
the mean. A function that is homogeneous of degree `a` in `x` maps the class `q` to the class `q +
a`, a derivative in `x` maps it to `q - 1`, and a smooth field preserves it. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

section Words

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : Set (Euclid n)} {b : Multiset (Fin n)} {i : Fin n} {f g k : Euclid n → H}

private theorem single_letter (h : HasWeakDerivative U {i} f g) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) :
    ∫ z, cutDerivs (i ::ₘ b) φ z • f z = -∫ z, cutDerivs b φ z • g z := by
  rw [cutDerivs_cons]
  exact hasWeakDerivative_single.mp h _ ((tsupport_cutDerivs b φ).trans hφ)

/-- The derivative along a word, with one letter first. -/
theorem HasWeakDerivative.first (h : HasWeakDerivative U {i} f g) (h' : HasWeakDerivative U b g k) :
    HasWeakDerivative U (i ::ₘ b) f k := by
  intro φ hφ
  rw [single_letter h hφ, h' φ hφ, Multiset.card_cons, pow_succ, mul_neg_one, neg_smul]

/-- The derivatives of a derivative. -/
theorem HasWeakDerivative.rest (h : HasWeakDerivative U {i} f g)
    (h' : HasWeakDerivative U (i ::ₘ b) f k) : HasWeakDerivative U b g k := by
  intro φ hφ
  have := h' φ hφ
  rw [single_letter h hφ, Multiset.card_cons, pow_succ, mul_neg_one, neg_smul] at this
  exact neg_injective this

theorem LocallyL2.congr (h : LocallyL2 U f)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → g z = f z) : LocallyL2 U g := by
  intro φ hφ
  refine (h φ hφ).ae_eq ?_
  filter_upwards [same] with z hz
  by_cases hs : z ∈ tsupport (⇑φ)
  · rw [hz (hφ hs)]
  · rw [image_eq_zero_of_notMem_tsupport hs, zero_smul, zero_smul]

end Words

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {ρ σ B B' C : ℝ} {q q' a : ℤ} {p p' s s' : ℕ} {f g : Euclid 6 → H}

theorem norm_tagX_pos {z : Euclid 6} (hz : z ∈ punctured ρ σ) : 0 < ‖tagX z‖ := norm_pos_iff.mpr hz.2

private theorem continuousOn_weight (k : ℤ) :
    ContinuousOn (fun z : Euclid 6 => ‖tagX z‖ ^ k) (punctured ρ σ) :=
  fun _ hz => (tagX.continuous.norm.continuousAt.zpow₀ k
    (.inl (norm_tagX_pos hz).ne')).continuousWithinAt

theorem weight_smul_cancel (k : ℤ) {z : Euclid 6} (hz : z ∈ punctured ρ σ) (u : H) :
    ‖tagX z‖ ^ (-k) • ‖tagX z‖ ^ k • u = u := by
  rw [smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (norm_tagX_pos hz).ne'), one_smul]

/-- A weighted bound off the axis gives local square integrability. -/
theorem SquareBound.locallyL2_of_weight {k : ℤ}
    (h : SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ k • f z) :
    LocallyL2 (punctured ρ σ) f := by
  have openU := isOpen_punctured ρ σ
  have := (h.locallyL2 openU.measurableSet).field openU (V := H)
    (m := fun z => ‖tagX z‖ ^ (-k) • ContinuousLinearMap.id ℝ H)
    ((continuousOn_weight (-k)).smul continuousOn_const)
  refine this.congr (.of_forall fun z hz => ?_)
  exact (weight_smul_cancel k hz (f z)).symm

/-- A stronger weight. -/
theorem SquareBound.weaken (hρ : ρ ≤ 1) {k l : ℤ} (le : k ≤ l)
    (h : SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ k • f z) :
    SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ l • f z := by
  have openU := isOpen_punctured ρ σ
  rw [← one_mul B]
  refine h.of_norm_le zero_le_one (((continuousOn_weight l).aestronglyMeasurable
    openU.measurableSet).smul (h.locallyL2_of_weight.aestronglyMeasurable openU)) ?_
  filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
  have pos := norm_tagX_pos hz
  rw [one_mul, norm_smul, norm_smul, Real.norm_of_nonneg (zpow_nonneg pos.le _),
    Real.norm_of_nonneg (zpow_nonneg pos.le _)]
  exact mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right_of_le_one₀ pos (hz.1.1.le.trans hρ) le) (norm_nonneg _)

/-- Derivatives off the axis with the weights `‖x‖ ^ (i - q)`. -/
def Weighted (ρ σ : ℝ) (q : ℤ) (p s : ℕ) (B : ℝ) (f : Euclid 6 → H) : Prop :=
  ∃ J : Multiset (Fin 6) → Euclid 6 → H, LocalJet (punctured ρ σ) (tagOrder p s) J ∧ J 0 = f ∧
    ∀ c ∈ tagOrder p s,
      SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ ((orderX c : ℤ) - q) • J c z

namespace Weighted

theorem locallyL2 (h : Weighted ρ σ q p s B f) : LocallyL2 (punctured ρ σ) f := by
  obtain ⟨J, jet, rfl, -⟩ := h
  exact jet.mem 0 (zero_mem_tagOrder p s)

theorem nonneg (h : Weighted ρ σ q p s B f) : 0 ≤ B := by
  obtain ⟨J, -, -, bound⟩ := h
  exact (bound 0 (zero_mem_tagOrder p s)).1

/-- Each derivative with its bound. -/
theorem derivative (h : Weighted ρ σ q p s B f) {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p s) :
    ∃ g, HasWeakDerivative (punctured ρ σ) c f g ∧
      SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ ((orderX c : ℤ) - q) • g z := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact ⟨J c, jet.weak c hc, bound c hc⟩

/-- The bound does not depend on the choice of the derivative. -/
theorem bound_of (h : Weighted ρ σ q p s B f) {c : Multiset (Fin 6)} (hc : c ∈ tagOrder p s)
    (hg : LocallyL2 (punctured ρ σ) g) (weak : HasWeakDerivative (punctured ρ σ) c f g) :
    SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ ((orderX c : ℤ) - q) • g z := by
  have openU := isOpen_punctured ρ σ
  obtain ⟨k, hk, bound⟩ := h.derivative hc
  refine bound.congr ?_
  have := weak.unique openU hg bound.locallyL2_of_weight hk
  filter_upwards [ae_restrict_of_ae this, ae_restrict_mem openU.measurableSet] with z e hz
  rw [e hz]

theorem of_each (hf : LocallyL2 (punctured ρ σ) f)
    (each : ∀ c ∈ tagOrder p s, ∃ g, HasWeakDerivative (punctured ρ σ) c f g ∧
      SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ ((orderX c : ℤ) - q) • g z) :
    Weighted ρ σ q p s B f := by
  classical
  have openU := isOpen_punctured ρ σ
  choose! g weak bound using each
  have loc (c) (hc : c ∈ tagOrder p s) := (bound c hc).locallyL2_of_weight
  refine ⟨fun c => if c = 0 then f else g c, ⟨isLowerSet_tagOrder p s, fun c hc => ?_,
    fun c hc => ?_⟩, ite_eq_left rfl, fun c hc => ?_⟩
  · by_cases h : c = 0
    · simpa only [h, ↓reduceIte] using hf
    · simpa only [h, ↓reduceIte] using loc c hc
  · by_cases h : c = 0
    · simpa only [h, ↓reduceIte] using HasWeakDerivative.refl f
    · simpa only [h, ↓reduceIte] using weak c hc
  · by_cases h : c = 0
    · subst h
      simp only [↓reduceIte]
      refine (bound 0 hc).congr ?_
      have := (HasWeakDerivative.refl f).unique openU hf (loc 0 hc) (weak 0 hc)
      filter_upwards [ae_restrict_of_ae this, ae_restrict_mem openU.measurableSet] with z e hz
      rw [e hz]
    · simpa only [h, ↓reduceIte] using bound c hc

theorem congr (h : Weighted ρ σ q p s B f)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ punctured ρ σ → g z = f z) :
    Weighted ρ σ q p s B g :=
  .of_each (h.locallyL2.congr same) fun c hc => by
    obtain ⟨k, weak, bound⟩ := h.derivative hc
    exact ⟨k, weak.congr_left same, bound⟩

theorem mono {ρ' σ' : ℝ} (h : Weighted ρ σ q p s B f) (hρ : ρ' ≤ ρ) (hσ : σ' ≤ σ) (hp : p' ≤ p)
    (hs : s' ≤ s) (hB : B ≤ B') : Weighted ρ' σ' q p' s' B' f := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  have sub := punctured_mono hρ hσ
  have le := tagOrder_mono hp hs
  exact ⟨J, jet.mono sub (isLowerSet_tagOrder p' s') le, rfl, fun c hc => (bound c (le hc)).mono sub
      hB⟩

/-- A lower order of vanishing. -/
theorem lower (h : Weighted ρ σ q p s B f) (hρ : ρ ≤ 1) (le : q' ≤ q) :
    Weighted ρ σ q' p s B f := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact ⟨J, jet, rfl, fun c hc => (bound c hc).weaken hρ (by omega)⟩

theorem add (h : Weighted ρ σ q p s B f) (h' : Weighted ρ σ q p s B' g) :
    Weighted ρ σ q p s (B + B') fun z => f z + g z := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  obtain ⟨J', jet', rfl, bound'⟩ := h'
  refine ⟨fun c z => J c z + J' c z, jet.add jet', rfl, fun c hc => ?_⟩
  simpa only [smul_add] using (bound c hc).add (bound' c hc)

theorem fibre (h : Weighted ρ σ q p s B f) (K : H →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (hK : ‖K‖ ≤ c) :
    Weighted ρ σ q p s (c * B) fun z => K (f z) := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  refine ⟨fun c z => K (J c z), jet.fibre K, rfl, fun b hb => ?_⟩
  simpa only [map_smul] using (bound b hb).fibre K hc hK

/-- **Multiplication by a field.** If the derivatives of `m` are bounded by `C ‖x‖ ^ (a - i)`, then
`m` raises the order of vanishing by `a`. -/
theorem field (h : Weighted ρ σ q p s B f) {m : Multiset (Fin 6) → Euclid 6 → H →L[ℝ] V} (hC : 0 ≤ C)
    (cont : ∀ c ∈ tagOrder p s, ContinuousOn (m c) (punctured ρ σ))
    (deriv : ∀ i c, i ::ₘ c ∈ tagOrder p s → ∀ z ∈ punctured ρ σ,
      HasDerivAt (fun t : ℝ => m c (z + t • EuclideanSpace.single i (1:ℝ))) (m (i ::ₘ c) z) 0)
    (size : ∀ c ∈ tagOrder p s, ∀ z ∈ punctured ρ σ,
      ‖m c z‖ ≤ C * ‖tagX z‖ ^ (a - (orderX c : ℤ))) :
    Weighted ρ σ (q + a) p s (2 ^ (p + s) * (C * B)) fun z => m 0 z (f z) := by
  have openU := isOpen_punctured ρ σ
  have hB := h.nonneg
  obtain ⟨J, jet, rfl, bound⟩ := h
  refine ⟨LocalJet.leibniz m J, jet.field openU cont deriv, ?_, fun b hb => ?_⟩
  · funext z
    simp only [LocalJet.leibniz, Multiset.antidiagonal_zero, Multiset.map_singleton,
      Multiset.sum_singleton]
  have term (r) (hr : r ∈ b.antidiagonal) : SquareBound (punctured ρ σ) (C * B) fun z =>
      ‖tagX z‖ ^ ((orderX b : ℤ) - (q + a)) • m r.1 z (J r.2 z) := by
    have eq := Multiset.mem_antidiagonal.mp hr
    have h₁ : r.1 ∈ tagOrder p s :=
      isLowerSet_tagOrder p s (eq ▸ Multiset.le_add_right _ _) hb
    have h₂ : r.2 ∈ tagOrder p s := isLowerSet_tagOrder p s (eq ▸ Multiset.le_add_left _ _) hb
    have hx : (orderX b : ℤ) = orderX r.1 + orderX r.2 := by rw [← eq, orderX_add]; push_cast; rfl
    refine (bound r.2 h₂).of_norm_le hC (((continuousOn_weight _).aestronglyMeasurable
      openU.measurableSet).smul (((jet.mem _ h₂).field openU (cont _ h₁)).aestronglyMeasurable
        openU)) ?_
    filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
    have pos := norm_tagX_pos hz
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (zpow_nonneg pos.le _),
      Real.norm_of_nonneg (zpow_nonneg pos.le _)]
    calc _ ≤ ‖tagX z‖ ^ ((orderX b : ℤ) - (q + a)) *
          (C * ‖tagX z‖ ^ (a - (orderX r.1 : ℤ)) * ‖J r.2 z‖) :=
          mul_le_mul_of_nonneg_left ((m r.1 z).le_of_opNorm_le (size _ h₁ z hz) _)
            (zpow_nonneg pos.le _)
      _ = C * ((‖tagX z‖ ^ ((orderX b : ℤ) - (q + a)) * ‖tagX z‖ ^ (a - (orderX r.1 : ℤ))) *
            ‖J r.2 z‖) := by ring
      _ = _ := by
          rw [← zpow_add₀ pos.ne', hx]
          congr 3
          ring
  have total := SquareBound.multisetSum b.antidiagonal term
  rw [Multiset.map_const', Multiset.sum_replicate, Multiset.card_antidiagonal, nsmul_eq_mul]
    at total
  have card : b.card ≤ p + s := by
    rw [← orderX_add_orderY]
    exact add_le_add hb.1 hb.2
  have value : (fun z => ‖tagX z‖ ^ ((orderX b : ℤ) - (q + a)) • LocalJet.leibniz m J b z) =
      fun z => (b.antidiagonal.map fun r =>
        ‖tagX z‖ ^ ((orderX b : ℤ) - (q + a)) • m r.1 z (J r.2 z)).sum := by
    funext z
    rw [LocalJet.leibniz, Multiset.smul_sum, Multiset.map_map]
    rfl
  rw [value]
  refine total.mono subset_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC hB))
  push_cast
  exact pow_le_pow_right₀ (by norm_num) card

/-- A derivative in the first tag lowers the order of vanishing by one. -/
theorem shift (h : Weighted ρ σ q (p + 1) s B f) {i : Fin 3} (hg : LocallyL2 (punctured ρ σ) g)
    (weak : HasWeakDerivative (punctured ρ σ) {letterX i} f g) : Weighted ρ σ (q - 1) p s B g := by
  refine .of_each hg fun c hc => ?_
  have mem : letterX i ::ₘ c ∈ tagOrder (p + 1) s := by
    refine ⟨?_, ?_⟩
    · rw [orderX_cons_letterX]; exact Nat.succ_le_succ hc.1
    · rw [orderY_cons_letterX]; exact hc.2
  obtain ⟨k, hk, bound⟩ := h.derivative mem
  refine ⟨k, weak.rest hk, ?_⟩
  rwa [orderX_cons_letterX, show ((orderX c + 1 : ℕ) : ℤ) - q = (orderX c : ℤ) - (q - 1) by
    push_cast; ring] at bound

/-- The gradient in the first tag. -/
theorem gradient (h : Weighted ρ σ q (p + 1) s B f) (i : Fin 3) :
    ∃ g, HasWeakDerivative (punctured ρ σ) {letterX i} f g ∧ Weighted ρ σ (q - 1) p s B g := by
  obtain ⟨g, weak, bound⟩ := h.derivative (c := {letterX i}) (by
    rw [← Multiset.cons_zero]
    refine ⟨?_, ?_⟩
    · rw [orderX_cons_letterX]; exact Nat.succ_le_succ (Nat.zero_le _)
    · rw [orderY_cons_letterX]; exact Nat.zero_le _)
  exact ⟨g, weak, h.shift bound.locallyL2_of_weight weak⟩

/-- A function whose derivatives in the first tag have order of vanishing `q - 1`. -/
theorem integrate (h : Weighted ρ σ q 0 s B f)
    (grad : ∀ i : Fin 3, ∃ g, HasWeakDerivative (punctured ρ σ) {letterX i} f g ∧
      Weighted ρ σ (q - 1) p s B g) : Weighted ρ σ q (p + 1) s B f := by
  refine .of_each h.locallyL2 fun c hc => ?_
  by_cases hx : orderX c = 0
  · exact h.derivative ⟨hx.le, hc.2⟩
  obtain ⟨i, b, rfl⟩ := exists_letterX hx
  obtain ⟨g, weak, hg⟩ := grad i
  have mem : b ∈ tagOrder p s := by
    refine ⟨?_, ?_⟩
    · have := hc.1; rw [orderX_cons_letterX] at this; exact Nat.le_of_succ_le_succ this
    · have := hc.2; rwa [orderY_cons_letterX] at this
  obtain ⟨k, hk, bound⟩ := hg.derivative mem
  refine ⟨k, weak.first hk, ?_⟩
  rwa [orderX_cons_letterX, show ((orderX b + 1 : ℕ) : ℤ) - q = (orderX b : ℤ) - (q - 1) by
    push_cast; ring]

end Weighted

end ThermalCrystals.Ground.LiftRegularity
