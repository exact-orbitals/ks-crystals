module

public import ThermalCrystals.Ground.WeightedFields
public import ThermalCrystals.Ground.PuncturedDerivative
public import ThermalCrystals.Ground.SecondTagDrift

/-!
# Functions with bounded derivatives on a region

`JetBound U S B f` says that `f` has weak derivatives in `U` for the multisets of coordinates in
`S`, with `L²` norms at most `B`. The derivatives of a function in the weighted class `Weighted ρ
σ q p s` of order at most `q` in the first electron are square integrable, and they are
derivatives on the full ball.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The derivatives of `f` along the multisets in `S` have norms at most `B` in `L²(U)`. -/
def JetBound (U : Set (Euclid n)) (S : Set (Multiset (Fin n))) (B : ℝ) (f : Euclid n → H) : Prop :=
  ∃ J : Multiset (Fin n) → Euclid n → H, LocalJet U S J ∧ J 0 = f ∧ ∀ c ∈ S, SquareBound U B (J c)

namespace JetBound

variable {U U' : Set (Euclid n)} {S S' : Set (Multiset (Fin n))} {B B' : ℝ} {f g : Euclid n → H}

theorem mono (h : JetBound U S B f) (sub : U' ⊆ U) (lower : IsLowerSet S') (le : S' ⊆ S)
    (hB : B ≤ B') : JetBound U' S' B' f := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact ⟨J, jet.mono sub lower le, rfl, fun c hc => (bound c (le hc)).mono sub hB⟩

theorem fibre (h : JetBound U S B f) (K : H →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (hK : ‖K‖ ≤ c) :
    JetBound U S (c * B) fun z => K (f z) := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact ⟨fun c z => K (J c z), jet.fibre K, rfl, fun b hb => (bound b hb).fibre K hc hK⟩

theorem add (h : JetBound U S B f) (h' : JetBound U S B' g) :
    JetBound U S (B + B') fun z => f z + g z := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  obtain ⟨J', jet', rfl, bound'⟩ := h'
  exact ⟨fun c z => J c z + J' c z, jet.add jet', rfl, fun c hc => (bound c hc).add (bound' c hc)⟩

theorem derivative (h : JetBound U S B f) {c : Multiset (Fin n)} (hc : c ∈ S) :
    ∃ g, HasWeakDerivative U c f g ∧ SquareBound U B g := by
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact ⟨J c, jet.weak c hc, bound c hc⟩

theorem locallyL2 (h : JetBound U S B f) (zero : (0 : Multiset (Fin n)) ∈ S) : LocallyL2 U f := by
  obtain ⟨J, jet, rfl, -⟩ := h
  exact jet.mem 0 zero

theorem of_each (openU : IsOpen U) (lower : IsLowerSet S) (hf : LocallyL2 U f)
    (each : ∀ c ∈ S, ∃ g, HasWeakDerivative U c f g ∧ SquareBound U B g) : JetBound U S B f := by
  classical
  have mU := openU.measurableSet
  choose! g weak bound using each
  have loc (c) (hc : c ∈ S) := (bound c hc).locallyL2 mU
  refine ⟨fun c => if c = 0 then f else g c, ⟨lower, fun c hc => ?_, fun c hc => ?_⟩,
    ite_eq_left rfl, fun c hc => ?_⟩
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
      filter_upwards [ae_restrict_of_ae this, ae_restrict_mem mU] with z e hz
      rw [e hz]
    · simpa only [h, ↓reduceIte] using bound c hc

theorem congr (h : JetBound U S B f) (zero : (0 : Multiset (Fin n)) ∈ S) (openU : IsOpen U)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → g z = f z) : JetBound U S B g := by
  have loc := h.locallyL2 zero
  obtain ⟨J, jet, rfl, bound⟩ := h
  exact .of_each openU jet.lower (loc.congr same) fun c hc =>
    ⟨J c, (jet.weak c hc).congr_left same, bound c hc⟩

end JetBound

/-! ## Weighted classes -/

section Weighted

variable {ρ σ B : ℝ} {q : ℤ} {p p' s : ℕ} {f : Euclid 6 → H}

/-- Bounds away from the axis are bounds on the ball. -/
theorem SquareBound.of_punctured (h : SquareBound (punctured ρ σ) B f) :
    SquareBound (tagBall ρ σ) B f := by
  have same : (volume : Measure (Euclid 6)).restrict (tagBall ρ σ) =
      volume.restrict (punctured ρ σ) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [ae_ne_zero tagX_ne_zero] with z hz
    exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩
  exact ⟨h.1, same ▸ h.2⟩

/-- The derivatives of order at most the order of vanishing are derivatives on the ball. -/
theorem Weighted.jetBound (h : Weighted ρ σ q p s B f) (hρ : ρ ≤ 1) (hp : p' ≤ p)
    (hq : (p' : ℤ) ≤ q) :
    JetBound (tagBall ρ σ) (tagOrder p' s) B f := by
  have openU := isOpen_tagBall ρ σ
  obtain ⟨J, jet, rfl, bound⟩ := h
  have le : tagOrder p' s ⊆ tagOrder p s := tagOrder_mono hp le_rfl
  have flat (c) (hc : c ∈ tagOrder p' s) : SquareBound (tagBall ρ σ) B (J c) := by
    have := (bound c (le hc)).weaken hρ (l := 0) (by have := hc.1; omega)
    simp only [zpow_zero, one_smul] at this
    exact this.of_punctured
  exact ⟨J, .of_punctured openU tagX tagX_ne_zero
    (jet.mono subset_rfl (isLowerSet_tagOrder p' s) le)
    (fun c hc => (flat c hc).locallyL2 openU.measurableSet) inv_tagX_memLp, rfl, flat⟩

/-- One more order in the position of the first electron, on a region. -/
theorem JetBound.grow {U : Set (Euclid 6)} (h : JetBound U (tagOrder p s) B f) (openU : IsOpen U)
    (top : ∀ c, orderX c = p + 1 → orderY c ≤ s → ∃ g, HasWeakDerivative U c f g ∧
      SquareBound U B g) : JetBound U (tagOrder (p + 1) s) B f := by
  refine .of_each openU (isLowerSet_tagOrder _ _) (h.locallyL2 (zero_mem_tagOrder _ _)) fun c hc =>
      ?_
  by_cases hx : orderX c = p + 1
  · exact top c hx hc.2
  · exact h.derivative ⟨by have := hc.1; omega, hc.2⟩

/-- One more order in the position of the first electron. -/
theorem Weighted.grow (h : Weighted ρ σ q p s B f)
    (top : ∀ c, orderX c = p + 1 → orderY c ≤ s → ∃ g, HasWeakDerivative (punctured ρ σ) c f g ∧
      SquareBound (punctured ρ σ) B fun z => ‖tagX z‖ ^ ((orderX c : ℤ) - q) • g z) :
    Weighted ρ σ q (p + 1) s B f := by
  refine .of_each h.locallyL2 fun c hc => ?_
  by_cases hx : orderX c = p + 1
  · exact top c hx hc.2
  · exact h.derivative ⟨by have := hc.1; omega, hc.2⟩

end Weighted

end ThermalCrystals.Ground.LiftRegularity
