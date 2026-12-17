import ThermalCrystals.Ground.TwoHoleTailPhysicalDoubleRow
import ThermalCrystals.Ground.TwoHoleTailMaskedDriftGraph

/-! The three signed sources in the twice-shifted row. Each has its
own spectator action and a single constant-form action on the same
energy graph. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

local notation "μ" => (volume : Measure Phys)

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} {U : Set Phys}

/-- The two actions are retained separately for the angular estimate.
The constant form uses the entire word exactly once. -/
def PhysicalSourceRead (C : ConormalChartColumns E N) (G : ConormalChartForm F U)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ) (word : List ConormalGenerator)
    (L D : ProductChartGraph 3 F H →L⋆[ℂ] ℂ) : Prop :=
  (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → p.1 x = 0) →
    L p = ((ySources word).map (fun s => C.graphTerm G Z s p)).sum) ∧
  (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x ∉ U → p.1 x = 0) →
    D p = ∫ x : Phys, B (p.1 x) (C.column word x))

theorem physical_source_pair (C : ConormalChartColumns E N) {R : ℝ} (ho : IsOpen U)
    (ball : ∀ x ∈ U, ‖x‖ ≤ R) (G Glit : ConormalChartForm F U)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (J : F →L[ℂ] F)
    (agree : ∀ f y b, Glit.val y (J (J f)) b = (G.addConstant ho B).val y (J (J f)) b)
    (Z : ℝ) (word : List ConormalGenerator) (legal : word.length < N) :
    ∃ L D : ProductChartGraph 3 F H →L⋆[ℂ] ℂ, PhysicalSourceRead C G B Z word L D ∧
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U → ∀ f,
        ((ySources word).map (fun s => C.term Glit Z s φ (J (J f)))).sum =
          (L+D) (realChartTensor E hs hc (J (J f))) := by
  obtain ⟨L, kernel, tensor⟩ := ySource_graph C ho ball G Z word legal
  obtain ⟨D, _, drift, split⟩ := masked_ySource_graph C C ho ball G G Glit 0 B J agree Z word legal
  refine ⟨L, D, ⟨kernel, drift⟩, ?_⟩
  intro φ hs hc hu f
  have paired := split φ hs hc hu f
  rw [C.terms_addConstant G ho 0 Z word φ (J (J f)), add_assoc] at paired
  rw [add_apply, tensor φ hs hc hu (J (J f))]
  exact add_left_cancel paired

/-- This is the row shape for angular_energy_word_step.
Use the j-kernel on Ci, the i-kernel on Cj and the cropped two-step
kernel on C. The negative sign applies to both terms of the last pair. -/
theorem physical_double_source_row (inj : Function.Injective E) (C : ConormalChartColumns E N)
    {R : ℝ} (ho : IsOpen U) (ball : ∀ x ∈ U, ‖x‖ ≤ R) (Z c d : ℝ)
    (F₀ : ConormalChartForm F U) (A : F →L⋆[ℂ] F →L[ℂ] ℂ) (J : F →L[ℂ] F)
    (S S' T T' : F →L[ℂ] F) (L M : H →L[ℂ] H)
    (hS : ∀ w, E (S w) = L (E w)) (hT : ∀ w, E (T w) = M (E w))
    (adjS : ∀ a w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ)
    (adjT : ∀ a w, ⟪E a, E (T w)⟫_ℂ = ⟪E (T' a), E w⟫_ℂ)
    (word : List ConormalGenerator) (legal : word.length < N)
    (Gi Gj Ghat : ConormalChartForm F U) (Bi Bj Bij : F →L⋆[ℂ] F →L[ℂ] ℂ) :
    let Fm := F₀.addConstant ho A
    let Hi := yQuotientChartForm ho Fm c S S'
    let Hj := yQuotientChartForm ho Fm d T T'
    let Hij := yQuotientChartForm ho Hi d T T'
    let Ci := C.quotient c S L hS
    let Cj := C.quotient d T M hT
    let Cij := Ci.quotient d T M hT
    (∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      let a := J (J f)
      let src := tagFormRow E Z Fm.val (C.column []) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0) →
    (∀ f y b, Hi.val y (J (J f)) b = (Gi.addConstant ho Bi).val y (J (J f)) b) →
    (∀ f y b, Hj.val y (J (J f)) b = (Gj.addConstant ho Bj).val y (J (J f)) b) →
    (∀ f y b, Hij.val y (J (J f)) b = (Ghat.addConstant ho Bij).val y (J (J f)) b) →
    ∃ Lj Dj Li Di Lij Dij : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      PhysicalSourceRead Ci Gj Bj Z word Lj Dj ∧
      PhysicalSourceRead Cj Gi Bi Z word Li Di ∧
      PhysicalSourceRead C Ghat Bij Z word Lij Dij ∧
      ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ ⊆ U → ∀ f,
        tagFormRow E Z Fm.val (Cij.column word) φ (J (J f)) =
          ((conormalWordSources word).map (fun s => Cij.term F₀ Z s φ (J (J f)))).sum +
          ((Lj+Dj) + (Li+Di) - (Lij+Dij)) (realChartTensor E hs hc (J (J f))) := by
  intro Fm Hi Hj Hij Ci Cj Cij zero ai aj aij
  obtain ⟨Lj, Dj, rj, tj⟩ := physical_source_pair Ci ho ball Gj Hj Bj J aj Z word legal
  obtain ⟨Li, Di, ri, ti⟩ := physical_source_pair Cj ho ball Gi Hi Bi J ai Z word legal
  obtain ⟨Lij, Dij, rij, tij⟩ := physical_source_pair C ho ball Ghat Hij Bij J aij Z word legal
  refine ⟨Lj, Dj, Li, Di, Lij, Dij, rj, ri, rij, ?_⟩
  intro φ hs hc hu f
  have pos := lt_of_le_of_lt (Nat.zero_le _) legal
  refine (physical_double_quotient_row inj C ho ball Z c d Fm S S' T T' L M hS hT adjS adjT
    pos word legal.le (J (J f)) (zero f) φ hs hc hu).trans ?_
  change ((conormalWordSources word).map (fun s =>
      Cij.term (F₀.addConstant ho A) Z s φ (J (J f)))).sum +
    ((ySources word).map (fun s => Ci.term Hj Z s φ (J (J f)))).sum +
    (((ySources word).map (fun s => Cj.term Hi Z s φ (J (J f)))).sum -
      ((ySources word).map (fun s => C.term Hij Z s φ (J (J f)))).sum) = _
  rw [Cij.terms_addConstant F₀ ho A Z word φ (J (J f)), tj φ hs hc hu f,
    ti φ hs hc hu f, tij φ hs hc hu f]
  simp only [add_apply, sub_apply]
  abel

end ThermalCrystals.Ground.ColumnEngine
