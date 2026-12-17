import ThermalCrystals.Ground.TwoHoleTailPhysicalSourceValue

/-! Select the same correction for the equation on every legal
word and its later admissible mass estimate. No rank bound enters
the selection. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

open ConormalChartColumns

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ}

/-- Keep the three pairs of readouts tied to the chosen correction.
The two positive pairs use Ci and Cj. Only the subtracted pair uses Cr. -/
def PhysicalCorrectionRead {U : Set Phys} (Cr Ci Cj : ConormalChartColumns E N)
    (Gi Gj Ghat : ConormalChartForm F U) (Bi Bj Bij : F →L⋆[ℂ] F →L[ℂ] ℂ)
    (Z : ℝ) (w : List ConormalGenerator) (corr : ProductChartGraph 3 F H →L⋆[ℂ] ℂ) : Prop :=
  ∃ Lj Dj Li Di Lij Dij : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
    PhysicalSourceRead Ci Gj Bj Z w Lj Dj ∧ PhysicalSourceRead Cj Gi Bi Z w Li Di ∧
    PhysicalSourceRead Cr Ghat Bij Z w Lij Dij ∧ corr = Dj + (Li+Di) - (Lij+Dij)

/-- The first two conclusions are exactly the action arguments of
physical_double_y_data. The last conclusion pays that same action
via physical_double_charge when the wider bounds are available. -/
theorem physical_double_actions (inj : Function.Injective E) (Cr : ConormalChartColumns E N)
    (top : ℕ) (U : ℕ → Set Phys) (ho : ∀ j, IsOpen (U j))
    {r : ℝ} (ball : ∀ j ≤ top, ∀ x ∈ U j, ‖x‖ ≤ r) (Z c d : ℝ)
    (F₀ : ∀ j, ConormalChartForm F (U j)) (A : ℕ → F →L⋆[ℂ] F →L[ℂ] ℂ)
    (J : ℕ → F →L[ℂ] F) (S S' T T' : F →L[ℂ] F) (L M : H →L[ℂ] H)
    (hS : ∀ w, E (S w) = L (E w)) (hT : ∀ w, E (T w) = M (E w))
    (adjS : ∀ a w, ⟪E a, E (S w)⟫_ℂ = ⟪E (S' a), E w⟫_ℂ)
    (adjT : ∀ a w, ⟪E a, E (T w)⟫_ℂ = ⟪E (T' a), E w⟫_ℂ)
    (Gi Gj Ghat : ∀ j, ConormalChartForm F (U j)) (Bi Bj Bij : F →L⋆[ℂ] F →L[ℂ] ℂ) :
    let Fm := fun j => (F₀ j).addConstant (ho j) (A j)
    let Hi := fun j => yQuotientChartForm (ho j) (Fm j) c S S'
    let Hj := fun j => yQuotientChartForm (ho j) (Fm j) d T T'
    let Hij := fun j => yQuotientChartForm (ho j) (Hi j) d T T'
    let Ci := Cr.quotient c S L hS
    let Cj := Cr.quotient d T M hT
    let Cij := Ci.quotient d T M hT
    (∀ j ≤ top, ∀ f (ψ : Phys → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U j →
      let a := J j (J j f)
      let src := tagFormRow E Z (Fm j).val (Cr.column []) ψ
      src a = 0 ∧ src (S' a) = 0 ∧ src (T' a) = 0 ∧ src (S' (T' a)) = 0) →
    (∀ j ≤ top, ∀ f y v, (Hi j).val y (J j (J j f)) v =
      ((Gi j).addConstant (ho j) Bi).val y (J j (J j f)) v) →
    (∀ j ≤ top, ∀ f y v, (Hj j).val y (J j (J j f)) v =
      ((Gj j).addConstant (ho j) Bj).val y (J j (J j f)) v) →
    (∀ j ≤ top, ∀ f y v, (Hij j).val y (J j (J j f)) v =
      ((Ghat j).addConstant (ho j) Bij).val y (J j (J j f)) v) →
    ∃ corr : ℕ → List ConormalGenerator → (ProductChartGraph 3 F H →L⋆[ℂ] ℂ),
      (∀ j ≤ top, ∀ w, PhysicalValueAction (U j) (corr j w)) ∧
      (∀ j ≤ top, ∀ w : List ConormalGenerator, w.length < N →
        ∀ (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
          tsupport φ ⊆ U j → ∀ f,
          tagFormRow E Z (Fm j).val (Cij.column w) φ (J j (J j f)) =
            ((conormalWordSources w).map (fun q => Cij.term (F₀ j) Z q φ (J j (J j f)))).sum +
            ((ySources w).map (fun q => Ci.term (Gj j) Z q φ (J j (J j f)))).sum +
            corr j w (realChartTensor E hs hc (J j (J j f)))) ∧
      ∀ j ≤ top, ∀ w : List ConormalGenerator, w.length < N →
        PhysicalCorrectionRead Cr Ci Cj (Gi j) (Gj j) (Ghat j) Bi Bj Bij Z w (corr j w) := by
  classical
  intro Fm Hi Hj Hij Ci Cj Cij zero ai aj aij
  have pick (j : ℕ) (hj : j ≤ top) (w : List ConormalGenerator) (hw : w.length < N) :=
    physical_double_source_row inj Cr (ho j) (ball j hj) Z c d (F₀ j) (A j) (J j)
      S S' T T' L M hS hT adjS adjT w hw (Gi j) (Gj j) (Ghat j) Bi Bj Bij
      (zero j hj) (ai j hj) (aj j hj) (aij j hj)
  choose Lj Dj Li Di Lij Dij rj ri rij row using pick
  let charged := fun j hj w hw =>
    Dj j hj w hw + (Li j hj w hw + Di j hj w hw) - (Lij j hj w hw + Dij j hj w hw)
  let corr := fun (j : ℕ) (w : List ConormalGenerator) =>
    if h : j ≤ top ∧ w.length < N then charged j h.1 w h.2 else 0
  have same (j : ℕ) (hj : j ≤ top) (w : List ConormalGenerator) (hw : w.length < N) :
      corr j w = charged j hj w hw := by
    unfold corr
    rw [dif_pos (And.intro hj hw)]
  have split (j : ℕ) (hj : j ≤ top) (w : List ConormalGenerator) (hw : w.length < N) :=
    physical_source_correction (rj j hj w hw) (ri j hj w hw) (rij j hj w hw)
      (ho j) (ball j hj) hw
  refine ⟨corr, ?_, ?_, ?_⟩
  · intro j hj w
    by_cases hw : w.length < N
    · rw [same j hj w hw]
      exact (split j hj w hw).1
    · have none : corr j w = 0 := by
        unfold corr
        rw [dif_neg (show ¬(j ≤ top ∧ w.length < N) from fun h => hw h.2)]
      rw [none]
      intro p q _ _
      simp
  · intro j hj w hw φ hs hc hu f
    rw [same j hj w hw, row j hj w hw φ hs hc hu f,
      (split j hj w hw).2 φ hs hc hu (J j (J j f)), ← add_assoc]
  · intro j hj w hw
    exact ⟨_, _, _, _, _, _, rj j hj w hw, ri j hj w hw, rij j hj w hw, same j hj w hw⟩

end ThermalCrystals.Ground.ColumnEngine
