import ThermalCrystals.Ground.ColdOrderedYRadial
import ThermalCrystals.Ground.ColdOrderedRadialRows
import ThermalCrystals.Ground.LiftPrincipalSecondTag

/-! # Ordered radial rows of the localized source

The observation and the estimate use the same kinetic witnesses. The
transverse map stays arbitrary until the physical source is chosen.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ}
variable {p : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace Q] in
/-- Evaluate the bounded radial contribution at the graph state. -/
theorem rootPrincipalValue (P : Q →L[ℝ] H) (ζ C : ℝ) (u : energyGraph 3 P) :
    principalSecondTag P ζ C u = (C + ζ^2/2) • energyValue P u -
      ∑ t : Fin 3, secondTagDriftMap ζ t [] (energyGradient P t u) := by
  simp only [principalSecondTag, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply]

/-- The same witness supplies the value and gradient reads and pays for
the rows. Enlarge only the cost to cover all three letters. -/
private theorem uniformLetterRows {G Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {val grad : G → Prop} {y : G → Column n Z} {x : Column n Z}
    (cost : Fin 3 → List (Fin n) → ℝ) (k : Fin 3)
    (data : ∃ g, val g ∧ grad g ∧ TopZeroHasRows p (y g) (cost k))
    (identify : ∀ g, val g → grad g → x = y g) :
    TopZeroHasRows p x (fun v => ⨆ j, cost j v) := by
  obtain ⟨g, hv, hd, rows⟩ := data
  refine (TopZeroHasRows.of_eq (identify g hv hd) rows).mono_cost ?_
  exact fun v _ => le_ciSup (Set.finite_range (fun j => cost j v)).bddAbove k

section Radial

variable (J B : H →L[ℝ] H) (χ ξ : Cutoff n) (η : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H} {D : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    (P : Q →L[ℝ] Column n H) (u : energyGraph 3 P) (du : Fin 3 → energyGraph 3 P)
    (read : ∀ v : List (Fin 3), v.length ≤ 2 →
      (B.compLpL 2 (volume : Measure Phys)).compLpL 2 (volume : Measure (Space n))
        (SliceTransport.inXOrder (maskedReceiver J ξ η (receiverRow P u du v))) = m1_box ξ η (U [] v))

include flat jet cap read

/-- A bounded multiplier on the measured first rows pays for the root drift. -/
theorem rootSourceRadialRows (first : ∀ t, energyValue P (du t) = energyGradient P t u)
    (ζ : ℝ) :
    TopZeroHasRows p (cutColumn χ ((B.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
      (sourceOrder (cutColumn η ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
        (∑ t : Fin 3, secondTagDriftMap ζ t [] (energyGradient P t u)))))))
      (orderedCutCost p χ (rootRadialCost ξ η ζ D)) :=
  TopZeroHasRows.of_eq (p := p) (H := Column 3 H)
    (orderedRootRadial J B χ ξ η flat (U := U) P u du read first ζ)
    (orderedRootRadialRows (p := p) χ ξ η ζ jet cap)

/-- The same kinetic witnesses identify the letter drift and bound its rows.
Only the final bound is enlarged to cover all three letters. -/
theorem letterSourceRadialRows (ζ : ℝ) (k : Fin 3) :
    TopZeroHasRows p (cutColumn χ ((B.compLpL 2 (volume : Measure Phys)).compLpL 2 volume
      (sourceOrder (cutColumn η ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
        (∑ t : Fin 3, m1DriftStep P ζ t k (du t)))))))
      (fun v => ⨆ j : Fin 3, orderedCutCost p χ (pairDriftCost ξ η ζ D j) v) :=
  uniformLetterRows (n := n) (p := p) (Z := Column 3 H)
    (fun j => orderedCutCost p χ (pairDriftCost ξ η ζ D j)) k
    (orderedLetterRadialRows (p := p) χ ξ η ζ k jet cap)
    (orderedLetterRadial J B χ ξ η flat (U := U) P u du read ζ k)

end Radial

end ThermalCrystals.Ground.ColdGain
