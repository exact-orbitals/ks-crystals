import ThermalCrystals.Ground.LiftSecondTagVaryingForm
import ThermalCrystals.Ground.LiftWeightedIMS

/-! # Finite receiver differences of the varying zeroth form -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace Topology

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option synthInstance.maxHeartbeats 120000 in
/-- The true finite coefficient difference in the receiver direction. -/
def receiverMatrixDifference (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (e : Space n) (h : ℝ) : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)) :=
  h⁻¹ • (Lp.compMeasurePreserving (fun y => y + h • e)
    (measurePreserving_add_right volume (h • e)) B - B)

omit [CompleteSpace F] in
set_option synthInstance.maxHeartbeats 120000 in
/-- The representative is the standard forward quotient even when the base
field is only specified almost everywhere. -/
theorem receiverMatrixDifference_ae (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (e : Space n) (h : ℝ) :
    ⇑(receiverMatrixDifference B e h) =ᵐ[volume] fun y => h⁻¹ • (B (y + h • e) - B y) := by
  let L := Lp.compMeasurePreserving (fun y : Space n => y + h • e)
    (measurePreserving_add_right volume (h • e)) B
  filter_upwards [Lp.coeFn_smul h⁻¹ (L - B), Lp.coeFn_sub L B,
    Lp.coeFn_compMeasurePreserving B (measurePreserving_add_right volume (h • e))] with y h1 h2 h3
  change (h⁻¹ • (L - B) : Lp (F →L[ℝ] F) ∞ _) y = _
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Function.comp_apply]

omit [CompleteSpace F] in
private theorem receiver_difference_ae (e : Space n) (h : ℝ) (u : Column n F) :
    ⇑(difference e h u) =ᵐ[volume] fun y => h⁻¹ • (u (y + h • e) - u y) := by
  let L := translate (h • e) u
  filter_upwards [Lp.coeFn_smul h⁻¹ (L - u), Lp.coeFn_sub L u, translate_ae (h • e) u] with y h1 h2 h3
  change (h⁻¹ • (L - u) : Column n F) y = _
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3]

/-- Discrete Leibniz with the original form at `y` on the new row. The
coefficient difference multiplies the **translated old row**. -/
theorem receiver_formAction_difference (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (e : Space n) (h : ℝ) (u : Column n F) :
    difference e h (secondTagFormAction B u) =
      secondTagFormAction B (difference e h u) +
        secondTagFormAction (receiverMatrixDifference B e h) (translate (h • e) u) := by
  let b := secondTagFormAction B u
  let t := translate (h • e) u
  let f := secondTagFormAction B (difference e h u)
  let g := secondTagFormAction (receiverMatrixDifference B e h) t
  have trans := (measurePreserving_add_right (volume : Measure (Space n)) (h • e)).quasiMeasurePreserving.ae_eq_comp
    (secondTagFormAction_ae B u)
  change difference e h b = f + g
  apply Lp.ext
  filter_upwards [receiver_difference_ae e h b, secondTagFormAction_ae B u, trans,
    secondTagFormAction_ae B (difference e h u), receiver_difference_ae e h u, Lp.coeFn_add f g,
    secondTagFormAction_ae (receiverMatrixDifference B e h) t, receiverMatrixDifference_ae B e h,
    translate_ae (h • e) u] with y d b0 b1 f0 d0 sum g0 gd tu
  change b (y + h • e) = B (y + h • e) (u (y + h • e)) at b1
  change f y = B y (difference e h u y) at f0
  change g y = receiverMatrixDifference B e h y (t y) at g0
  rw [d, b0, b1, sum, Pi.add_apply, f0, d0, g0, gd, tu]
  simp only [map_smul, map_sub, smul_apply, sub_apply, ← smul_add]
  abel_nf

/-- Transfer the signed backward receiver difference to the varying form.
The coefficient commutator is a source on the old row only. -/
theorem receiver_varyingPair_difference (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure (Space n)))
    (e : Space n) (h : ℝ) (w θ : energyGraph n I) :
    secondTagVaryingPair I B (energyDifference I e h w) θ =
      -secondTagVaryingPair I B w (energyDifference I e (-h) θ) -
      inner ℝ (secondTagFormAction (receiverMatrixDifference B e h)
        (translate (h • e) (energyTransverse I w))) (energyTransverse I θ) := by
  simp only [secondTagVaryingPair, energyDifference_transverse, energyDifference_gradient,
    difference_adjoint e h, Finset.sum_neg_distrib]
  have e₀ := congrArg (fun z : Column n F => inner ℝ z (energyTransverse I θ))
    (receiver_formAction_difference B e h (energyTransverse I w))
  rw [difference_adjoint e h, inner_add_left] at e₀
  linarith only [e₀]

end ThermalCrystals.Ground.LiftRegularity
