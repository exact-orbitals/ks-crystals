import ThermalCrystals.Ground.TheoremJBSourceCont
import ThermalCrystals.Ground.TheoremJTestedEquationStatements

/-!
# Theorem J (R-inst-B): the tested first-tag source through the lifted source

* `GroundCell.firstTagSymbol_eq_of_mem`: on configurations whose spectators keep reduced distance
  at least `32δ/l` from both centres, the cut first-tag symbols at exterior scales `δ₁, δ₂ ≤ 16δ`
  agree, for any two Green representatives.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **On the support of an admissible test the first-tag symbols agree.** -/
theorem firstTagSymbol_eq_of_mem (hN : 2 ≤ M.q * l ^ 3)
    (g g' : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {a : ℝ}
    (hsep : ChartSeparated M c a) {δ δ₁ δ₂ : ℝ} (hδ : 0 < δ) (h₁ : δ₁ ≤ 16 * δ)
    (h₂ : δ₂ ≤ 16 * δ) {x : Phys} (y : Phys) (hx0 : x ≠ 0) (hxa : ‖x‖ < a)
    (hxr : x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)))
    (hθ : ‖greenProjection (Λ.supercell l hl) x‖ < 2 * (16 * δ / (l : ℝ)))
    (hpx : cellPoint (Λ.supercell l hl) (R - c + y - x) ≠ 0)
    (hp0 : cellPoint (Λ.supercell l hl) (R - c) ≠ 0)
    (hpy : cellPoint (Λ.supercell l hl) (R - c + y - 0) ≠ 0)
    {p : ColumnIndex' (M.q * l ^ 3 - 2)}
    (hp : p ∈ twoHoleSupport (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
      (16 * δ / (l : ℝ)) (M.q * l ^ 3 - 2)) :
    E.firstTagSymbol hN g c R δ₁ x y p = E.firstTagSymbol hN g' c R δ₂ x y p := by
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have d₁ : δ₁ / (l : ℝ) ≤ 16 * δ / l := div_le_div_of_nonneg_right h₁ hl0.le
  have d₂ : δ₂ / (l : ℝ) ≤ 16 * δ / l := div_le_div_of_nonneg_right h₂ hl0.le
  have hpos : 0 < 16 * δ / (l : ℝ) := by positivity
  have m₁ : p ∈ twoHoleSupport (cellPoint S c) (cellPoint S R) (δ₁ / (l : ℝ)) (M.q * l ^ 3 - 2) :=
    fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  have m₂ : p ∈ twoHoleSupport (cellPoint S c) (cellPoint S R) (δ₂ / (l : ℝ)) (M.q * l ^ 3 - 2) :=
    fun i => ⟨by linarith [(hp i).1], by linarith [(hp i).2]⟩
  unfold firstTagSymbol
  rw [indicator_of_mem m₁, indicator_of_mem m₂]
  refine E.twoHoleFirstTagIncrement_changeGreen hN g g' c R y hx0 hxr p.2.2.2 (fun i h => ?_)
    (fun i h => ?_) ?_ hpx hp0 hpy
  · have hd := (hp i).1
    rw [sub_eq_zero] at h
    rw [h, dist_eq_norm, sub_add_cancel_left, norm_neg] at hd
    linarith
  · have hd := (hp i).1
    rw [sub_eq_zero] at h
    rw [h, dist_self] at hd
    linarith
  · have hz : cellPoint S c + greenProjection S x = greenProjection S (c + x) :=
      (cellPoint_add_phys S c x).symm
    rw [hz]
    exact siteCharge_eq_zero M l hl (hsep.crystalNucleus_ne hx0 hxa)

end GroundCell

end ThermalCrystals.Ground
