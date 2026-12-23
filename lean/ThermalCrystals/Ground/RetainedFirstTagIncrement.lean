module

public import ThermalCrystals.Ground.RetainedTagTaylor
public import ThermalCrystals.Ground.TwoTagDisplacements

/-! # The first-tag increment on the tests of the retained chart

The multiplier by the increment of the potential in the first tag is moved to the test. There it is
the pair part `pairDifference`, a number, plus the Taylor polynomial of the potential of the
spectators, up to an error of order `q + 5` (`firstTag_bound`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.RetainedSequence.RetainedChart
open Interacting Transport GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}
  (P : U.RetainedChart)

/-- The increment in the first tag of the interaction of the two tags. -/
def pairDifference (n : ℕ) (x y : Phys) : ℝ :=
  let S := U.cell (P.index n)
  twoHoleSelectedPairIncrement (P.green n) (reducePosition S c) (reducePosition S U.nucleus) x y -
    twoHoleSelectedPairIncrement (P.green n) (reducePosition S c) (reducePosition S U.nucleus) 0 y

/-- The multiplier by the increment of the potential in the first tag, moved to the test vector, is
the pair part plus the Taylor polynomial of the potential of the spectators, up to an error of order
`q + 5`. The cutoff in the multiplier is one on the support of the test. -/
theorem firstTag_bound (n : ℕ) (τ : TestIndex) (x y : Phys) (hx : x ∈ ball 0 P.r)
    (hproj : ‖greenProjection (U.cell (P.index n)) x‖ ≤
      P.width / (U.seq.size (P.index n) : ℝ)) (v : U.Column (P.index n)) :
    let θ := (P.space n).evaluation (P.test n τ)
    let T := (U.seq.ensemble (P.index n)).twoHoleBMultiplier (U.two (P.index n))
      (P.green n) c U.nucleus P.width x y
    ‖inner ℂ θ (T v) - (P.pairDifference n x y : ℂ) * inner ℂ θ v -
      inner ℂ (P.taylorTest n τ false (U.q+4) x) v‖ ≤
      P.C * ‖x‖ ^ (U.q+5) * ‖θ‖ * ‖v‖ := by
  intro θ T
  let j := P.index n
  let E := U.seq.ensemble j
  let S := U.cell j
  let b := P.pairDifference n x y
  obtain ⟨q₀,_⟩ := exists_far_config (reducePosition S c) (U.spectatorCount j)
  have hb := E.firstTagSymbol_bdd (U.two j) (P.green n) c U.nucleus P.width_pos q₀ hproj y
  have hit : T θ - (b : ℂ) • θ =ᵐ[twoTagColumnMeasure S _] fun p =>
      (U.tagPotential (P.green n) false p x : ℂ) * θ p := by
    filter_upwards [Lp.coeFn_sub (T θ) ((b : ℂ) • θ),Lp.coeFn_smul (b : ℂ) θ,
      hb.coe (S := S) θ,P.test_mem_chartSet n τ] with p hp hs ht hg
    have val : (T θ) p =
        (E.firstTagSymbol (U.two j) (P.green n) c U.nucleus P.width x y p : ℂ) * θ p := ht
    rw [hp,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,val]
    by_cases h : θ p = 0
    · simp only [h,mul_zero,sub_zero]
    have ext := P.chartSet_exterior n (hg h)
    rw [firstTagSymbol,indicator_of_mem ext,E.twoHoleFirstTagIncrement_eq_bSource]
    change ((U.tagPotential (P.green n) false p x + b : ℝ) : ℂ) * θ p -
      (b : ℂ) * θ p = _
    rw [Complex.ofReal_add,add_mul,add_sub_cancel_right]
  have move : inner ℂ θ (T v) = inner ℂ (T θ) v := inner_spectatorMul'_left hb θ v
  have pair : (P.pairDifference n x y : ℂ) * inner ℂ θ v = inner ℂ ((b : ℂ) • θ) v := by
    rw [inner_smul_left,Complex.conj_ofReal]
  rw [move,pair,← inner_sub_left,← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (P.taylorTest_bound n τ false (U.q+4) le_rfl x hx _ hit) (norm_nonneg _))

end ThermalCrystals.Ground.RetainedSequence.RetainedChart
