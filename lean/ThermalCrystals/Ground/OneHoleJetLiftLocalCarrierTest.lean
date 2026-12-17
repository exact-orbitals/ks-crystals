import ThermalCrystals.Ground.OneHoleJetLiftLocalCarrierTaylor
import ThermalCrystals.Ground.OneHoleJetLiftLocalSignedRemainder

/-! # The form-side test and the simultaneous carrier estimate

For each word the same squared-mask test supplies one more form
derivative and two more value derivatives. The principal part at the
longest word may consume a quarter of the graph. At shorter lengths
the vanishing Taylor estimate pays the entire adjoint image.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
open private form_transverse_le from ThermalCrystals.Ground.OneHoleJetLiftLocalFormEnergy
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace F] [TopologicalSpace.SeparableSpace H]

/-- Only the differences actually tested occur in this condition. -/
def OneHoleCarrierSteps (L : ℝ) : ℕ → Column 3 F → Column 3 F → Prop
  | 0, x, y => ‖y‖ ≤ (1/4:ℝ)*‖x‖ + L
  | r+1, x, y => ∀ (i : Fin 3) (t : ℝ),
      let e := EuclideanSpace.single i (1:ℝ)
      OneHoleCarrierSteps L r (difference e t x) (difference e t y)

theorem oneHole_carrier_steps_add {r : ℕ} {L N : ℝ} {x y z : Column 3 F}
    (steps : OneHoleCarrierSteps L r x y) (lower : OneHoleModeOrder r z N) :
    OneHoleCarrierSteps (L+N) r x (y+z) := by
  induction r generalizing x y z with
  | zero =>
    change ‖y‖ ≤ (1/4:ℝ)*‖x‖ + L at steps
    change ‖z‖ ≤ N at lower
    exact (norm_add_le y z).trans ((add_le_add steps lower).trans_eq (add_assoc _ _ _))
  | succ r ih =>
    intro i t e
    have eq : difference e t (y+z) = difference e t y + difference e t z := by
      unfold difference
      rw [map_add,add_sub_add_comm,smul_add]
    rw [eq]
    exact ih (steps i t) (oneHole_order_step lower i t)

private theorem steps_of_order {r : ℕ} {N : ℝ} {y : Column 3 F}
    (paid : OneHoleModeOrder r y N) (x : Column 3 F) : OneHoleCarrierSteps N r x y := by
  induction r generalizing x y with
  | zero =>
    change ‖y‖ ≤ N at paid
    change ‖y‖ ≤ (1/4:ℝ)*‖x‖ + N
    exact paid.trans (le_add_of_nonneg_left (by positivity))
  | succ r ih =>
    intro i t e
    exact ih (oneHole_order_step paid i t) _

/-- The ambient force occurs only under the real adjoint of evaluation. -/
theorem oneHole_carrier_signed_half (I : F →L[ℝ] H) (r : ℕ)
    (v : energyGraph 3 I) (f : Column 3 H) {L : ℝ}
    (paid : OneHoleCarrierSteps L r (energyTransverse I v) (I.adjoint.compLpL 2 volume f)) :
    OneHoleSignedHalf I (L^2) r v f := by
  induction r generalizing v f with
  | zero =>
    let y := I.adjoint.compLpL 2 volume f
    let x := energyTransverse I v
    change ‖y‖ ≤ (1/4:ℝ)*‖x‖ + L at paid
    change inner ℝ f (I.compLpL 2 volume x) ≤ (1/2:ℝ)*‖v‖^2 + L^2
    rw [fiber_adjoint_pair]
    refine (@real_inner_le_norm _ _ MeasureTheory.L2.innerProductSpace y x).trans ?_
    have bound : ‖x‖^2 ≤ ‖v‖^2 := pow_le_pow_left₀ (norm_nonneg _) (form_transverse_le I v) 2
    linarith only [mul_le_mul_of_nonneg_right paid (norm_nonneg x),bound,sq_nonneg (‖x‖-2*L)]
  | succ r ih =>
    intro i t e
    apply ih
    rw [energyDifference_transverse,difference_fiber]
    exact paid i t

/-- Retain the carrier derivative from the same inequality that gives
the value derivative in oneHole_signed_top_gain. In the successor case
only Hˢ on the prior carrier and Hˢ⁺¹ on the IMS loss are used. -/
theorem oneHole_signed_top_carrier (I : F →L[ℝ] H) (s : ℕ)
    (v : energyGraph 3 I) (f y : Column 3 H) {C T X Y : ℝ}
    (hC : 0 ≤ C) (pair : OneHoleIMSPair I C (s+1) v f y)
    (old : OneHoleModeOrder s (energyTransverse I v) X)
    (loss : OneHoleModeOrder (s+1) y Y) (signed : OneHoleSignedTop I T (s+1) v f) :
    OneHoleModeOrder (s+1) (energyTransverse I v) (max X (Real.sqrt (4*(T+C*Y^2)))) := by
  induction s generalizing v f y with
  | zero =>
    refine oneHole_order_from_steps old (le_max_left _ _) ?_
    intro i t
    let e := EuclideanSpace.single i (1:ℝ)
    let w := energyDifference I e t v
    have a : ‖w‖^2 ≤ inner ℝ (difference e t f) (energyValue I w) +
        C*‖difference e t y‖^2 := pair i t
    have b : inner ℝ (difference e t f) (energyValue I w) ≤ (3/4:ℝ)*‖w‖^2 + T := signed i t
    have c : ‖difference e t y‖ ≤ Y := oneHole_order_step loss i t
    have bd : ‖w‖ ≤ Real.sqrt (4*(T+C*Y^2)) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [a,b,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) c 2) hC]
    have paid := (form_transverse_le I w).trans (bd.trans (le_max_right X _))
    unfold w at paid
    rw [energyDifference_transverse] at paid
    exact paid
  | succ s ih =>
    refine oneHole_order_from_steps old (le_max_left _ _) ?_
    intro i t
    have next := ih _ _ _ (pair i t) (by
      rw [energyDifference_transverse]
      exact oneHole_order_step old i t) (oneHole_order_step loss i t) (signed i t)
    rw [energyDifference_transverse] at next
    exact next

end ThermalCrystals.Ground.LiftRegularity
