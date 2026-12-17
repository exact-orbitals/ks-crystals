import ThermalCrystals.Ground.PhysicalConormalRestrict
import ThermalCrystals.Ground.PhysicalConormalColumn
import ThermalCrystals.Ground.GenericConormalAdjointGradient
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import ThermalCrystals.QuotientBallCutoff
import ThermalCrystals.Ground.PhysicalGroundCuspModes
import ThermalCrystals.Ground.GenericAngularGroundGraphTest
import ThermalCrystals.Ground.LiftAdmissibleFirstGain
import ThermalCrystals.Ground.PhysicalVaryingTagCutGround
import ThermalCrystals.Ground.GenericAngularGaugedPlateau

/-! # Interior scale and spectator plateaus at finite conormal depth -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic

/-- The remaining chart radius at a finite transfer depth. -/
def conormalDepthRadius (r : ℝ) : ℕ → ℝ
  | 0 => r
  | i+1 => conormalDepthRadius r i/4

theorem conormalDepthRadius_pos {r : ℝ} (hr : 0<r) (i : ℕ) : 0<conormalDepthRadius r i := by
  induction i with
  | zero => exact hr
  | succ i ih => exact div_pos ih (by norm_num)

/-- Each interior electron mask doubles the physical exclusion width. -/
def conormalDepthWidth (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | i+1 => 2*conormalDepthWidth δ i

theorem conormalDepthWidth_pos {δ : ℝ} (hδ : 0<δ) (i : ℕ) : 0<conormalDepthWidth δ i := by
  induction i with
  | zero => exact hδ
  | succ i ih => exact mul_pos (by norm_num) ih

/-- Every earlier spectator cutoff acts as the identity on every later one,
including the original exterior cutoff before the first differentiation. -/
theorem conormalDepthWidth_plateau (n : ℕ) (X Y : Cell) {δ : ℝ} (hδ : 0<δ) {i j : ℕ} (less : i<j) (q : SectorConfig n) :
    twoHoleSmoothRep n X Y (conormalDepthWidth δ i) q*twoHoleSmoothRep n X Y (conormalDepthWidth δ j) q=
      twoHoleSmoothRep n X Y (conormalDepthWidth δ j) q := by
  induction j with
  | zero => omega
  | succ j ih =>
    have next := smoothMask_inner_plateau n X Y (conormalDepthWidth_pos hδ j) q
    by_cases same : i=j
    · subst i
      exact next
    · have prev := ih (by omega)
      let a := twoHoleSmoothRep n X Y (conormalDepthWidth δ i) q
      let b := twoHoleSmoothRep n X Y (conormalDepthWidth δ j) q
      let c := twoHoleSmoothRep n X Y (conormalDepthWidth δ (j+1)) q
      change a*b=b at prev
      change b*c=c at next
      change a*c=c
      calc a*c = a*(b*c) := congrArg (a*·) next.symm
           _ = (a*b)*c := (mul_assoc ..).symm
           _ = c := (congrArg (·*c) prev).trans next

end ThermalCrystals.Ground.GroundCell
