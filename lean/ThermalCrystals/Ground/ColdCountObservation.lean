import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.LiftColumnFactor
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftTransverseMask

/-! # Transport the same observation across both scalar cutoffs -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "MapY" => Column 3 K →L[ℝ] Column 3 K

/-- An ambient multiplier commutes with the transverse cutoff on every X fibre. -/
theorem commuteCut {n : ℕ} (B : K →L[ℝ] K) (η : Cutoff 3) (z : Column n (Column 3 K)) :
    (B.compLpL 2 (volume : Measure Phys)).compLpL 2 volume ((tagCutMap η).compLpL 2 volume z) =
      (tagCutMap η).compLpL 2 volume ((B.compLpL 2 (volume : Measure Phys)).compLpL 2 volume z) := by
  let V : MapY := B.compLpL 2 (volume : Measure Phys)
  let Y := tagCutMap (H := K) η
  have commute (u : Column 3 K) : (V.comp Y) u = Y (V u) := cutColumn_compLp B η u
  exact (fiber_comp Y V z).trans (ColumnTransport.factor V Y (V.comp Y) commute z)

/-- Tighten the observation on the entire product window. The new
factor passes through both scalar cutoffs, including their collars. -/
theorem observeBoxOfFactor {n : ℕ} (W : MapY) (T : K →L[ℝ] K) (O : MapY)
    (factor : ∀ v, O v = T.compLpL 2 volume (W v))
    {χ : Cutoff n} {η : Cutoff 3} {f : Space n × Phys → K} {u : Column n (Column 3 K)}
    (mem : MemLp f 2 volume) (wide : W.compLpL 2 volume u = m1_box χ η f) :
    O.compLpL 2 volume u = m1_box χ η (fun t => T (f t)) := by
  let V : MapY := T.compLpL 2 (volume : Measure Phys)
  have project := ColumnTransport.factor (n := n) W V O factor u
  have box := congrArg (V.compLpL 2 (volume : Measure (Space n))) wide
  have outer := cutColumn_compLp V χ ((tagCutMap η).compLpL 2 volume (topZeroSlices f))
  have inner := congrArg (cutColumn χ) (commuteCut T η (topZeroSlices f))
  have hit := congrArg (fun z : Column n (Column 3 K) =>
    cutColumn χ ((tagCutMap η).compLpL 2 volume z)) (SliceTransport.map_slices T mem)
  exact (project.trans box).trans (outer.trans (inner.trans hit))

end ThermalCrystals.Ground.ColdGain
