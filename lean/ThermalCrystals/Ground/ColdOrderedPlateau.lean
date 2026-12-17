import ThermalCrystals.Ground.ColdOrderedTranspose
import ThermalCrystals.Ground.ColdPairChart

/-! # Remove the earlier X commutator before differentiating the source -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B

/-- Pass the cutoff through the observation and the change of order once. -/
private theorem cutSourceOrder (B : H →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3)
    {u v : Column 3 (Column n H)}
    (same : (obs (tagCutMap (H := H) χ)) u = (obs (tagCutMap (H := H) χ)) v) :
    cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η u))) =
      cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η v))) := by
  let X := tagCutMap (H := H) χ
  let T := fun z : Column 3 (Column n H) => (obsX (obs B)) (sourceOrder (cutColumn η z))
  have move (z : Column 3 (Column n H)) : cutColumn χ (T z) = T ((obs X) z) :=
    (cutColumn_compLp (obs B) χ (sourceOrder (cutColumn η z))).symm.trans
      (congrArg (obsX (obs B)) ((sourceOrder_cutX χ (cutColumn η z)).symm.trans
        (congrArg (sourceOrder (n := n) (H := H)) (cutColumn_compLp X η z))))
  exact (move u).trans ((congrArg T same).trans (move v).symm)

/-- Lift both identities to the Y column before subtracting the error. -/
private theorem cutSourceRow (X Y : H →L[ℝ] H) (E : F →L[ℝ] H)
    (keep : X.comp Y = X) (drop : X.comp E = 0) (u : Column 3 H) (t : Column 3 F) :
    (obs X) ((obs Y) u - (obs E) t) = (obs X) u := by
  let L := ((ContinuousLinearMap.id ℝ (F →L[ℝ] H)).compLpL₂ 2 (volume : Measure Phys)).flip t
  have kept : (obs X) ((obs Y) u) = (obs X) u :=
    (fiber_comp Y X u).trans (congrArg (fun A : H →L[ℝ] H => (obs A) u) keep)
  have gone : (obs X) ((obs E) t) = 0 :=
    (fiber_comp E X t).trans ((congrArg L drop).trans (map_zero L))
  exact (map_sub (obs X) ((obs Y) u) ((obs E) t)).trans
    ((congrArg₂ (· - ·) kept gone).trans (sub_zero _))

private theorem earlierError (I : F →L[ℝ] H) (χ ξ : Cutoff n) {Ω : Set (Space n)}
    (ho : IsOpen Ω) (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    (w : energyGraph n I) : cutColumn χ (chartError I ξ w) = 0 := by
  apply topZero_probe_ext
  intro φ hs hc a
  have c : MemLp (φ * ⇑χ) 2 volume :=
    (hs.continuous.mul χ.continuous).memLp_of_hasCompactSupport hc.mul_right
  have inside : tsupport (φ * ⇑χ) ⊆ Ω := tsupport_mul_subset_right.trans sub
  rw [ColumnTransport.probe_cut χ a c, map_zero]
  exact probeChartError I ξ c (fun x h => cutoff_eventuallyEq_of_eqOn ξ ho flat (inside h)) w

/-- Compute the X restriction first, on the Y-outer column. This
removes the temporary X error for both the root and all letters. -/
theorem orderedPlateau (I : F →L[ℝ] H) (B J : H →L[ℝ] H)
    (R : energyGraph n I →L[ℝ] Column n H) (χ ξ : Cutoff n) (η : Cutoff 3)
    {Ω : Set (Space n)} (ho : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    (w : energyGraph 3 (energyValue (n := n) I)) (Y : Space n × Phys → H)
    (G : Column 3 (Column n H)) :
    cutColumn χ ((obs B).compLpL 2 volume
      (sourceOrder (cutColumn η (rowChartSourceWith I J R ξ w Y G)))) =
    cutColumn χ ((obs B).compLpL 2 volume
      (sourceOrder (cutColumn η (rowSourceWith I J R w Y G)))) := by
  let X := tagCutMap (H := H) χ
  let Z := tagCutMap (H := H) ξ
  let K := obsX J
  let E := K.comp (topZeroChartErrorMap I ξ)
  have keep : X.comp Z = X :=
    ContinuousLinearMap.ext fun z => cutColumn_plateau χ ξ (fun x h => flat x (sub h)) z
  have drop : X.comp E = 0 := by
    apply ContinuousLinearMap.ext
    intro z
    have gone : X (topZeroChartErrorMap I ξ z) = 0 :=
      (congrArg X (topZeroChartErrorMap_apply I ξ z)).trans (earlierError I χ ξ ho sub flat z)
    exact (cutColumn_compLp J χ (topZeroChartErrorMap I ξ z)).symm.trans
      ((congrArg K gone).trans (map_zero K))
  have row := cutSourceRow (F := energyGraph n I) (H := Column n H) X Z E keep drop
    (rowSourceWith I J R w Y G) (energyTransverse (energyValue (n := n) I) w)
  exact cutSourceOrder B χ η (u := rowChartSourceWith I J R ξ w Y G)
    (v := rowSourceWith I J R w Y G) row

end ThermalCrystals.Ground.ColdGain
