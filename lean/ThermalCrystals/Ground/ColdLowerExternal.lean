import ThermalCrystals.Ground.FirstLiftDerivativeCuts
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox

/-! # Compare the two external jets on the source window

The two jets need agree only at the empty word after observation.
The weak product rule cancels the derivative of the Y cutoff.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {n p q : ℕ}
local notation "Word" => List (Fin 3)
local notation "MixedSheet" => List (Fin n) → Word → Space n × Phys → H
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B

private theorem outerBoxWeak (ξ : Cutoff n) (η : Cutoff 3) {Y : MixedSheet}
    (jet : IsMixedSobolevJet p 2 Y) (v : Word) (hv : v.length < 2) :
    HasHilbertWeakGradientN (topZeroBox ξ η (Y [] v))
      (fun k => (topZeroBox ξ (cutDeriv k η) (Y [] v) + topZeroBox ξ η (Y [] (k :: v)) :
        Column 3 (Column n H))) := by
  have raw := topZero_outer_weakY (g := fun i => Y [] (i :: v)) (jet.memLp [] v (by simp) hv.le)
    (fun i => jet.memLp [] (i :: v) (by simp) (Nat.succ_le_of_lt hv)) (jet.weakY [] v (by simp) hv)
  have cut := cutColumn_gradient η (topZeroOuter (Y [] v)) (fun i => topZeroOuter (Y [] (i :: v))) raw
  let d := fun i => cutColumn (cutDeriv i η) (topZeroOuter (Y [] v)) +
    cutColumn η (topZeroOuter (Y [] (i :: v)))
  simpa only [d, topZeroBox, map_add] using
    weakGradient_fiber (tagCutMap ξ) (cutColumn η (topZeroOuter (Y [] v))) d cut

/-- Agreement of the two roots on the window suffices for all the
ordered Y words. At each derivative the smaller cutoff has support
inside the same window, so its entire product-rule term cancels. -/
theorem externalBoxAgreement (B : H →L[ℝ] H) (ξ : Cutoff n) (η : Cutoff 3)
    {Y T : MixedSheet}
    (src : IsMixedSobolevJet q 2 Y) (jet : IsMixedSobolevJet p 2 T)
    {O : Set (Space n × Phys)} (meas : MeasurableSet O)
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ O)
    (eq : (fun z => B (Y [] [] z)) =ᵐ[volume.restrict O] T [] [])
    (v : Word) (hv : v.length ≤ 2) :
    (obsX B).compLpL 2 volume (topZeroBox ξ η (Y [] v)) = topZeroBox ξ η (T [] v) := by
  let P := obsX B
  suffices ∀ β : Cutoff 3, tsupport (⇑β) ⊆ tsupport (⇑η) →
      P.compLpL 2 volume (topZeroBox ξ β (Y [] v)) = topZeroBox ξ β (T [] v) from
    this η (Subset.refl _)
  induction v with
  | nil =>
    intro β h
    exact topZeroBox_match B ξ β (src.memLp [] [] (by simp) (by simp))
      (jet.memLp [] [] (by simp) (by simp)) meas (fun _ u => sub ⟨u.1, h u.2⟩) eq
  | cons k v ih =>
    intro β h
    have lt : v.length < 2 := Nat.lt_of_succ_le hv
    let d := fun (F : MixedSheet) i =>
      topZeroBox ξ (cutDeriv i β) (F [] v) + topZeroBox ξ β (F [] (i :: v))
    have w := weakGradient_fiber P _ (d Y) (outerBoxWeak ξ β src v lt)
    have e := GraphTransport.gradient_eq (df := fun i => P.compLpL 2 volume (d Y i))
      (dg := d T) w (outerBoxWeak ξ β jet v lt) (ih lt.le β h) k
    unfold d at e
    rw [map_add, ih lt.le _ ((firstLift_cut_support β k).trans h)] at e
    exact add_left_cancel e

end ThermalCrystals.Ground.ColdGain
