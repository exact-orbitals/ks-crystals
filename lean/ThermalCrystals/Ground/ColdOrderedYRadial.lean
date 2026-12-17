import ThermalCrystals.Ground.ColdOrderedTranspose
import ThermalCrystals.Ground.ColdPairStep
import ThermalCrystals.Ground.ColdPairDrift

/-! # The measured Y drift at the root and first letters

The outer probe includes the final X cutoff. Both terms of the radial
product rule use the same measured kinetic graph on the Y window.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Word" => List (Fin 3)
local notation "IdH" => ContinuousLinearMap.id ℝ H
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- Transfer a scalar multiplier, including the inverse radius, when
both products already have square-integrable representatives. -/
private theorem scaledRead (A : Q →L[ℝ] H) (η : Cutoff 3)
    {u f : Column 3 Q} {v g : Column 3 H} (hit : cutColumn η ((obs A) u) = cutColumn η v)
    (b : Phys → ℝ) (left : ⇑f =ᵐ[volume] fun y => b y • u y)
    (right : ⇑g =ᵐ[volume] fun y => b y • v y) :
    cutColumn η ((obs A) f) = cutColumn η g := by
  apply Lp.ext
  filter_upwards [cutColumn_ae η ((obs A) u), cutColumn_ae η v, A.coeFn_compLpL u,
    cutColumn_ae η ((obs A) f), cutColumn_ae η g, A.coeFn_compLpL f, left, right]
    with y a c e l r h x z
  rw [hit, e] at a
  have eq : η y • A (u y) = η y • v y := a.symm.trans c
  rw [l, r, h, x, z, map_smul, smul_comm (η y) (b y) (A (u y)), eq, smul_comm (b y) (η y)]

private theorem driftRead (A : Q →L[ℝ] H) (η : Cutoff 3) (ζ : ℝ) (t : Fin 3) (v : Word)
    {u : Column 3 Q} {z : Column 3 H} (hit : cutColumn η ((obs A) u) = cutColumn η z) :
    cutColumn η ((obs A) (secondTagDriftMap ζ t v u)) = cutColumn η (secondTagDriftMap ζ t v z) :=
  scaledRead A η hit (fun y => hardyCartesianDerivative (liftDriftComponent ζ t) v y * ‖y‖^v.length)
    (secondTagDriftMap_ae ζ t v u) (secondTagDriftMap_ae ζ t v z)

variable {n : ℕ}
local notation "YColumn" => Column 3 (Column n H)
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B

variable (J B : H →L[ℝ] H) (χ ξ : Cutoff n) (η : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {U : List (Fin n) → Word → Space n × Phys → H}

/-- The X probe leaves a Y column with the two observations in their original order. -/
private theorem radialSourceProbe {φ : Space n → ℝ} (h : ContDiff ℝ ∞ φ)
    (c : HasCompactSupport φ) (d : MemLp φ 2 volume) (u : YColumn) :
    probe (H := Column 3 H) d ((obsX (obs B))
      (sourceOrder (cutColumn η ((obs (obsX J)) u)))) =
      cutColumn η ((obs ((B.comp J).comp (probe (H := H) d))) u) := by
  let D : Column n H →L[ℝ] H := probe d
  let K := obsX J
  let z := (obs K) u
  let P : Column n (Column 3 H) →L[ℝ] Column 3 H := probe d
  have order : P (sourceOrder (cutColumn η z)) = (obs D) (cutColumn η z) :=
    xProbeTranspose φ h c (cutColumn η z)
  have move : (obs D) z = (obs J) ((obs D) u) :=
    (ColumnTransport.intertwine (n := 3) D K J (ColumnTransport.probe_comp J d) u).symm
  have maps : (obs B) ((obs D) z) = (obs ((B.comp J).comp D)) u :=
    (congrArg (obs B) move).trans ((fiber_comp J B ((obs D) u)).trans
      (fiber_comp D (B.comp J) u))
  calc
    P ((obsX (obs B)) (sourceOrder (cutColumn η z))) =
        (obs B) (P (sourceOrder (cutColumn η z))) :=
      ColumnTransport.probe_map (n := n) (obs B) d (sourceOrder (cutColumn η z))
    _ = (obs B) (cutColumn η ((obs D) z)) :=
      congrArg (obs B) (order.trans (cutColumn_compLp D η z))
    _ = cutColumn η ((obs B) ((obs D) z)) := cutColumn_compLp B η ((obs D) z)
    _ = cutColumn η ((obs ((B.comp J).comp D)) u) := congrArg (cutColumn (H := H) η) maps

/-- It suffices to compare the three summands under each probe supported in χ. -/
private theorem radialProbeSum (f : Fin 3 → YColumn) (r : Fin 3 → Column n (Column 3 H))
    (same : ∀ {φ : Space n → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ tsupport (⇑χ) → ∀ d : MemLp φ 2 volume, ∀ t,
      cutColumn η ((obs ((B.comp J).comp (probe (H := H) d))) (f t)) =
        cutColumn η (probe (H := Column 3 H) d (r t))) :
    cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η ((obs (obsX J)) (∑ t, f t))))) =
      cutColumn χ ((obsX (tagCutMap (H := H) η)) (∑ t, r t)) := by
  refine topZero_probe_ext (m := n) (H := Column 3 H) ?_
  intro φ hs hc a
  have h : ContDiff ℝ ∞ (φ * ⇑χ) := hs.mul χ.contDiff
  have c : HasCompactSupport (φ * ⇑χ) := hc.mul_right
  let d : MemLp (φ * ⇑χ) 2 volume := h.continuous.memLp_of_hasCompactSupport c
  let T : Column 3 H →L[ℝ] Column 3 H := tagCutMap η
  let L := T.comp (obs ((B.comp J).comp (probe (H := H) d)))
  let R := T.comp (probe (H := Column 3 H) d)
  have terms : ∀ t, L (f t) = R (r t) := same h c tsupport_mul_subset_right d
  have sums : (∑ t, L (f t)) = ∑ t, R (r t) := Finset.sum_congr rfl fun t _ => terms t
  have total : L (∑ t, f t) = R (∑ t, r t) :=
    (map_sum L f Finset.univ).trans (sums.trans (map_sum R r Finset.univ).symm)
  let left := (obsX (obs B)) (sourceOrder (cutColumn η ((obs (obsX J)) (∑ t, f t))))
  let right := (obsX T) (∑ t, r t)
  have source := radialSourceProbe J B η h c d (∑ t, f t)
  have target := ColumnTransport.probe_map (n := n) T d (∑ t, r t)
  exact (ColumnTransport.probe_cut χ a d left).trans
    (source.trans (total.trans (target.symm.trans (ColumnTransport.probe_cut χ a d right).symm)))

include flat in
/-- Read the measured rows against the same test as the three drift terms. -/
private theorem radialTransfer (R : Word → YColumn)
    (box : ∀ v : Word, v.length ≤ 2 →
      (obsX (obs B)) (sourceOrder (maskedReceiver J ξ η (R v))) = m1_box ξ η (U [] v))
    (f : Fin 3 → YColumn) (r : Fin 3 → Column n (Column 3 H))
    (same : ∀ {φ : Space n → ℝ} (a : MemLp φ 2 volume),
      let A := (B.comp J).comp (probe (H := H) a)
      (∀ v : Word, v.length ≤ 2 →
        cutColumn η ((obs A) (R v)) =
          cutColumn η (probe (H := Column 3 H) a (cutColumn ξ (topZeroSlices (U [] v))))) →
      ∀ t, cutColumn η ((obs A) (f t)) = cutColumn η (probe (H := Column 3 H) a (r t))) :
    cutColumn χ ((obs B).compLpL 2 volume
      (sourceOrder (cutColumn η ((obsX J).compLpL 2 volume (∑ t, f t))))) =
      cutColumn χ ((tagCutMap η).compLpL 2 volume (∑ t, r t)) := by
  refine radialProbeSum J B χ η f r ?_
  intro φ h c sub d
  refine same d ?_
  intro v hv
  let X : Column n H →L[ℝ] Column n H := tagCutMap ξ
  let A := (B.comp J).comp (probe (H := H) d)
  have drop : A.comp X = A := by
    refine ContinuousLinearMap.ext fun z => congrArg (B.comp J) ?_
    exact probeOnPlateau ξ d (fun x hx => flat x (sub hx)) z
  have hit : (obs A) ((obs X) (R v)) = (obs A) (R v) :=
    (fiber_comp X A (R v)).trans (congrArg (fun T : Column n H →L[ℝ] H => (obs T) (R v)) drop)
  have measured := radialSourceProbe J B η h c d ((obs X) (R v))
  exact (congrArg (cutColumn (H := H) η) hit.symm).trans
    (measured.symm.trans (probePairBox ξ η d (U [] v) (box v hv)))

/-- Move the X probe through the measured map before applying the Y cutoff. -/
private theorem radialProbe {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (η : Cutoff 3) {φ : Space n → ℝ} (a : MemLp φ 2 volume)
    (L : E →L[ℝ] Column 3 H) (g : Column n E)
    {u : Column n (Column 3 H)} (value : (obsX L) g = u) :
    cutColumn η (probe (H := Column 3 H) a u) =
      cutColumn η (L (probe (H := E) a g)) :=
  congrArg (cutColumn (H := H) η)
    ((congrArg (probe (H := Column 3 H) a) value.symm).trans
      (ColumnTransport.probe_map (n := n) L a g))

/-- The drift product rule only uses the value and one gradient of the
graph. Keep its evaluation arbitrary until both terms have been read. -/
private theorem measuredDriftStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] Q) (A : Q →L[ℝ] H) (η : Cutoff 3) (ζ : ℝ) (t k : Fin 3)
    (w : energyGraph 3 D) (z : energyGraph 3 IdH)
    (value : cutColumn η ((obs A) (energyValue (n := 3) D w)) =
      cutColumn η (energyValue (n := 3) IdH z))
    (deriv : cutColumn η ((obs A) (energyGradient (n := 3) D k w)) =
      cutColumn η (energyGradient (n := 3) IdH k z)) :
    cutColumn η ((obs A) (m1DriftStep D ζ t k w)) =
      cutColumn η (m1DriftStep IdH ζ t k z) := by
  have hardy := scaledRead A η value (fun y => ‖y‖⁻¹)
    (secondTagHardyMap_ae D w) (secondTagHardyMap_ae IdH z)
  have left := driftRead A η ζ t [k] hardy
  have right := driftRead A η ζ t [] deriv
  change tagCutMap (H := H) η ((obs A) (m1DriftStep D ζ t k w)) =
    tagCutMap (H := H) η (m1DriftStep IdH ζ t k z)
  simp only [m1DriftStep, add_apply, ContinuousLinearMap.comp_apply, map_add]
  exact congrArg₂ (· + ·) left right

variable (V : Q →L[ℝ] Column n H) (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ v : Word, v.length ≤ 2 →
      (obs B).compLpL 2 (volume : Measure (Space n))
        (sourceOrder (maskedReceiver J ξ η (receiverRow V w dw v))) = m1_box ξ η (U [] v))
include flat read

/-- The subtracted drift at a letter is exactly the kinetic sum from
pairDriftRows. Its Hardy term uses the value at [t] and the other
term uses the gradient at [k,t]. -/
theorem orderedLetterRadial (ζ : ℝ) (k : Fin 3)
    (g : Fin 3 → Column n (energyGraph 3 IdH))
    (val : ∀ t, (obsX (energyValue (n := 3) IdH)) (g t) =
      cutColumn ξ (topZeroSlices (U [] [t])))
    (grad : ∀ t i, (obsX (energyGradient (n := 3) IdH i)) (g t) =
      cutColumn ξ (topZeroSlices (U [] [i,t]))) :
    cutColumn χ ((obsX (obs B)) (sourceOrder (n := n) (H := H) (cutColumn η
      ((obs (obsX J)) (∑ t : Fin 3, m1DriftStep V ζ t k (dw t)))))) =
    cutColumn χ ((obsX (tagCutMap (H := H) η))
      (pairDriftColumn ζ k g)) := by
  let f : Fin 3 → YColumn := fun t => m1DriftStep V ζ t k (dw t)
  let r : Fin 3 → Column n (Column 3 H) := fun t => (obsX (m1DriftStep IdH ζ t k)) (g t)
  have transfer := radialTransfer (n := n) (H := H) J B χ ξ η flat (U := U)
    (receiverRow V w dw) read f r
  refine transfer ?_
  intro φ a A hit t
  let z : energyGraph 3 IdH := probe (H := energyGraph 3 IdH) a (g t)
  have value := (hit [t] (by simp)).trans
    (radialProbe η a (energyValue (n := 3) IdH) (g t) (val t))
  have deriv := (hit [k,t] (by simp)).trans
    (radialProbe η a (energyGradient (n := 3) IdH k) (g t) (grad t k))
  have step := measuredDriftStep (E := Q) (Q := Column n H) (H := H)
    V A η ζ t k (dw t) z value deriv
  exact step.trans (radialProbe η a (m1DriftStep IdH ζ t k) (g t) (u := r t) rfl).symm

/-- At the root the multiplier acts directly on the measured first rows. -/
theorem orderedRootRadial (first : ∀ t, energyValue V (dw t) = energyGradient V t w) (ζ : ℝ) :
    cutColumn χ ((obsX (obs B)) (sourceOrder (n := n) (H := H) (cutColumn η
      ((obs (obsX J)) (∑ t : Fin 3, secondTagDriftMap (H := Column n H) ζ t []
        (energyGradient (n := 3) V t w)))))) =
    cutColumn χ ((obsX (tagCutMap (H := H) η))
      (∑ t : Fin 3, (obsX (secondTagDriftMap (H := H) ζ t []))
        (cutColumn ξ (topZeroSlices (U [] [t]))))) := by
  let u : Fin 3 → Column n (Column 3 H) := fun t => cutColumn ξ (topZeroSlices (U [] [t]))
  let f : Fin 3 → YColumn := fun t =>
    secondTagDriftMap (H := Column n H) ζ t [] (energyGradient (n := 3) V t w)
  let r : Fin 3 → Column n (Column 3 H) := fun t =>
    (obsX (secondTagDriftMap (H := H) ζ t [])) (u t)
  have transfer := radialTransfer (n := n) (H := H) J B χ ξ η flat (U := U)
    (receiverRow V w dw) read f r
  refine transfer ?_
  intro φ a A hit t
  have row : receiverRow V w dw [t] = energyGradient (n := 3) V t w :=
    first t
  have value := (congrArg (fun y : YColumn => cutColumn η ((obs A) y)) row.symm).trans
    (hit [t] (by simp))
  exact (driftRead A η ζ t [] value).trans
    (radialProbe η a (secondTagDriftMap (H := H) ζ t []) (u t) (u := r t) rfl).symm

end ThermalCrystals.Ground.ColdGain
