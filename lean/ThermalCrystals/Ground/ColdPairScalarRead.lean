import ThermalCrystals.Ground.LiftMeasuredJet
import ThermalCrystals.Ground.ColdPairStep
import ThermalCrystals.Ground.ColdPairTest

/-! # Read the ordered pair before differentiating in X

Move both Y derivatives onto the scalar test of the root. This identifies
the observed X value globally, including the collar of the X cutoff.
Weak uniqueness then identifies all first X derivatives.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- A Y test of the X-outer column is the same test of the original column. -/
theorem yProbeTranspose {n : ℕ} {ψ : Phys → ℝ} (hs : Continuous ψ) (hc : HasCompactSupport ψ)
    (b : MemLp ψ 2 volume) (u : Column 3 (Column n H)) :
    (probe (H := H) b).compLpL 2 volume (SliceTransport.inXOrder u) = probe (H := Column n H) b u := by
  obtain ⟨f, mf, outer, inner⟩ := SliceTransport.inXOrder_spec u
  exact (congrArg ((probe (H := H) b).compLpL 2 (volume : Measure (Space n))) inner).trans
    ((topZero_outer_probe mf hs hc).symm.trans (congrArg (probe (H := Column n H) b) outer.symm))

/-- The same observation acts before and after the change of order. -/
theorem observedYProbe {n : ℕ} (P : H →L[ℝ] H) {ψ : Phys → ℝ}
    (hs : Continuous ψ) (hc : HasCompactSupport ψ) (b : MemLp ψ 2 volume)
    (u : Column 3 (Column n H)) :
    (probe (H := H) b).compLpL 2 volume ((obs P).compLpL 2 volume (SliceTransport.inXOrder u)) =
      P.compLpL 2 volume (probe (H := Column n H) b u) :=
  (ColumnTransport.intertwine (n := n) (probe (H := H) b) (obs P) P (ColumnTransport.probe_comp P b)
    (SliceTransport.inXOrder u)).symm.trans
    (congrArg (P.compLpL 2 (volume : Measure (Space n))) (yProbeTranspose hs hc b u))

/-- Both the energy seed and the external jet have the same two weak
Y derivatives. Each integration by parts reverses one sign. -/
private theorem testPairRows (R : List (Fin 3) → Column 3 H)
    (weak : ∀ v : List (Fin 3), v.length < 2 →
      HasHilbertWeakGradientN (R v) (fun i => R (i :: v)))
    (η : Cutoff 3) (j k : Fin 3) {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (c : MemLp (ψ * ⇑η) 2 volume)
    (d : MemLp (yTestDerivative k (yTestDerivative j (⇑η * ψ))) 2 volume) :
    probe d (R []) = probe c (R [j,k]) := by
  rw [probe_apply, probe_apply]
  change yProbe (yTestDerivative k (yTestDerivative j (⇑η * ψ))) (R []) =
    yProbe (ψ * ⇑η) (R [j,k])
  rw [mul_comm ψ]
  exact yProbe_second (dv := fun i => ⇑(R [i])) (ddv := fun i l => ⇑(R [l,i]))
    (weak [] (by simp)) (fun i => weak [i] (by simp))
    (⇑η * ψ) (η.contDiff.mul hs) hc.mul_left k j

variable {n : ℕ}
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B

/-- Test the masked ambient row without expanding any graph projections. -/
private theorem maskedRowProbe (J P : H →L[ℝ] H) (ξ : Cutoff n) (η : Cutoff 3)
    {ψ : Phys → ℝ} (hs : Continuous ψ) (hc : HasCompactSupport ψ)
    (b : MemLp ψ 2 volume) (c : MemLp (ψ * ⇑η) 2 volume) (r : Column 3 (Column n H)) :
    (obsX (P.comp J)) (cutColumn ξ (probe c r)) =
      (probe (H := H) b).compLpL 2 volume
        ((obs P).compLpL 2 volume (SliceTransport.inXOrder (maskedReceiver J ξ η r))) := by
  let X := tagCutMap (H := H) ξ
  let K := obsX J
  let v := (obs X) r
  have act : probe b (maskedReceiver J ξ η r) = K (cutColumn ξ (probe c r)) :=
    (ColumnTransport.probe_cut η b c ((obs K) v)).trans
      ((ColumnTransport.probe_map K c v).trans (congrArg K (ColumnTransport.probe_map X c r)))
  exact (fiber_comp J P (cutColumn ξ (probe c r))).symm.trans
    ((congrArg (obsX P) act.symm).trans (observedYProbe P hs hc b (maskedReceiver J ξ η r)).symm)

/-- Test the root in an arbitrary graph. Its first rows determine the
second derivatives before any masks or X observations are applied. -/
private theorem graphPairRows (L : Q →L[ℝ] H) (w : energyGraph 3 L)
    (dw : Fin 3 → energyGraph 3 L) (read : ∀ i, energyValue L (dw i) = energyGradient L i w)
    (η : Cutoff 3) (j k : Fin 3) {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (c : MemLp (ψ * ⇑η) 2 volume)
    (d : MemLp (yTestDerivative k (yTestDerivative j (⇑η * ψ))) 2 volume) :
    L (probe d (energyTransverse L w)) = probe c (receiverRow L w dw [j,k]) :=
  (ColumnTransport.probe_map L d (energyTransverse L w)).symm.trans
    (testPairRows (receiverRow L w dw) (receiverWeak L w dw read) η j k hs hc c d)

/-- Test the first rows before choosing a graph for the X variable.
The only property of the X cutoff needed here is its action on values. -/
private theorem firstPairProbe {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : Q →L[ℝ] Column n H) {A : energyGraph 3 L →L[ℝ] Column 3 F}
    {u : Column 3 (Column n H)} (s : FirstRows L A u)
    (J P : H →L[ℝ] H) (ξ : Cutoff n) (η : Cutoff 3)
    (cut : Q → Q) (value : ∀ z, L (cut z) = cutColumn ξ (L z))
    (j k : Fin 3) {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (b : MemLp ψ 2 volume) (d : MemLp (yTestDerivative k (yTestDerivative j (⇑η * ψ))) 2 volume)
    (v : Column n (Column 3 H))
    (col : v = SliceTransport.inXOrder (maskedReceiver J ξ η (receiverRow L s.root s.first [j,k]))) :
    (obsX (P.comp J)) (L (cut (probe (H := Q) d (energyTransverse L s.root)))) =
      (probe (H := H) b).compLpL 2 volume ((obs P).compLpL 2 volume v) := by
  subst v
  let c : MemLp (ψ * ⇑η) 2 volume :=
    (hs.continuous.mul η.continuous).memLp_of_hasCompactSupport hc.mul_right
  have row := graphPairRows (H := Column n H) L s.root s.first s.read η j k hs hc c d
  have eq := (value (probe d (energyTransverse L s.root))).trans
    (congrArg (cutColumn (H := H) ξ) row)
  exact (congrArg (obsX (P.comp J)) eq).trans
    (maskedRowProbe J P ξ η hs.continuous hc b c (receiverRow L s.root s.first [j,k]))

/-- First observe in the original order, then test the padded box on
the two plateaus. Neither the jet nor the differentiated test enters. -/
private theorem testObservedBox (P : H →L[ℝ] H) (ξ : Cutoff n) (padY : Cutoff 3)
    {φ : Space n → ℝ} {τ : Phys → ℝ} (a : MemLp φ 2 volume) (d : MemLp τ 2 volume)
    (hs : Continuous τ) (hc : HasCompactSupport τ)
    (flatX : ∀ x ∈ tsupport φ, ξ x = 1) (flatY : ∀ y ∈ tsupport τ, padY y = 1)
    (u : Column 3 (Column n H)) {f : Space n × Phys → H}
    (hit : (obsX P).compLpL 2 volume u = topZeroBox ξ padY f) :
    probe (H := H) d (probe (H := Column 3 H) a
      ((obs P).compLpL 2 volume (SliceTransport.inXOrder u))) =
      probe (H := H) a (probe (H := Column n H) d (topZeroOuter f)) := by
  let D := probe (H := H) d
  let A := probe (H := H) a
  let Y := probe (H := Column n H) d
  let z := (obs P).compLpL 2 volume (SliceTransport.inXOrder u)
  have swap : (obsX D) z = Y (topZeroBox ξ padY f) :=
    (observedYProbe P hs hc d u).trans
      ((ColumnTransport.probe_map (obsX P) d u).symm.trans (congrArg Y hit))
  let r := cutColumn padY (topZeroOuter f)
  have box : Y (topZeroBox ξ padY f) = cutColumn ξ (Y r) :=
    ColumnTransport.probe_map (tagCutMap (H := H) ξ) d r
  exact (ColumnTransport.probe_map D a z).symm.trans
    ((congrArg A (swap.trans box)).trans ((probeOnPlateau ξ a flatX (Y r)).trans
      (congrArg A (probeOnPlateau padY d flatY (topZeroOuter f)))))

/-- Move the two derivatives using only the external jet's Y rows. -/
private theorem externalPairRows {η : Cutoff 3} {j k : Fin 3} (test : PairTest η j k)
    (c : MemLp (test.ψ * ⇑η) 2 volume)
    {p : ℕ} {T : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 T) :
    probe (H := Column n H) test.mem₂ (topZeroOuter (T [] [])) =
      (probe (H := H) c).compLpL 2 volume (topZeroSlices (T [] [j,k])) := by
  let R := fun v => topZeroOuter (T [] v)
  have weak (v : List (Fin 3)) (hv : v.length < 2) :
      HasHilbertWeakGradientN (R v) (fun i => R (i :: v)) :=
    topZero_outer_weakY (g := fun i => T [] (i :: v)) (jet.memLp [] v (by simp) hv.le)
      (fun i => jet.memLp [] (i :: v) (by simp) (Nat.succ_le_of_lt hv))
      (jet.weakY [] v (by simp) hv)
  exact (testPairRows R weak η j k test.smooth test.compact c test.mem₂).trans
    (topZero_outer_probe (jet.memLp [] [j,k] (by simp) (by simp))
      (test.smooth.continuous.mul η.continuous) test.compact.mul_right)

/-- After matching the measured external source on the padded box,
test its two Y derivatives with the final cutoff. No X derivative
of the external source enters. -/
theorem pairExternalProbe (P : H →L[ℝ] H) (ξ : Cutoff n) (padY η : Cutoff 3) (j k : Fin 3)
    {φ : Space n → ℝ} {ψ : Phys → ℝ} (a : MemLp φ 2 volume)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (b : MemLp ψ 2 volume)
    (d : MemLp (yTestDerivative k (yTestDerivative j (⇑η * ψ))) 2 volume)
    (flatX : ∀ x ∈ tsupport φ, ξ x = 1)
    (flatY : ∀ y ∈ tsupport (⇑η), padY y = 1)
    {p : ℕ} {T : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 T) (u : Column 3 (Column n H))
    (hit : (obsX P).compLpL 2 volume u = topZeroBox ξ padY (T [] [])) :
    probe d (probe a ((obs P).compLpL 2 volume (SliceTransport.inXOrder u))) =
      probe b (cutColumn η (probe a (topZeroSlices (T [] [j,k])))) := by
  let test : PairTest η j k := ⟨ψ, hs, hc⟩
  let c : MemLp (ψ * ⇑η) 2 volume :=
    (hs.continuous.mul η.continuous).memLp_of_hasCompactSupport hc.mul_right
  have start := testObservedBox P ξ padY a d test.smooth₂.continuous test.compact₂
    flatX (fun y hy => flatY y (test.support hy)) u hit
  have transfer := externalPairRows test c jet
  refine start.trans ?_
  exact (congrArg (probe (H := H) a) transfer).trans
    ((ColumnTransport.probe_map (probe (H := H) c) a _).trans
      (ColumnTransport.probe_cut η b c _).symm)

attribute [local instance] GraphTransport.graphInner

variable (I : Q →L[ℝ] H) (J P : H →L[ℝ] H) (ξ : Cutoff n) (η : Cutoff 3)
    {q : Column 3 (Column n H)} (s : YSeed I q) (j k : Fin 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (b : MemLp ψ 2 volume) (d : MemLp (yTestDerivative k (yTestDerivative j (⇑η * ψ))) 2 volume)
local notation "V" => energyValue (n := n) I

include hs hc

/-- This identity needs only the two Y rows of the seed. No second-order
Y row in the form domain is required. -/
theorem pairScalarValue :
    let a := cutEnergy I ξ (probe (H := energyGraph n I) d (energyTransverse V s.root))
    (obsX (P.comp J)) (energyValue I a) =
      (probe (H := H) b).compLpL 2 volume
        ((obs P).compLpL 2 volume (seedColumn I J ξ η s [j,k])) := by
  intro a
  exact firstPairProbe (Q := energyGraph n I) (F := Column n Q) (H := H)
    V (A := formColumn (n := n) I) (u := q) s J P ξ η
    (cutEnergy I ξ) (cutEnergy_value I ξ) j k hs hc b d (seedColumn I J ξ η s [j,k]) rfl

/-- The measured jet need only be specified by its value on the pair.
No recovery of an unobserved derivative enters this comparison. -/
theorem pairScalarRead {T : List (Fin n) → Space n → Column 3 H} (jet : IsHilbertSobolevJet 1 T)
    (hit : (obs P).compLpL 2 volume (seedColumn I J ξ η s [j,k]) = jetColumn (T [])) :
    let a := cutEnergy I ξ (probe (H := energyGraph n I) d (energyTransverse V s.root))
    let D := probe (H := H) b
    let B := obsX (P.comp J)
    B (energyValue I a) = D.compLpL 2 volume (jetColumn (T [])) ∧
      ∀ i, B (energyGradient I i a) = D.compLpL 2 volume (jetColumn (T [i])) := by
  intro a D B
  have value : B (energyValue I a) = (obsX D) (jetColumn (T [])) := by
    rw [← hit]
    exact pairScalarValue I J P ξ η s j k hs hc b d
  exact ⟨value, measuredGradient (P.comp J) D (energyValue I a)
    (fun i => energyGradient I i a) (energyValue_gradient I a) jet value⟩

end ThermalCrystals.Ground.ColdGain
