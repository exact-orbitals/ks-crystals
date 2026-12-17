import ThermalCrystals.Ground.LiftCutoffPlateau
import ThermalCrystals.Ground.ColdColumnProbe
import ThermalCrystals.Ground.ColdSeedColumn
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftPhysicalDerivativeRows

/-! # Form derivatives on the inner Y window

The product rule needs an uncut form value only for the row being
differentiated. Its successors need form values only under the Y cutoff.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space m)) B
local notation "Word" => List (Fin 3)

/-- Lift the product rule through the injective form evaluation.
The correction vanishes on any open plateau of the outer cutoff. -/
theorem paddedFormStep (I : Q →L[ℝ] H) (inj : Function.Injective I) (padY : Cutoff 3)
    {O : Set Phys} (ho : IsOpen O) (flat : ∀ y ∈ O, padY y = 1)
    (r u : Column 3 Q) (du : Fin 3 → Column 3 Q)
    (f : Column 3 H) (df : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN f (fun i => df i))
    (raw : (obs I) r = f) (val : (obs I) u = cutColumn padY f)
    (grad : ∀ i, (obs I) (du i) = cutColumn padY (df i)) :
    let g := fun i => cutColumn (cutDeriv i padY) r + du i
    HasHilbertWeakGradientN u (fun i => g i) ∧
    ∀ i, ∀ᵐ y ∂volume, y ∈ O → g i y = du i y := by
  intro g
  constructor
  · apply weakGradient_of_injective_fiber I inj u g
    simp only [g, map_add, cutColumn_compLp, raw, val, grad]
    exact cutColumn_gradient padY f df weak
  intro i
  filter_upwards [Lp.coeFn_add (cutColumn (cutDeriv i padY) r) (du i),
    cutColumn_ae (cutDeriv i padY) r] with y add e hy
  have d := cutDeriv_eq_zero_of_plateau padY ho flat hy i
  unfold g
  rw [add, Pi.add_apply, e, d, zero_smul, zero_add]

/-- A graph state on the padded window gives the ambient probe read. -/
theorem pairStepRead {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (I : Q →L[ℝ] H) (R : E →L[ℝ] energyGraph 3 I)
    {φ : Space m → ℝ} (a : MemLp φ 2 volume) :
    let X := (energyValue (n := 3) I).comp R
    ∀ (w : energyGraph m X) {f : Column m (Column 3 H)}, energyValue X w = f →
      (obs I) (energyTransverse I (R (probe a (energyTransverse X w)))) =
        probe a f := by
  intro X w f hit
  exact (ColumnTransport.probe_map X a (energyTransverse X w)).symm.trans
    (congrArg (probe (H := Column 3 H) a) hit)

/-- Probing in X commutes with the Y cutoff. Keep the X cutoff inside
the observation until the test is known to lie on its plateau. -/
theorem probeSeedColumn {n : ℕ} (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (ξ : Cutoff n) (padY : Cutoff 3)
    {q : Column 3 (Column n H)} (s : YSeed I q)
    {φ : Space n → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (v : Word) :
    probe (H := Column 3 H) a (seedColumn I J ξ padY s v) =
      cutColumn padY (((probe (H := H) a).comp
        ((J.compLpL 2 (volume : Measure (Space n))).comp (tagCutMap (H := H) ξ))).compLpL 2
        (volume : Measure Phys)
        (receiverRow (energyValue (n := n) I) s.root s.first v)) := by
  let r : Column 3 (Column n H) := receiverRow (energyValue (n := n) I) s.root s.first v
  let D : Column n H →L[ℝ] H := probe a
  let X : Column n H →L[ℝ] Column n H := tagCutMap ξ
  let K := J.compLpL 2 (volume : Measure (Space n))
  have combine : (obs D) ((obs K) ((obs X) r)) = (obs (D.comp (K.comp X))) r :=
    (congrArg (obs D) (fiber_comp X K r)).trans (fiber_comp (K.comp X) D r)
  calc
    probe (H := Column 3 H) a (seedColumn I J ξ padY s v) =
        (obs D) (maskedReceiver J ξ padY r) := xProbeTranspose φ hx cx (maskedReceiver J ξ padY r)
    _ = cutColumn padY ((obs D) ((obs K) ((obs X) r))) :=
      cutColumn_compLp D padY ((obs K) ((obs X) r))
    _ = cutColumn padY ((obs (D.comp (K.comp X))) r) := congrArg (cutColumn (H := H) padY) combine

/-- Cut, mask and test a form column in X before evaluating it in H. -/
private theorem pairProbeLift (I : Q →L[ℝ] H) (A : Q →L[ℝ] Q) (J : H →L[ℝ] H)
    (cmp : I.comp A = J.comp I) (ξ : Cutoff m) {φ : Space m → ℝ} (a : MemLp φ 2 volume) :
    let D := (probe (H := H) a).comp ((obsX J).comp (tagCutMap ξ))
    ∃ L : Column m Q →L[ℝ] Q, ∀ f : Column 3 (Column m Q),
      (obs I) ((obs L) f) = (obs D) ((obs (obsX I)) f) := by
  intro D
  let L := (probe (H := Q) a).comp ((obsX A).comp (tagCutMap ξ))
  have act (x : Column m Q) : (D.comp (obsX I)) x = I (L x) := by
    have cut := congrArg (obsX J) (cutColumn_compLp I ξ x).symm
    have move := cut.trans (ColumnTransport.intertwine I A J cmp (cutColumn ξ x))
    exact (congrArg (probe (H := H) a) move).trans
      (ColumnTransport.probe_map I a ((obsX A) (cutColumn ξ x)))
  refine ⟨L, fun f => ?_⟩
  exact (ColumnTransport.factor (n := 3) L I (D.comp (obsX I)) act f).symm.trans
    (fiber_comp (n := 3) (obsX I) D f).symm

/-- Only the root and letters need uncut preimages. Every successor
is read under the same Y cutoff. -/
private theorem paddedReceiverSteps {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (padY : Cutoff 3) {O : Set Phys} (ho : IsOpen O) (flat : ∀ y ∈ O, padY y = 1)
    (u : Word → Column 3 Q) (V : F →L[ℝ] G) (D : G →L[ℝ] H)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ i, energyValue V (dw i) = energyGradient V i w)
    (raw : ∀ z : energyGraph 3 V, ∃ r : Column 3 Q, (obs I) r = (obs D) (energyValue V z))
    (padded : ∀ v : Word, v.length ≤ 2 →
      (obs I) (u v) = cutColumn padY ((obs D) (receiverRow V w dw v))) :
    ∃ g : Word → Fin 3 → Column 3 Q, ∀ (k : Fin 3) (v : Word), v = [] ∨ v = [k] →
      HasHilbertWeakGradientN (u v) (fun i => g v i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g v i y = u (i::v) y := by
  let R := receiverRow V w dw
  let z : Word → energyGraph 3 V
    | [] => w
    | k :: _ => dw k
  let r := fun v => (raw (z v)).choose
  refine ⟨fun v i => cutColumn (cutDeriv i padY) (r v) + u (i :: v), ?_⟩
  intro k v hv
  have short : v.length < 2 := by rcases hv with rfl | rfl <;> simp
  have row : energyValue V (z v) = R v := by rcases hv with rfl | rfl <;> rfl
  have hit : (obs I) (r v) = (obs D) (R v) :=
    (raw (z v)).choose_spec.trans (congrArg (obs D) row)
  have weak := weakGradient_fiber D (R v) (fun i => R (i :: v)) (receiverWeak V w dw read v short)
  exact paddedFormStep I inj padY ho flat (r v) (u v) (fun i => u (i :: v))
    ((obs D) (R v)) (fun i => (obs D) (R (i :: v))) weak hit
    (padded v short.le) (fun i => padded (i :: v) (Nat.succ_le_of_lt short))

/-- A single family of weak gradients for the root and every first
letter. The mask lift is needed only on their uncut form rows. -/
theorem pairProbeStep (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (A : Q →L[ℝ] Q) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (ξ : Cutoff m) (padY : Cutoff 3) {O : Set Phys} (ho : IsOpen O) (flat : ∀ y ∈ O, padY y = 1)
    {q : Column 3 (Column m H)} (s : YSeed I q)
    {φ : Space m → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume)
    (u : Word → Column 3 Q)
    (read : ∀ v : Word, v.length ≤ 2 →
      (obs I) (u v) = probe (H := Column 3 H) a (seedColumn I J ξ padY s v)) :
    ∃ g : Word → Fin 3 → Column 3 Q, ∀ (k : Fin 3) (v : Word), v = [] ∨ v = [k] →
      HasHilbertWeakGradientN (u v) (fun i => g v i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g v i y = u (i::v) y := by
  let V := energyValue (n := m) I
  let D : Column m H →L[ℝ] H := (probe (H := H) a).comp ((obsX J).comp (tagCutMap ξ))
  have raw (z : energyGraph 3 V) :
      ∃ r : Column 3 Q, (obs I) r = (obs D) (energyValue (n := 3) V z) := by
    have witness := pairProbeLift I A J cmp ξ a
    let f := formColumn (n := m) I z
    exact ⟨(obs witness.choose) f, (witness.choose_spec f).trans
      (congrArg (obs D) (formColumn_value (n := m) I z).symm)⟩
  exact paddedReceiverSteps I inj padY ho flat u V D s.root s.first s.read raw
    (fun v h => (read v h).trans (probeSeedColumn I J ξ padY s hx cx a v))

/-- A temporary cutoff drops out before testing on its plateau. -/
theorem probeOnPlateau {n : ℕ} (padY : Cutoff n) {τ : Space n → ℝ} (d : MemLp τ 2 volume)
    (flat : ∀ y ∈ tsupport τ, padY y = 1) (u : Column n H) :
    probe d (cutColumn padY u) = probe d u := by
  refine (ColumnTransport.probe_local d (cutColumn padY u) u ?_).trans (probe_apply d u).symm
  filter_upwards [cutColumn_ae padY u] with y h hy
  rw [h, flat y hy, one_smul]

/-- Pull a measured seed observation back to its Y row. The two
spectator maps retain their order, with J acting first. -/
theorem seedProbeOnPlateau {n : ℕ} (I : Q →L[ℝ] H) (J P : H →L[ℝ] H)
    (ξ : Cutoff n) (padY : Cutoff 3)
    {q : Column 3 (Column n H)} (s : YSeed I q)
    {φ : Space n → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (flat : ∀ x ∈ tsupport φ, ξ x = 1) (v : List (Fin 3)) :
    probe (H := Column 3 H) a ((obs P).compLpL 2 (volume : Measure (Space n))
      (seedColumn I J ξ padY s v)) =
      cutColumn padY (((P.comp J).comp (probe (H := H) a)).compLpL 2 (volume : Measure Phys)
        (receiverRow (energyValue (n := n) I) s.root s.first v)) := by
  let r : Column 3 (Column n H) := receiverRow (energyValue (n := n) I) s.root s.first v
  let D : Column n H →L[ℝ] H := probe a
  let X : Column n H →L[ℝ] Column n H := tagCutMap ξ
  let K := J.compLpL 2 (volume : Measure (Space n))
  let U := D.comp (K.comp X)
  have act : P.comp U = (P.comp J).comp D := by
    apply ContinuousLinearMap.ext
    intro z
    have drop : D (X z) = D z :=
      (congrArg D (tagCutMap_apply ξ z)).trans (probeOnPlateau ξ a flat z)
    exact congrArg P ((ColumnTransport.probe_map J a (X z)).trans (congrArg J drop))
  have combine : (obs P) ((obs U) r) = (obs ((P.comp J).comp D)) r :=
    (fiber_comp U P r).trans (congrArg (fun L : Column n H →L[ℝ] H => (obs L) r) act)
  let w := seedColumn I J ξ padY s v
  calc
    probe (H := Column 3 H) a ((obs P).compLpL 2 (volume : Measure (Space n)) w) =
        (obs P) (probe (H := Column 3 H) a w) := ColumnTransport.probe_map (obs P) a w
    _ = (obs P) (cutColumn padY ((obs U) r)) :=
      congrArg (obs P) (probeSeedColumn I J ξ padY s hx cx a v)
    _ = cutColumn padY ((obs P) ((obs U) r)) := cutColumn_compLp P padY ((obs U) r)
    _ = cutColumn padY ((obs ((P.comp J).comp D)) r) := congrArg (cutColumn (H := H) padY) combine

/-- The Y cutoff passes through the X test. Keep ξ on the slices
until the caller decides whether to use its plateau. -/
theorem probePairBox (ξ : Cutoff m) (η : Cutoff 3)
    {φ : Space m → ℝ} (a : MemLp φ 2 volume) (f : Space m × Phys → H)
    {z : Column m (Column 3 H)} (box : z = m1_box ξ η f) :
    probe (H := Column 3 H) a z =
      cutColumn η (probe (H := Column 3 H) a (cutColumn ξ (topZeroSlices f))) := by
  let Y : Column 3 H →L[ℝ] Column 3 H := tagCutMap η
  let u : Column m (Column 3 H) := topZeroSlices f
  have cut : z = (obsX Y) (cutColumn ξ u) := box.trans (cutColumn_compLp Y ξ u).symm
  have move := ColumnTransport.probe_map (n := m) Y a (cutColumn ξ u)
  exact (congrArg (probe (H := Column 3 H) a) cut).trans
    (move.trans (tagCutMap_apply η (probe (H := Column 3 H) a (cutColumn ξ u))))

/-- The value match used by pairRadialProbe with the same X cuts
as the witnesses of pairDriftRows. -/
theorem pairRadialRead (I : Q →L[ℝ] H) (J P : H →L[ℝ] H) (ξ : Cutoff m) (padY : Cutoff 3)
    {q : Column 3 (Column m H)} (s : YSeed I q)
    {φ : Space m → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (flat : ∀ x ∈ tsupport φ, ξ x = 1)
    {U : Fin 3 → Space m × Phys → H}
    (hit : ∀ t, (obsX (obs P)) (seedColumn I J ξ padY s [t]) = m1_box ξ padY (U t)) :
    ∀ t, cutColumn padY ((obs ((P.comp J).comp (probe (H := H) a)))
        (energyGradient (n := 3) (energyValue (n := m) I) t s.root)) =
      cutColumn padY (probe (H := Column 3 H) a (cutColumn ξ (topZeroSlices (U t)))) := by
  intro t
  let V := energyValue (n := m) I
  let D : Column m H →L[ℝ] H := (P.comp J).comp (probe (H := H) a)
  have row : receiverRow V s.root s.first [t] = energyGradient (n := 3) V t s.root :=
    s.read t
  have matchRow := congrArg (fun y : Column 3 (Column m H) => cutColumn padY ((obs D) y)) row
  have measured := seedProbeOnPlateau I J P ξ padY s hx cx a flat [t]
  exact (measured.trans matchRow).symm.trans (probePairBox ξ padY a (U t) (hit t))

/-- The inner X probe of every seed row is obtained by cutting the
padded form value. The two observations use the same representative. -/
theorem pairProbeCut (I : Q →L[ℝ] H) (J : H →L[ℝ] H) (ξ : Cutoff m) (padY η : Cutoff 3)
    (flat : ∀ y ∈ tsupport (⇑η), padY y = 1)
    {q : Column 3 (Column m H)} (s : YSeed I q)
    {φ : Space m → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (v : List (Fin 3)) {u : Column 3 Q}
    (outer : (obs I) u = probe (H := Column 3 H) a (seedColumn I J ξ padY s v)) :
    probe (H := Column 3 H) a (seedColumn I J ξ η s v) = (obs I) (cutColumn η u) := by
  let D : Column m H →L[ℝ] H := (probe (H := H) a).comp ((obsX J).comp (tagCutMap (H := H) ξ))
  let y : Column 3 H := (obs D) (receiverRow (energyValue (n := m) I) s.root s.first v)
  have read (θ : Cutoff 3) :
      probe (H := Column 3 H) a (seedColumn I J ξ θ s v) = cutColumn θ y :=
    probeSeedColumn I J ξ θ s hx cx a v
  have cut := congrArg (cutColumn (H := H) η) (outer.trans (read padY))
  exact (read η).trans ((cutColumn_compLp I η u).trans
    (cut.trans (cutColumn_plateau η padY flat y))).symm

/-- Use the tight observation of SeedReads.paddedBox. The X test
removes ξ so that the chart term uses the uncut measured slice. -/
theorem pairProbeValue (I : Q →L[ℝ] H) (B : H →L[ℝ] H) (ξ : Cutoff m) (padY : Cutoff 3)
    {φ : Space m → ℝ} (a : MemLp φ 2 volume) (flat : ∀ x ∈ tsupport φ, ξ x = 1)
    {u : Column 3 Q} {z : Column m (Column 3 H)} {f : Space m × Phys → H}
    (outer : (obs I) u = probe (H := Column 3 H) a z)
    (box : (obsX (obs B)) z = m1_box ξ padY f) :
    cutColumn padY (probe (H := Column 3 H) a (topZeroSlices f)) = (obs B) ((obs I) u) := by
  have drop := congrArg (cutColumn (H := H) padY) (probeOnPlateau ξ a flat (topZeroSlices f))
  have read := (probePairBox ξ padY a f box).trans drop
  exact read.symm.trans ((ColumnTransport.probe_map (n := m) (obs B) a z).trans
    (congrArg (obs B) outer.symm))

end ThermalCrystals.Ground.ColdGain
