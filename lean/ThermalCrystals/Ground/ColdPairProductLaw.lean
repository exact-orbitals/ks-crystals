import ThermalCrystals.Ground.ColdPairRoot
import ThermalCrystals.Ground.ColdPairOrdinary
import ThermalCrystals.Ground.ColdPairStep
import ThermalCrystals.Ground.LiftColumnEvaluation
import ThermalCrystals.Ground.ColdObservedJet
import ThermalCrystals.Ground.LiftModeTensor
import ThermalCrystals.Ground.LiftProbeGate

/-! # The product equation on a Hilbert chart

The principal identity is the only input about differentiation of the
coefficient. The padded state supplies both the ordinary response and
the three lower columns in the form test.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {m : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space m)) B
local notation "IdH" => ContinuousLinearMap.id ℝ H
local notation "Word" => List (Fin 3)
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- On a single chart test the form sees the gate twice. The graph
representing the test on the right sees the gate once. -/
private theorem gatedTestPair (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (R : E ≃L[ℝ] energyGraph 3 I)
    (represents : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B (R u) (R v))
    (A : E →L[ℝ] E) (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (gate : I.comp C = P.comp I)
    {τ : Phys → ℝ} (st : ContDiff ℝ ∞ τ) (ct : HasCompactSupport τ) (θ : Q) (u : E) :
    let L := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    let z := R.symm (yGraphTest I τ st ct θ)
    L.comp A = (obs P).comp L →
      R (A z) = yGraphTest I τ st ct (C θ) ∧
      inner ℝ u (A (A z)) = secondTagVaryingPair I B (R u) (yGraphTest I τ st ct (C (C θ))) := by
  intro L z cmp
  have tests := pairProbeGate I inj R A C P gate st ct θ cmp
  exact ⟨tests.1, (represents u (A (A z))).trans
    (congrArg (secondTagVaryingPair I B (R u)) tests.2)⟩

/-- Add the chart term and subtract the three ordered form terms.
Both first-order contributions remain when the indices coincide. -/
private def pairCorrection (I : Q →L[ℝ] H) (η : Cutoff 3)
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (h : Column 3 H) (u uj uk : Column 3 Q) (t : energyGraph 3 I) (x : ℝ) : ℝ :=
  let a := energyTransverse I t
  x + inner ℝ h (m1ChartTest I η t) -
    inner ℝ (secondTagFormAction B₂ u) a -
    inner ℝ (secondTagFormAction Bk uj) a -
    inner ℝ (secondTagFormAction Bj uk) a

/-- Assemble one ordered test after probing in X. The root equation,
the ordinary response and the principal identity share the same test.
Only values in the chart and its two column spaces are needed here. -/
private theorem chartProductPair (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B₀ B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (R : E ≃L[ℝ] energyGraph 3 I)
    (represents : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B₀ (R u) (R v))
    (A : E →L[ℝ] E) (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (gate : I.comp C = P.comp I)
    {η : Cutoff 3} {j k : Fin 3} (test : PairTest η j k) (θ : Q)
    (w r : E) (G : Column 3 H) (ordinary : energyGraph 3 I → ℝ)
    (h h' : Column 3 H) (W : Word → Column 3 Q) (u uj uk : Column 3 Q)
    (chart : h' = h) (base : u = W []) (first : uj = W [j]) (second : uk = W [k]) :
    let L := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    let t := yGraphTest I test.ψ test.smooth test.compact (C θ)
    L.comp A = (obs P).comp L →
    (∀ z, inner ℝ r (A (A z)) = inner ℝ G (L (A z))) →
    inner ℝ G (energyValue I (yGraphTest I test.τ test.smooth₂ test.compact₂ (C θ))) =
      ordinary t →
    secondTagVaryingPair I B₀ (R w) (yGraphTest I test.ψ test.smooth test.compact (C (C θ))) =
      pairCorrection I η B₂ Bk Bj h (W []) (W [j]) (W [k]) t
        (secondTagVaryingPair I B₀ (R r) (yGraphTest I test.τ test.smooth₂ test.compact₂ (C (C θ)))) →
    let z := R.symm (yGraphTest I test.ψ test.smooth test.compact θ)
    let v := R (A z)
    inner ℝ w (A (A z)) = pairCorrection I η B₂ Bk Bj h' u uj uk v (ordinary v) := by
  intro L t cmp root response principal
  subst h' u uj uk
  obtain ⟨one, graph⟩ := gatedTestPair I inj B₀ R represents A C P gate
    test.smooth test.compact θ w cmp
  obtain ⟨once, twice⟩ := gatedTestPair I inj B₀ R represents A C P gate
    test.smooth₂ test.compact₂ θ r cmp
  let z₀ := R.symm (yGraphTest I test.τ test.smooth₂ test.compact₂ θ)
  have evaluated := congrArg (fun x : energyGraph 3 I => inner ℝ G (energyValue I x)) once
  have tested := twice.symm.trans ((root z₀).trans (evaluated.trans response))
  let correct := pairCorrection I η B₂ Bk Bj h (W []) (W [j]) (W [k])
  exact (graph.trans principal).trans ((congrArg (correct t) tested).trans
    (congrArg (fun v => correct v (ordinary v)) one.symm))

/-- Transferring the ordered pair of derivatives to the root test gives
one chart term and three form terms. Only the root and [k] need weak
derivatives. The first-order contributions remain separate for j = k. -/
def PairPrincipalLaw (I : Q →L[ℝ] H)
    (B₀ B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (padY η : Cutoff 3) (j k : Fin 3) (O : Set Phys) : Prop :=
  ∀ (f : Word → Column 3 Q) (g : Word → Fin 3 → Column 3 Q),
    (∀ v : Word, v = [] ∨ v = [k] →
      HasHilbertWeakGradientN (f v) (fun i => g v i) ∧
      ∀ i, ∀ᵐ y ∂volume, y ∈ O → g v i y = f (i::v) y) →
    ∀ root : energyGraph 3 I, energyTransverse I root = f [] →
    ∀ w : energyGraph 3 I, energyTransverse I w = cutColumn η (f [j,k]) →
    ∀ h : Column 3 H, cutColumn padY h = (obs P) ((obs I) (f [j,k])) →
    ∀ (test : PairTest η j k) (θ : Q),
    let W := fun v => (obs C) (cutColumn η (f v))
    let t := yGraphTest I test.ψ test.smooth test.compact (C θ)
    let a := energyTransverse I t
    secondTagVaryingPair I B₀ w (yGraphTest I test.ψ test.smooth test.compact (C (C θ))) =
      secondTagVaryingPair I B₀ root (yGraphTest I test.τ test.smooth₂ test.compact₂ (C (C θ))) +
      inner ℝ h (m1ChartTest I η t) -
      inner ℝ (secondTagFormAction B₂ (W [])) a -
      inner ℝ (secondTagFormAction Bk (W [j])) a -
      inner ℝ (secondTagFormAction Bj (W [k])) a

/-- A single X test reads the padded family and its inner cut. The
principal identity and every lower-form reading use the same rows W. -/
private theorem seedPrincipal (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B₀ B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (R : E →L[ℝ] energyGraph 3 I)
    (J : H →L[ℝ] H) (J' : Q →L[ℝ] Q) (smooth : I.comp J' = J.comp I)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (lift : (obs I).comp (obs C) = (obs P).comp (obs I))
    (ξ : Cutoff m) (padY η : Cutoff 3)
    {O : Set Phys} (hO : IsOpen O) (flatY : ∀ y ∈ O, padY y = 1) (sub : tsupport (⇑η) ⊆ O)
    {q : Column 3 (Column m H)} (s : YSeed I q)
    {φ : Space m → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (e : MemLp φ 2 volume) (fx : ∀ x ∈ tsupport φ, ξ x = 1)
    {j k : Fin 3} (test : PairTest η j k) (θ : Q) (U : Space m × Phys → H) :
    let L := (energyValue (n := 3) I).comp R
    let padded := seedColumn I J ξ padY s
    let row := seedColumn I J ξ η s
    let D := probe (H := Column 3 H) e
    let state := fun z : energyGraph m L => R (probe (H := E) e (energyTransverse L z))
    let t := yGraphTest I test.ψ test.smooth test.compact (C θ)
    (obsX (obs P)) (padded [j,k]) = m1_box ξ padY U →
    ∀ (r : Word → energyGraph m L) (w : energyGraph m L),
    (∀ v : Word, v.length ≤ 2 → energyValue L (r v) = padded v) →
    energyValue L w = row [j,k] →
    PairPrincipalLaw I B₀ B₂ Bk Bj C P padY η j k O →
    let W := fun v => (obs C) (cutColumn η (energyTransverse I (state (r v))))
    (∀ (v : Word), v.length ≤ 2 → ∀ z : Column m (Column 3 Q),
      (obsX (obs I)) z = (obsX (obs P)) (row v) → probe (H := Column 3 Q) e z = W v) ∧
    secondTagVaryingPair I B₀ (state w) (yGraphTest I test.ψ test.smooth test.compact (C (C θ))) =
      pairCorrection I η B₂ Bk Bj (D (topZeroSlices U)) (W []) (W [j]) (W [k]) t
        (secondTagVaryingPair I B₀ (state (r []))
          (yGraphTest I test.τ test.smooth₂ test.compact₂ (C (C θ)))) := by
  intro L padded row D state t measured r w states narrow principal W
  let f := fun v => energyTransverse I (state (r v))
  have outer (v : Word) (hv : v.length ≤ 2) : (obs I) (f v) = D (padded v) :=
    pairStepRead I R e (r v) (states v hv)
  have cut (v : Word) (hv : v.length ≤ 2) : D (row v) = (obs I) (cutColumn η (f v)) :=
    pairProbeCut I J ξ padY η (fun y h => flatY y (sub h)) s hx cx e v (outer v hv)
  constructor
  · intro v hv z hz
    exact ColumnTransport.probe_lift I inj C P lift e (cut v hv) hz
  have read : energyTransverse I (state w) = cutColumn η (f [j,k]) :=
    ColumnTransport.injective I inj ((pairStepRead I R e w narrow).trans (cut [j,k] (by simp)))
  obtain ⟨grad, step⟩ := pairProbeStep I inj J' J smooth ξ padY hO flatY s hx cx e f outer
  have value := pairProbeValue I P ξ padY e fx (u := f [j,k]) (z := padded [j,k]) (f := U)
    (outer [j,k] (by simp)) measured
  exact principal f grad (step k) (state (r [])) rfl (state w) read
    (D (topZeroSlices U)) value test θ

/-- The ordered pair equation on the inner window. The root equation
uses the padded window. The three lower columns supply the flux, including
both first-order contributions when the two letters coincide. -/
def ModeTensorOnWindow (I : Q →L[ℝ] H)
    (B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (R : E ≃L[ℝ] energyGraph 3 I) (J : H →L[ℝ] H) (A : E →L[ℝ] E)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H)
    (ξ : Cutoff m) (padY η : Cutoff 3) (κ ζ offset : ℝ)
    (Rₓ : energyGraph m I →L[ℝ] Column m H) (j k : Fin 3) (Ω : Set (Space m)) : Prop :=
    ∀ {q : Column 3 (Column m H)} (s : YSeed I q) (v : energyGraph 3 (energyValue (n := m) I))
    (y : Space m × Phys → H) {p : ℕ} {Y₁ : List (Fin m) → Word → Space m × Phys → H},
    IsMixedSobolevJet p 2 Y₁ →
    ∀ (U : Word → Space m × Phys → H) (g : Fin 3 → Column m (energyGraph 3 IdH)),
    (∀ t, (obsX (energyValue (n := 3) IdH)) (g t) =
      cutColumn ξ (topZeroSlices (U [t]))) →
    let L := (energyValue (n := 3) I).comp R.toContinuousLinearMap
    let row := seedColumn I J ξ η s
    let padded := seedColumn I J ξ padY s
    let G := cutColumn padY (chartSourceWith I J Rₓ ζ offset ξ s.root y) - chartError (energyValue (n := m) I) padY v
    L.comp A = (obs P).comp L →
    (obs I).comp (obs C) = (obs P).comp (obs I) →
    (obsX P).compLpL 2 volume (topZeroBox ξ padY y) = topZeroBox ξ padY (Y₁ [] []) →
    (∀ v : Word, v.length ≤ 2 → (obs P).compLpL 2 volume (padded v) = m1_box ξ padY (U v)) →
    ∀ (r : Word → energyGraph m L) (w : energyGraph m L),
      (∀ v : Word, v.length ≤ 2 → energyValue L (r v) = padded v) →
      energyValue L w = row [j,k] →
      M1ReceiverXTensor L A Ω (r []) ((obs P).compLpL 2 volume (SliceTransport.inXOrder G)) 0 →
      let lower := fun (v : Word) (z : Column m (Column 3 Q)) =>
        (obs I).compLpL 2 volume z = (obs P).compLpL 2 volume (row v)
      ∀ u uj uk, lower [] u → lower [j] uj → lower [k] uk →
        let d := pairDriftColumn ζ k g
        let h := cutColumn ξ (topZeroSlices (U [j,k]))
        M1ReceiverXTensor L A Ω w
          ((tagCutMap η).compLpL 2 volume (topZeroSlices (Y₁ [] [j,k])) +
            (m1ModeOrdinary L (obs P) w κ (offset + ζ^2/2) +
              (tagCutMap (cutDeriv j η)).compLpL 2 volume d))
          (m1ModeFlux I R η j d h B₂ Bk Bj u uj uk)

/-- Test the ordered product by transferring the two Y derivatives
to the root equation. Keep the two first-order terms when j = k. -/
theorem pairProductOfPrincipal (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B₀ B₂ Bk Bj : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (R : E ≃L[ℝ] energyGraph 3 I)
    (represents : ∀ u v : E, inner ℝ u v = secondTagVaryingPair I B₀ (R u) (R v))
    (J : H →L[ℝ] H) (J' : Q →L[ℝ] Q) (smooth : I.comp J' = J.comp I)
    (A : E →L[ℝ] E)
    (C : Q →L[ℝ] Q) (P : H →L[ℝ] H) (gate : I.comp C = P.comp I)
    (sym : P.toLinearMap.IsSymmetric)
    (ξ : Cutoff m) (padY η : Cutoff 3) (κ ζ offset : ℝ) (hm : 2 < m)
    (Rₓ : energyGraph m I →L[ℝ] Column m H)
    (law : ∀ v : energyGraph m I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    (j k : Fin 3)
    {Ω : Set (Space m)} {O : Set Phys} (ho : IsOpen Ω) (flatX : ∀ x ∈ Ω, ξ x = 1)
    (hO : IsOpen O) (flatY : ∀ y ∈ O, padY y = 1)
    (sub : tsupport (⇑η) ⊆ O)
    (principalLaw : PairPrincipalLaw I B₀ B₂ Bk Bj C P padY η j k O) :
    ModeTensorOnWindow I B₂ Bk Bj R J A C P ξ padY η κ ζ offset Rₓ j k Ω := by
  intro q s v y p Y₁ source U g radial L row padded G cmp lift box measured
    r w states narrow root lower u uj uk hu hj hk d h
  -- Read one jet in two ways. The tensor uses the graph state and the
  -- scalar product test uses the seed column on the inner window.
  refine (observedEnergyJet L (obs P) w).elim fun T observed => ?_
  have jet := observed.1
  have value := observed.2
  have hit := value
  rw [narrow] at hit
  have symmetric := symmetric_column_pair (n := 3) P sym
  refine m1_mode_tensor hm κ (offset + ζ^2/2) I R A (obs P) symmetric η j Ω
    (Y₁ [] [j,k]) d h B₂ Bk Bj u uj uk jet cmp w value ?_
  intro φ hx cx supported e ψ hs hc θ
  have fx : ∀ x ∈ tsupport φ, ξ x = 1 := fun x h => flatX x (supported h)
  let test : PairTest η j k := ⟨ψ, hs, hc⟩
  have rows := seedPrincipal I inj B₀ B₂ Bk Bj R.toContinuousLinearMap
    J J' smooth C P lift ξ padY η hO flatY sub s hx cx e fx test θ (U [j,k])
    (measured [j,k] (by simp)) r w states narrow principalLaw
  have same := pairRadialRead I J P ξ padY s hx cx e fx (U := fun t => U [t])
    (fun t => measured [t] (by simp))
  have ordinary := pairOrdinaryProbe I inj J P ξ padY η κ ζ offset hm Rₓ law j k s v L (r [])
    (states [] (by simp)) jet hit y source box (fun t => cutColumn ξ (topZeroSlices (U [t])))
    g radial ho flatX hO flatY sub hx cx e supported same test (C θ)
  let F := (obs P).compLpL 2 volume (SliceTransport.inXOrder G)
  let D := probe (H := Column 3 H) e
  let response := D F - (1/2 : ℝ) • (obs P) (xProbeKinetic L φ hx cx (r []))
  let terms := fun t : energyGraph 3 I =>
    inner ℝ (D (topZeroSlices (Y₁ [] [j,k]))) (cutColumn η (energyValue I t)) +
    inner ℝ (m1ModeKinetic κ (offset + ζ^2/2) T φ) (energyValue I t) +
    inner ℝ (D d) (energyGradient I j (cutEnergy I η t))
  let z := topZeroSlices (U [j,k])
  let E₀ := probe (H := E) e
  let Q₀ := probe (H := Column 3 Q) e
  let W := fun v => (obs C) (cutColumn η (energyTransverse I (R (E₀ (energyTransverse L (r v))))))
  have form := rows.1
  exact chartProductPair I inj B₀ B₂ Bk Bj R represents A C P gate test θ
    (E₀ (energyTransverse L w)) (E₀ (energyTransverse L (r []))) response terms
    (D z) (D (cutColumn ξ z)) W (Q₀ u) (Q₀ uj) (Q₀ uk)
    (probeOnPlateau ξ e fx z) (form [] (by simp) u hu) (form [j] (by simp) uj hj)
    (form [k] (by simp) uk hk) cmp
    (probeRootResponse (Q := E) (H := Column 3 H) L A (obs P)
      symmetric cmp hx cx supported (r []) F root)
    ordinary rows.2

end ThermalCrystals.Ground.ColdGain
