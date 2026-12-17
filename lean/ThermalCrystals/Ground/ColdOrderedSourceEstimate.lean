import ThermalCrystals.Ground.ColdOrderedPrincipal
import ThermalCrystals.Ground.ColdOrderedSourceRows
import ThermalCrystals.Ground.ColdOrderedYError
import ThermalCrystals.Ground.ColdOrderedSourceRadial
import ThermalCrystals.Ground.ColdRootSource

/-! # The localized ordinary source at the root and all first letters

A single measured jet of order (p+1, 2) supplies the X drift, the Y
radial term, and the Y localization error. The weighted external jet
only needs order (p, 2). The last X commutator enters at localization.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ}
local notation "XWord" => List (Fin n)
local notation "Word" => List (Fin 3)

def orderedRootSourceCost (p : ℕ) (χ ξ : Cutoff n) (η : Cutoff 3)
    (κ ζ C D E : ℝ) : XWord → ℝ :=
  orderedSourceCost p χ ξ η κ ζ C D E (orderedCutCost p χ (rootRadialCost ξ η ζ D))

/-- Maximize only the part of the cost that depends on the letter. -/
def orderedLetterSourceCost (p : ℕ) (χ ξ : Cutoff n) (η : Cutoff 3)
    (κ ζ C D E : ℝ) : XWord → ℝ :=
  orderedSourceCost p χ ξ η κ ζ C D E
    (fun v => ⨆ k : Fin 3, orderedCutCost p χ (pairDriftCost ξ η ζ D k) v)

variable {p q : ℕ} {Q H F : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "Joint" => Column 3 (Column n H)
local notation "Sheet" => XWord → Word → Space n × Phys → H
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

private theorem sourceOrderHit {a : Joint} {x : Column n (Column 3 H)}
    (hit : x = SliceTransport.inXOrder a) : x = sourceOrder a := hit

variable (hn : 2 < n) (short : 2*p < n)
    (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B J : H →L[ℝ] H) (absorb : B.comp J = B)
    (χ ξ : Cutoff n) (η : Cutoff 3) (κ ζ C : ℝ)
local notation "V" => energyValue (n := n) I
local notation "K" => tagCutEnergyMap I inj ξ

section

variable {U : List (Fin n) → List (Fin 3) → Space n × Phys → H} {D : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    {Y T : List (Fin n) → List (Fin 3) → Space n × Phys → H} {E : ℝ}
    (src : IsMixedSobolevJet q 2 Y) (weighted : IsMixedSobolevJet p 2 T)
    (size : mixedJetNormSq T p 2 ≤ E^2) {O : Set (Space n × Phys)} (meas : MeasurableSet O)
    (box : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (eq : (fun z => B (Y [] [] z)) =ᵐ[volume.restrict O] T [] [])
    (X : F →L[ℝ] Column 3 H)

include hn short jet cap src weighted size meas box eq in
/-- At a fixed word the external column uses the final box. The motion
still uses the wider X window, read from the measured graph value. -/
private theorem boxSourceRows (shift : ℝ) (v : Word) (hv : v.length ≤ 2)
    (w : energyGraph n X)
    (observed : (obsX (obs B)) (energyValue X w) = m1_box ξ η (U [] v)) :
    TopZeroHasRows p ((obsX (obs B)) (sourceOrder (topZeroBox χ η (Y [] v))))
      (topZeroBoxCost χ η |E|) ∧
    TopZeroHasRows p (m1ModeOrdinary X (obs B) w κ shift)
      (orderedDriftCost p κ shift (topZeroBoxCost ξ η |D|)) :=
  ⟨externalSourceRows B χ η src weighted size meas box eq v hv,
    orderedBoxDriftRows (p := p) hn short ξ η X (obs B) w κ shift jet cap v hv observed⟩

/-- Evaluate the X cutoff once, before introducing the outer Y graph. -/
theorem sourceCutCompat :
    (V).comp K = (tagCutMap ξ).comp (V) :=
  ContinuousLinearMap.ext fun z => cutEnergy_value I ξ z

include absorb jet cap in
/-- Both errors come from one family of receiver rows. Select the letters
before specializing the inner space to the X energy graph. -/
theorem orderedYErrors (P : Q →L[ℝ] Column n H)
    (M : Q →L[ℝ] Q) (cmp : P.comp M = (tagCutMap ξ).comp P)
    (u : energyGraph 3 P) (du : Fin 3 → energyGraph 3 P)
    (first : ∀ k, energyValue P (du k) = energyGradient P k u)
    (rows : ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      ∀ v : Word, v.length ≤ 2 →
        (obsX (obs B)) (SliceTransport.inXOrder (maskedReceiver J ξ θ
          (receiverRow P u du v))) = m1_box ξ θ (U [] v)) :
    let paid := fun z : energyGraph 3 P =>
      TopZeroHasRows (p+1) ((obsX (obs B)) (sourceOrder
        (chartError P η (transverseMask P M (tagCutMap ξ) cmp z)))) (topZeroYErrorCost ξ η |D|)
    paid u ∧ ∀ k, paid (du k) := by
  intro paid
  have bound := orderedYError (n := n) (F := Q) (H := H) (p := p+1)
    P B J absorb ξ η (receiverRow P u du) jet cap rows M cmp
  exact ⟨bound u [] (by decide) rfl (fun j => (first j).symm),
    fun k => bound (du k) [k] (by simp) rfl (fun _ => rfl)⟩

/-- The wide box reads the state. The final box reads the principal
source as the sum of the external and motion terms minus the radial term. -/
def PrincipalRow (w : energyGraph n X) (u y : Space n × Phys → H)
    (R G : Joint) : Prop :=
  let observe := fun t : Joint => (obsX (obs B)) (sourceOrder t)
  (obsX (obs B)) (energyValue X w) = m1_box ξ η u ∧
    cutColumn χ (observe (cutColumn η G)) =
      observe (topZeroBox χ η y) + cutColumn χ (m1ModeOrdinary X (obs B) w κ (C + ζ^2/2)) -
      cutColumn χ (observe (cutColumn η ((obsX J).compLpL 2 volume R)))

end

include hn in
/-- Identify the physical representative before estimating any rows. -/
theorem principalRowAt
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    (X : F →L[ℝ] Column 3 H)
    (z : energyGraph 3 V) (w : energyGraph n X)
    (u y : Space n × Phys → H) (R G : Joint) :
    let a := maskedReceiver J ξ η (energyValue V z)
    energyValue X w = SliceTransport.inXOrder a →
    (obsX (obs B)) (SliceTransport.inXOrder a) = m1_box ξ η u →
    G = rowChartSourceWith I J Rₓ ξ z y ((C + ζ^2/2) • energyValue V z - R) →
    PrincipalRow B J χ ξ η κ ζ C X w u y R G := by
  intro a hit measured same
  have split := orderedPrincipalSplit (n := n) (Q := Q) (H := H) (E := F)
    I J B χ ξ η κ (C + ζ^2/2) hn Rₓ law ho sub flat z X w
    (sourceOrderHit (a := a) (x := energyValue X w) hit) y R
  let observe := fun t : Joint => cutColumn χ ((obsX (obs B)) (sourceOrder (cutColumn η t)))
  exact ⟨(congrArg (obsX (obs B)) hit).trans measured, (congrArg observe same).trans split⟩

include hn short in
/-- Once both readings are known the estimate only needs the X state,
the radial bound, and the Y chart error. -/
theorem sourceRowsAt
    {U : Sheet} {D : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    {Y T : Sheet} {E : ℝ}
    (src : IsMixedSobolevJet q 2 Y) (weighted : IsMixedSobolevJet p 2 T)
    (size : mixedJetNormSq T p 2 ≤ E^2) {O : Set (Space n × Phys)} (meas : MeasurableSet O)
    (box : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (eq : (fun z => B (Y [] [] z)) =ᵐ[volume.restrict O] T [] [])
    (X : F →L[ℝ] Column 3 H)
    (v : Word) (hv : v.length ≤ 2)
    (w : energyGraph n X) (R e G : Joint) {r : XWord → ℝ}
    (row : PrincipalRow B J χ ξ η κ ζ C X w (U [] v) (Y [] v) R G)
    (radial : TopZeroHasRows p (cutColumn χ ((obsX (obs B)) (sourceOrder
      (cutColumn η ((obsX J).compLpL 2 volume R))))) r)
    (error : TopZeroHasRows (p+1) ((obsX (obs B)) (sourceOrder e)) (topZeroYErrorCost ξ η |D|)) :
    TopZeroHasRows p (cutColumn χ ((obsX (obs B)) (SliceTransport.inXOrder (cutColumn η G - e))))
      (orderedSourceCost p χ ξ η κ ζ C D E r) := by
  have rows := boxSourceRows (n := n) (p := p) (q := q) (H := H) (F := F)
    hn short B χ ξ η κ jet cap src weighted size meas box eq X (C + ζ^2/2) v hv w row.1
  let observe := fun t : Joint => (obsX (obs B)) (sourceOrder t)
  exact lowerSourceColumns (n := n) (p := p) (H := H) B χ ξ η κ ζ C D E
    (a := observe (topZeroBox χ η (Y [] v))) (b := m1ModeOrdinary X (obs B) w κ (C + ζ^2/2))
    (z := cutColumn χ (observe (cutColumn η ((obsX J).compLpL 2 volume R))))
    (r := r) (e := e) (g := G) rows.1 rows.2 radial error row.2

local notation:max "sourceError" z:max =>
  chartError V η (transverseMask (n := 3) V K (tagCutMap ξ) (sourceCutCompat I inj ξ) z)

/-- Subtract the Y chart error at the X-cut receiver state, observe in
X order, and apply the final X cutoff to the corrected column. -/
def CorrectedSourceRows (L : Column 3 H →L[ℝ] Column 3 H) (order : ℕ) (z : energyGraph 3 V) (G : Joint)
    (cost : XWord → ℝ) : Prop :=
  TopZeroHasRows order (cutColumn χ ((obsX L)
    (SliceTransport.inXOrder (cutColumn η G - sourceError z)))) cost

end ThermalCrystals.Ground.ColdGain
