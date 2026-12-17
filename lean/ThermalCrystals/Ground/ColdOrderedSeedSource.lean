import ThermalCrystals.Ground.ColdOrderedSourceEstimate

/-! # Apply the ordered source estimate to the measured seed

The root and its first derivatives have the same X chart. Work with an
arbitrary receiver until the radial term and the Y cutoff error have both
been estimated. Only the identification of the weak gradient needs the
physical chart.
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

variable {p q : ℕ} {Q H F : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "Joint" => Column 3 (Column n H)
local notation "Sheet" => XWord → Word → Space n × Phys → H
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- Read both corrected rows on the same receiver. The principal split is
the only step involving the physical X chart. -/
private theorem sourceRowsOfReceiver (hn : 2 < n) (short : 2*p < n)
    (B J : H →L[ℝ] H) (absorb : B.comp J = B)
    (χ ξ : Cutoff n) (η : Cutoff 3) (κ ζ C : ℝ) (flat : ∀ x ∈ tsupport (⇑χ), ξ x = 1)
    {U : Sheet} {D : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    {Y T : Sheet} {E : ℝ}
    (src : IsMixedSobolevJet q 2 Y) (weighted : IsMixedSobolevJet p 2 T)
    (size : mixedJetNormSq T p 2 ≤ E^2) {O : Set (Space n × Phys)} (meas : MeasurableSet O)
    (box : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (eq : (fun z => B (Y [] [] z)) =ᵐ[volume.restrict O] T [] [])
    (X : F →L[ℝ] Column 3 H)
    (P : Q →L[ℝ] Column n H) (M : Q →L[ℝ] Q) (cmp : P.comp M = (tagCutMap ξ).comp P)
    (u : energyGraph 3 P) (du : Fin 3 → energyGraph 3 P)
    (first : ∀ k, energyValue P (du k) = energyGradient P k u)
    (rows : ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      ∀ v : Word, v.length ≤ 2 →
        (obsX (obs B)) (SliceTransport.inXOrder (maskedReceiver J ξ θ
          (receiverRow P u du v))) = m1_box ξ θ (U [] v))
    (chart : energyGraph 3 P → (Space n × Phys → H) → Joint → Joint)
    (principal : ∀ (z : energyGraph 3 P) (w : energyGraph n X)
        (x y : Space n × Phys → H) (R G : Joint),
      let a := maskedReceiver J ξ η (energyValue P z)
      energyValue X w = SliceTransport.inXOrder a →
      (obsX (obs B)) (SliceTransport.inXOrder a) = m1_box ξ η x →
      G = chart z y ((C + ζ^2/2) • energyValue P z - R) →
      PrincipalRow B J χ ξ η κ ζ C X w x y R G) :
    let state := fun v => SliceTransport.inXOrder (maskedReceiver J ξ η (receiverRow P u du v))
    let paid := fun (z : energyGraph 3 P) (G : Joint) (cost : XWord → ℝ) =>
      let e := chartError P η (transverseMask P M (tagCutMap ξ) cmp z)
      TopZeroHasRows p (cutColumn χ ((obsX (obs B))
        (SliceTransport.inXOrder (cutColumn η G - e)))) cost
    (∀ w : energyGraph n X, energyValue X w = state [] →
      paid u (chart u (Y [] []) (principalSecondTag P ζ C u))
        (orderedRootSourceCost p χ ξ η κ ζ C D E)) ∧
    ∀ (k : Fin 3) (G : Joint), G = chart (du k) (Y [] [k]) (m1YForceDerivative P ζ C du k) →
      ∀ w : energyGraph n X, energyValue X w = state [k] →
        paid (du k) G (orderedLetterSourceCost p χ ξ η κ ζ C D E) := by
  intro state paid
  have onBox := rows η (Subset.refl _)
  have errors := orderedYErrors (n := n) (p := p) (Q := Q) (H := H)
    B J absorb ξ η jet cap P M cmp u du first rows
  have estimate := sourceRowsAt (n := n) (p := p) (q := q) (H := H) (F := F)
    hn short B J χ ξ η κ ζ C jet cap src weighted size meas box eq X
  constructor
  · intro w hit
    let R : Joint := ∑ t : Fin 3, secondTagDriftMap ζ t [] (energyGradient P t u)
    let G := chart u (Y [] []) (principalSecondTag P ζ C u)
    have same := congrArg (chart u (Y [] [])) (rootPrincipalValue P ζ C u)
    have row := principal u w (U [] []) (Y [] []) R G hit (onBox [] (by decide)) same
    exact estimate [] (by decide) w R _ G row
      (rootSourceRadialRows J B χ ξ η flat jet cap P u du onBox first ζ) errors.1
  · intro k G same w hit
    let R : Joint := ∑ t : Fin 3, m1DriftStep P ζ t k (du t)
    have row := principal (du k) w (U [] [k]) (Y [] [k]) R G hit (onBox [k] (by simp)) same
    exact estimate [k] (by simp) w R _ G row
      (letterSourceRadialRows J B χ ξ η flat jet cap P u du onBox ζ k) (errors.2 k)

/-- Both bounds for one observed window. The weak gradient may be supplied
by any tensor law for the same root source. -/
def SeedSourceRows (I : Q →L[ℝ] H) (inj : Function.Injective I) (J : H →L[ℝ] H)
    (χ ξ : Cutoff n) (η : Cutoff 3) (X : F →L[ℝ] Column 3 H)
    {u₀ : Joint} (s : YSeed I u₀) (G : Joint) (p : ℕ)
    (rootCost letterCost : XWord → ℝ) (L : Column 3 H →L[ℝ] Column 3 H) : Prop :=
    (∀ w : energyGraph n X, energyValue X w = seedColumn I J ξ η s [] →
      CorrectedSourceRows I inj χ ξ η L p s.root G
        rootCost) ∧
    ∀ dG : Fin 3 → Joint, HasHilbertWeakGradientN G (fun j => dG j) →
    ∀ (k : Fin 3) (w : energyGraph n X), energyValue X w = seedColumn I J ξ η s [k] →
      CorrectedSourceRows I inj χ ξ η L p (s.first k) (dG k)
        letterCost

/-- One observation of the seed pays for the root and all first letters.
Uniqueness identifies the derivative in the supplied tensor equation. -/
theorem orderedSeedSourceRows
    (hn : 2 < n) (short : 2*p < n)
    (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B J : H →L[ℝ] H) (absorb : B.comp J = B)
    (χ ξ : Cutoff n) (η : Cutoff 3) (κ ζ C : ℝ)
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω)
    (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    {u₀ : Joint} (s : YSeed I u₀) {U : Sheet} {D : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ D^2)
    (read : ∀ θ : Cutoff 3, tsupport (⇑θ) ⊆ tsupport (⇑η) →
      ∀ v : Word, v.length ≤ 2 →
        (obsX (obs B)) (seedColumn I J ξ θ s v) = m1_box ξ θ (U [] v))
    {Y T : Sheet} {E : ℝ}
    (src : IsMixedSobolevJet q 2 Y) (weighted : IsMixedSobolevJet p 2 T)
    (size : mixedJetNormSq T p 2 ≤ E^2) {O : Set (Space n × Phys)} (meas : MeasurableSet O)
    (box : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (eq : (fun z => B (Y [] [] z)) =ᵐ[volume.restrict O] T [] [])
    (X : F →L[ℝ] Column 3 H) :
    SeedSourceRows I inj J χ ξ η X s (chartSourceWith I J Rₓ ζ C ξ s.root (Y [] [])) p
      (orderedRootSourceCost p χ ξ η κ ζ C D E)
      (orderedLetterSourceCost p χ ξ η κ ζ C D E) (obs B) := by
  have rows := sourceRowsOfReceiver (n := n) (p := p) (q := q) (Q := energyGraph n I) (H := H) (F := F)
    hn short B J absorb χ ξ η κ ζ C (fun x h => flat x (sub h))
    jet cap src weighted size meas box eq X
    (energyValue (n := n) I) (tagCutEnergyMap I inj ξ) (sourceCutCompat I inj ξ)
    s.root s.first s.read read (rowChartSourceWith I J Rₓ ξ)
    (principalRowAt (n := n) (Q := Q) (H := H) (F := F)
      hn I B J χ ξ η κ ζ C Rₓ law ho sub flat X)
  refine ⟨rows.1, ?_⟩
  intro dG weak k
  have canonical := rootChartGradientWith (m := n) (p := q) I inj J Rₓ ζ C ξ s src
  have unique := GraphTransport.gradient_eq (n := 3) (H := Column n H) (df := dG)
    weak canonical rfl k
  exact rows.2 k (dG k) unique

end ThermalCrystals.Ground.ColdGain
