import ThermalCrystals.Ground.ColdOrderedSeedSource
import ThermalCrystals.Ground.ColdPairRead
import ThermalCrystals.Ground.ColdJetContraction

/-! # The root and letter sources under one factored observation -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n p q : ℕ} {Q H F : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "Word" => List (Fin 3)
local notation "Sheet" => List (Fin n) → Word → Space n × Phys → H
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- Tighten every wide observation on the Y cutoff and its derivatives.
The last X cutoff needs the external agreement only on its own support.
The source uses only the measured weight, even when the loss also
involves a second weight. -/
theorem orderedObservedSourceBounds (hn : 2 < n) (short : 2*p < n)
    (X : F →L[ℝ] Column 3 H)
    (A T : H →L[ℝ] H) (L : Column 3 H →L[ℝ] Column 3 H)
    (factor : ∀ v, L v = (obs T) ((obs A) v)) (hT : ‖T‖ ≤ 1)
    (I : Q →L[ℝ] H) (inj : Function.Injective I) (J : H →L[ℝ] H)
    (absorb : (T.comp A).comp J = T.comp A) (χ ξ : Cutoff n) (η : Cutoff 3) (κ ζ C : ℝ)
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    {Ω : Set (Space n)} (ho : IsOpen Ω) (sub : tsupport (⇑χ) ⊆ Ω) (flat : ∀ x ∈ Ω, ξ x = 1)
    {α : Cutoff n} {β : Cutoff 3} {f : Space n × Phys → H} (s : YSeed I (topZeroBox α β f))
    {W : Sheet} {D : ℝ} (kin : IsMixedSobolevJet (p+1) 2 W) (cap : mixedJetNormSq W (p+1) 2 ≤ D^2)
    (read : SeedReads I A J α β (f := f) s (W []))
    (flatX : ∀ x ∈ tsupport (⇑ξ), α x = 1)
    {O : Set Phys} (hO : IsOpen O) (flatY : ∀ y ∈ O, β y = 1) (inside : tsupport (⇑η) ⊆ O)
    {Y Y₂ : Sheet} {E : ℝ} (src : IsMixedSobolevJet q 2 Y) (weighted : IsMixedSobolevJet p 2 Y₂)
    (size : mixedJetNormSq Y₂ p 2 ≤ E^2) {U : Set (Space n × Phys)} (meas : MeasurableSet U)
    (box : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ U)
    (eq : (fun z => T (A (Y [] [] z))) =ᵐ[volume.restrict U] Y₂ [] []) :
    SeedSourceRows I inj J χ ξ η X s (chartSourceWith I J Rₓ ζ C ξ s.root (Y [] [])) p
      (orderedRootSourceCost p χ ξ η κ ζ C D E)
      (orderedLetterSourceCost p χ ξ η κ ζ C D E) L := by
  let B := T.comp A
  have observe : L = obs B :=
    ContinuousLinearMap.ext fun v => (factor v).trans (fiber_comp A T v)
  have cost := (kin.normSq_map_le T hT).trans cap
  have tight (θ : Cutoff 3) (hθ : tsupport (⇑θ) ⊆ tsupport (⇑η)) (v : Word) (hv : v.length ≤ 2) :
      (obs B).compLpL 2 volume (seedColumn I J ξ θ s v) = m1_box ξ θ (fun z => T (W [] v z)) := by
    exact read.paddedBox T (obs B) (fun z => (fiber_comp A T z).symm) ξ θ O hO flatX flatY (hθ.trans inside) (v := v) hv
      (kin.memLp [] v (by simp) hv)
  subst L
  exact orderedSeedSourceRows (p := p) hn short I inj B J absorb χ ξ η κ ζ C Rₓ law ho sub flat s
    (kin.map_clm T) cost tight src weighted size meas box eq X

end ThermalCrystals.Ground.ColdGain
