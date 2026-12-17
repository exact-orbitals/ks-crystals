import ThermalCrystals.Ground.ColdPairKinetic
import ThermalCrystals.Ground.ColdPairXDrift
import ThermalCrystals.Ground.LiftModeTerms

/-! # The X response of the ordered pair

The same root test determines the value for the drift, the first gradients
for the kinetic integral and the scalar shift. Only one observed row is needed.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff
namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

/-- Combine the two observations on columns. This keeps the cutoff
and the kinetic sign independent of the graphs realizing the pair. -/
private theorem responseOfProbes (B : H →L[ℝ] H) (D : E →L[ℝ] H) (ξ : Cutoff n)
    {φ : Space n → ℝ} (a : MemLp φ 2 volume) (flat : ∀ x ∈ tsupport φ, ξ x = 1)
    {x : Column n H} {y : H} {u v : E}
    (drift : probe a (B.compLpL 2 volume (cutColumn ξ x)) = D u)
    (kinetic : y = D v) :
    B (probe a x) - (1/2 : ℝ) • y = D (u - (1/2 : ℝ) • v) := by
  rw [ColumnTransport.probe_map, probeOnPlateau ξ a flat] at drift
  rw [drift, kinetic, map_sub, map_smul]

/-- Transfer the ordinary X part, with the kinetic integral on the right of
the physical equation. The shift c accounts for the Y gauge. -/
theorem pairXResponse (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (J P : H →L[ℝ] H) (ξ : Cutoff n) (padY η : Cutoff 3) (κ c : ℝ) (hn : 2 < n)
    (Rₓ : energyGraph n I →L[ℝ] Column n H)
    (law : ∀ v : energyGraph n I, ⇑(Rₓ v) =ᵐ[volume] fun x =>
      axisPoint κ 0 x (energyValue I v x) (fun i => energyGradient I i v x))
    (j k : Fin 3)
    {q : Column 3 (Column n H)} (s : YSeed I q)
    (X : E →L[ℝ] Column 3 H) (r : energyGraph n X)
    (root : energyValue X r = seedColumn I J ξ padY s [])
    {T : List (Fin n) → Space n → Column 3 H} (jet : IsHilbertSobolevJet 1 T)
    (hit : (obs P).compLpL 2 volume (seedColumn I J ξ η s [j,k]) = jetColumn (T []))
    {Ω : Set (Space n)} (ho : IsOpen Ω) (flatX : ∀ x ∈ Ω, ξ x = 1)
    {φ : Space n → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (sub : tsupport φ ⊆ Ω)
    (p : PairTest η j k)
    (flatY : ∀ y ∈ tsupport (⇑η), padY y = 1) :
    let z := probe p.mem₂ (energyTransverse (energyValue (n := n) I) s.root)
    (P.comp J) (probe a (Rₓ z + c • energyValue I z)) -
        (1/2 : ℝ) • probe p.mem₂ ((obs P) (xProbeKinetic X φ hx cx r)) =
      probe p.mem (m1ModeKinetic κ c T φ) := by
  intro z
  have rows := pairScalarRead I J P ξ η s j k p.smooth p.compact p.mem p.mem₂ jet hit
  have drift := pairXDriftProbe I (P.comp J) (probe (H := H) p.mem) ξ z κ c
    hn Rₓ law jet rows ho flatX a sub
  have kin := pairKineticProbe I (P.comp J) (cutEnergy I ξ z) hx cx p.mem
    (T := T) (fun i => jet.memLp [i] (by simp)) rows.2
  have pad := paddedKineticProbe I inj J P ξ padY s X r root hx cx p.mem₂
    (fun y h => flatY y (p.support h))
  exact responseOfProbes (P.comp J) (probe (H := H) p.mem) ξ a (fun x h => flatX x (sub h))
    drift (pad.trans kin)

end ThermalCrystals.Ground.ColdGain
