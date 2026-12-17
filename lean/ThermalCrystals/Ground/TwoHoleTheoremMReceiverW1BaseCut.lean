import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource

/-! # The actual X cutoff in the ordinary [k] source -/

noncomputable section
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity
open private gradient_add from ThermalCrystals.Ground.LiftPhysicalDriftSource

variable {m p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Localize the uncut X drift on the RHS before adding the chart
commutator. This avoids silently differentiating a cut drift twice. -/
def m1XLocalized (I : F →L[ℝ] H) (hm : 2 < m) (κ : ℝ) (χ : Cutoff m) :
    energyGraph m I →L[ℝ] Column m H :=
  (tagCutMap χ).comp (m1XForce I hm κ) -
    ∑ i : Fin m, ((tagCutMap (cutDeriv i χ)).comp (energyGradient I i) +
      (1/2 : ℝ) • (tagCutMap (cutDeriv i (cutDeriv i χ))).comp (energyValue I))

/-- Read just the first y derivative of the given G1 jet, with the
actual X cutoff. No derivative of a harmonically unrelated column. -/
theorem m1_g1_cut_weak (χ : Cutoff m)
    {Y : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (src : IsMixedSobolevJet p 2 Y) :
    let L := tagCutMap (H := H) χ
    HasHilbertWeakGradientN (L.compLpL 2 volume (topZeroOuter (Y [] [])))
      (fun i => L.compLpL 2 volume (topZeroOuter (Y [] [i]))) := by
  intro L
  exact weakGradient_fiber L _ (fun i => topZeroOuter (Y [] [i]))
    (topZero_outer_weakY (src.memLp [] [] (by simp) (by simp))
      (fun i => src.memLp [] [i] (by simp) (by simp)) (src.weakY [] [] (by simp) (by simp)))

local instance m1CutColumnInner : InnerProductSpace ℝ (Column m H) :=
  MeasureTheory.L2.innerProductSpace (𝕜 := ℝ)

local instance m1CutGraphInner (I : F →L[ℝ] H) :
    InnerProductSpace ℝ ↥(energyGraph m I) :=
  Submodule.innerProductSpace (energyGraph m I)

/-- X has already been localized in w. Only the drift and the chart
error use the pre-cut transverse column s. The y drift and shift use w.
The external field Y already has one copy of the physical gate. -/
def m1CutRhs (I : F →L[ℝ] H) (hm : 2 < m) (κ ζ c : ℝ) (χ : Cutoff m)
    (K : Column m H →L[ℝ] Column m H) (s : Column 3 (energyGraph m I))
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H) : Column 3 (Column m H) :=
  (tagCutMap χ).compLpL 2 volume (topZeroOuter Y) +
    K.compLpL 2 volume ((m1XLocalized I hm κ χ).compLpL 2 volume s +
      principalSecondTag (energyValue (n := m) I) ζ c w)

def m1CutDerivative (I : F →L[ℝ] H) (hm : 2 < m) (κ ζ c : ℝ) (χ : Cutoff m)
    (K : Column m H →L[ℝ] Column m H) (ds : Fin 3 → Column 3 (energyGraph m I))
    (dw : Fin 3 → energyGraph 3 (energyValue (n := m) I)) (Y : Fin 3 → Space m × Phys → H)
    (k : Fin 3) : Column 3 (Column m H) :=
  (tagCutMap χ).compLpL 2 volume (topZeroOuter (Y k)) +
    K.compLpL 2 volume ((m1XLocalized I hm κ χ).compLpL 2 volume (ds k) +
      m1YForceDerivative (energyValue (n := m) I) ζ c dw k)

private theorem combine_cut_source {A B : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (L V : A →L[ℝ] B) (K : B →L[ℝ] B) (ζ c : ℝ)
    (s : Column 3 A) (ds : Fin 3 → Column 3 A)
    (weak : HasHilbertWeakGradientN s (fun i => ds i))
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ i, energyValue (n := 3) V (dw i) = energyGradient (n := 3) V i w)
    (u : Column 3 B) (du : Fin 3 → Column 3 B)
    (external : HasHilbertWeakGradientN u (fun i => du i)) :
    HasHilbertWeakGradientN
      (u + K.compLpL 2 volume (L.compLpL 2 volume s + principalSecondTag V ζ c w) : Column 3 B)
      (fun k => (du k + K.compLpL 2 volume
        (L.compLpL 2 volume (ds k) + m1YForceDerivative V ζ c dw k) : Column 3 B)) := by
  have x := weakGradient_fiber L s ds weak
  have y := m1_y_force_weak V ζ c w dw read
  have uncut := gradient_add x y
  have weighted := weakGradient_fiber K _ _ uncut
  exact gradient_add external weighted

/-- The localized forcing uses only matched lower form rows, the
graded G1 field and the two kinetic orders of the first lift. -/
theorem m1_cut_source_weak (I : F →L[ℝ] H) (hm : 2 < m) (κ ζ c : ℝ)
    (χ : Cutoff m) (K : Column m H →L[ℝ] Column m H)
    (s : Column 3 (energyGraph m I)) (ds : Fin 3 → Column 3 (energyGraph m I))
    (weak : HasHilbertWeakGradientN s (fun i => ds i))
    (w : energyGraph 3 (energyValue (n := m) I)) (dw : Fin 3 → energyGraph 3 (energyValue (n := m) I))
    (read : ∀ i, energyValue (n := 3) (energyValue (n := m) I) (dw i) =
      energyGradient (n := 3) (energyValue (n := m) I) i w)
    {Y : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (src : IsMixedSobolevJet p 2 Y) :
    HasHilbertWeakGradientN (m1CutRhs I hm κ ζ c χ K s w (Y [] []))
      (fun k => m1CutDerivative I hm κ ζ c χ K ds dw (fun i => Y [] [i]) k) := by
  let V : energyGraph m I →L[ℝ] Column m H := energyValue (n := m) I
  let L : energyGraph m I →L[ℝ] Column m H := m1XLocalized I hm κ χ
  let X : Column m H →L[ℝ] Column m H := tagCutMap (H := H) χ
  let u : Column 3 (Column m H) := X.compLpL 2 volume (topZeroOuter (Y [] []))
  let du (k : Fin 3) : Column 3 (Column m H) :=
    X.compLpL 2 volume (topZeroOuter (Y [] [k]))
  have external : HasHilbertWeakGradientN u (fun k => du k) := m1_g1_cut_weak χ src
  have provided := combine_cut_source L V K ζ c s ds weak w dw read u du external
  exact provided

end ThermalCrystals.Ground.LiftRegularity
