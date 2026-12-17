import ThermalCrystals.Ground.ColdPairBounds
import ThermalCrystals.Ground.ColdOrderedDrift
import ThermalCrystals.Ground.LiftRowOrder

/-! # Ordered X derivatives of the ordinary source at a Y pair -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "Word" => List (Fin n)
local notation "Sheet" => Word → List (Fin 3) → Space n × Phys → H

def orderedPairSourceCost (p : ℕ) (ξ : Cutoff n) (η : Cutoff 3)
    (κ ζ c C B : ℝ) (j k : Fin 3) (a : Word) : ℝ :=
  cutoffSize η * |B| + (orderedDriftCost p κ c (topZeroBoxCost ξ η |C|) a +
    pairDriftCost ξ (cutDeriv j η) ζ C k a)

/-- The external source carries only the Y cutoff. The measured X drift uses
the full box, and the Y drift uses the same columns as the adjoint flux. -/
theorem orderedPairSourceRows {p : ℕ} (hn : 2 < n) (short : 2*p < n)
    (J : E →L[ℝ] Column 3 H) (P : Column 3 H →L[ℝ] Column 3 H)
    (w : energyGraph n J) (ξ : Cutoff n) (η : Cutoff 3) (κ ζ c : ℝ) (j k : Fin 3)
    {U Y : Sheet} {C B : ℝ}
    (jet : IsMixedSobolevJet (p+1) 2 U) (cap : mixedJetNormSq U (p+1) 2 ≤ C^2)
    (read : P.compLpL 2 volume (energyValue J w) = m1_box ξ η (U [] [j,k]))
    (source : IsMixedSobolevJet p 2 Y) (bound : mixedJetNormSq Y p 2 ≤ B^2)
    {d : Column n (Column 3 H)}
    (drift : TopZeroHasRows (p+1) ((tagCutMap (cutDeriv j η)).compLpL 2 volume d)
      (pairDriftCost ξ (cutDeriv j η) ζ C k)) :
    TopZeroHasRows p ((tagCutMap η).compLpL 2 volume (topZeroSlices (Y [] [j,k])) +
      (m1ModeOrdinary J P w κ c + (tagCutMap (cutDeriv j η)).compLpL 2 volume d))
      (orderedPairSourceCost p ξ η κ ζ c C B j k) := by
  have hv : [j,k].length ≤ 2 := by simp
  have ext : TopZeroHasRows p (topZeroSlices (Y [] [j,k])) (fun _ => |B|) := by
    refine ⟨fun a => topZeroSlices (Y a [j,k]), rfl, ?_, fun a ha => slicesBound source bound ha hv⟩
    intro a ha
    exact SliceTransport.gradient (g := fun i => Y (i :: a) [j,k])
      (source.memLp a [j,k] ha.le hv)
      (fun i => source.memLp (i :: a) [j,k] (Nat.succ_le_of_lt ha) hv)
      (source.weakX a [j,k] ha hv)
  have x := orderedBoxDriftRows hn short ξ η J P w κ c jet cap [j,k] hv read
  have y := drift.mono_order (Nat.le_succ p)
  exact topZero_rows_add (m1_cut_rows η ext) (topZero_rows_add x y)

end ThermalCrystals.Ground.ColdGain
