import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.LiftPrincipalSecondTag
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

/-! # The ordinary source and its X localization -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The external column already carries the mask. The X drift and the
Y radial term receive exactly one copy together. -/
def observedSourceRow (X : Q →L[ℝ] H) (K : H →L[ℝ] H) (t : Column 3 Q)
    (f G : Column 3 H) : Column 3 H :=
  f + K.compLpL 2 volume (X.compLpL 2 volume t + G)

/-- Cut the observed row and subtract the error on the same transverse column. -/
def localizeSourceRow (cut : H →L[ℝ] H) (err : Q →L[ℝ] H) (t : Column 3 Q)
    (g : Column 3 H) : Column 3 H :=
  cut.compLpL 2 volume g - err.compLpL 2 volume t

variable {m : ℕ}

def rowSourceWith (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (X : energyGraph m I →L[ℝ] Column m H)
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H)
    (G : Column 3 (Column m H)) : Column 3 (Column m H) :=
  let V := energyValue (n := m) I
  let K := J.compLpL 2 (volume : Measure (Space m))
  observedSourceRow X K (energyTransverse V w) (topZeroOuter Y) G

def rootSourceWith (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (X : energyGraph m I →L[ℝ] Column m H) (ζ C : ℝ)
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H) :
    Column 3 (Column m H) :=
  rowSourceWith I J X w Y (principalSecondTag (energyValue (n := m) I) ζ C w)

/-- Cut after forming the source. The chart error uses the same
spectator mask and is subtracted exactly once. -/
def rowChartSourceWith (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (X : energyGraph m I →L[ℝ] Column m H) (χ : Cutoff m)
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H)
    (G : Column 3 (Column m H)) : Column 3 (Column m H) :=
  let K := J.compLpL 2 (volume : Measure (Space m))
  let err := K.comp (topZeroChartErrorMap I χ)
  localizeSourceRow (tagCutMap χ) err (energyTransverse (energyValue (n := m) I) w)
    (rowSourceWith I J X w Y G)

def chartSourceWith (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (X : energyGraph m I →L[ℝ] Column m H) (ζ C : ℝ) (χ : Cutoff m)
    (w : energyGraph 3 (energyValue (n := m) I)) (Y : Space m × Phys → H) :
    Column 3 (Column m H) :=
  rowChartSourceWith I J X χ w Y (principalSecondTag (energyValue (n := m) I) ζ C w)

end ThermalCrystals.Ground.ColdGain
