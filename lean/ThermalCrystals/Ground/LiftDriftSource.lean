module

public import ThermalCrystals.Ground.LiftWeightedIMS
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Module.Normalize
public import ThermalCrystals.Ground.HilbertHardyFirst
public import ThermalCrystals.Ground.HilbertSobolevCutoff
public import ThermalCrystals.Ground.PartialWavePuncture

/-! # The differentiated physical radial drift in the mixed energy equation -/

@[expose] public noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bundle the valid Sobolev rows in L². The value outside the available jet
orders is immaterial. -/
def jetColumn (f : Euclid n → H) : Column n H :=
  open Classical in if h : MemLp f 2 volume then h.toLp f else 0

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- The square-integrable jet column has the original representative almost everywhere. -/
theorem jetColumn_ae {f : Euclid n → H} (h : MemLp f 2 volume) :
    ⇑(jetColumn f) =ᵐ[volume] f := by
  simpa [jetColumn,h] using h.coeFn_toLp

omit [CompleteSpace H] in
theorem jetColumn_gradient {p : ℕ} {J : List (Fin n) → Euclid n → H}
    (jet : IsHilbertSobolevJet p J) (w : List (Fin n)) (hw : w.length < p) :
    HasHilbertWeakGradientN (jetColumn (J w)) (fun j => jetColumn (J (j::w))) :=
  weakGradient_congr_ae (jet.weak w hw) (jetColumn_ae (jet.memLp w hw.le)).symm
    (fun j => (jetColumn_ae (jet.memLp (j::w) (by simpa using hw))).symm)

end ThermalCrystals.Ground.LiftRegularity
