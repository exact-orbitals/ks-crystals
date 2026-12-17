import ThermalCrystals.Ground.ColdXTranspose

/-! # Transpose the principal form and kinetic term on fixed tests -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Move a symmetric mask onto a fixed test after reading the kinetic column. -/
private theorem fixedColumnPair (J : H →L[ℝ] H) (sym : J.toLinearMap.IsSymmetric)
    {v k r : Column n H} (fixed : J.compLpL 2 volume v = v)
    (read : r = J.compLpL 2 volume k) : inner ℝ r v = inner ℝ k v := by
  rw [read, symmetric_column_pair J sym, fixed]

variable (I : Q →L[ℝ] H) (J : H →L[ℝ] H) (A : Q →L[ℝ] Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
local notation "V" => energyValue (n := n) I
local notation "Jx" => J.compLpL 2 (volume : Measure (Space n))
local notation "Jy" => J.compLpL 2 (volume : Measure Phys)
local notation "X" => ContinuousLinearMap.comp (energyValue (n := 3) I) T.toGraph.toContinuousLinearMap
local notation "M" => receiverSeedXField (m := n) (n := 3) (energyTransverse (n := n) I) B

/-- Equality of the principal parts. Neither the Y equation nor a
particular formula for the source is needed for this change of tests. -/
theorem principalTranspose (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (u : energyGraph 3 V) (w : energyGraph n X)
    (hit : energyValue X w =
      SliceTransport.inXOrder ((Jx).compLpL 2 volume (energyValue V u)))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (z : T.Carrier) (fixed : (Jy) ((X) z) = (X) z) :
    let t := moveGraph (F := energyGraph n I) (G := Column n H) I V
      (xInsert I φ hs hc) (scalarTest (H := H) φ hs hc).adjoint
      (xInsertValue I φ hs hc) (T.toGraph z)
    inner ℝ (scalarTest (H := T.Carrier) φ hs hc (energyTransverse X w)) z +
      (1/2 : ℝ) * inner ℝ (xProbeKinetic X φ hs hc w) ((X) z) =
      secondTagVaryingPair V M u t := by
  have form := formTranspose I J φ hs hc A B T inj cmp sym loc u w hit z fixed
  have kinetic := fixedColumnPair (n := 3) J sym fixed
    (kineticTranspose I J φ hs hc X u w hit)
  have pair := xInsertVaryingPair I B φ hs hc u (T.toGraph z)
  exact (congrArg₂ (· + ·) form (congrArg (fun a : ℝ => (1/2 : ℝ) * a) kinetic)).trans pair.symm

end ThermalCrystals.Ground.ColdGain
