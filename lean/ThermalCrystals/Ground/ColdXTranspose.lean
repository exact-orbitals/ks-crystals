import ThermalCrystals.Ground.ColdXKinetic
import ThermalCrystals.Ground.ColdXGraph
import ThermalCrystals.Ground.LiftSecondTagFormDomain

/-! # Transfer the varying form to the transposed state -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {n : ℕ} (I : Q →L[ℝ] H) (J : H →L[ℝ] H)
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

local notation "V" => energyValue (n := n) I
local notation "Jx" => J.compLpL 2 (volume : Measure (Space n))
local notation "Jy" => J.compLpL 2 (volume : Measure Phys)
local notation "R" => xProbeForm I φ hs hc
local notation "D" => scalarTest (H := H) φ hs hc

/-- Locality is needed only on a physical value fixed by the outer mask. -/
def MaskLocal (I : Q →L[ℝ] H) (J : H →L[ℝ] H) (A : Q →L[ℝ] Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys)) : Prop :=
  ∀ᵐ y ∂volume, ∀ u z : Q, J (I z) = I z →
    inner ℝ (B y (A u)) z = inner ℝ (B y u) z

variable (A : Q →L[ℝ] Q) (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))

theorem fixedPair (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (q z : energyGraph 3 I) (fixed : (Jy) (energyValue I z) = energyValue I z) :
    secondTagVaryingPair I B (transverseMask I A J cmp q) z =
      secondTagVaryingPair I B q z := by
  have hit : transverseMask I A J cmp z = z :=
    energyValue_injective I inj ((transverseMask_value I A J cmp z).trans fixed)
  have grad (i : Fin 3) : (Jy) (energyGradient I i z) = energyGradient I i z :=
    (transverseMask_gradient I A J cmp z i).symm.trans (congrArg (energyGradient I i) hit)
  have act : ∀ᵐ y ∂volume, J (I (energyTransverse I z y)) = I (energyTransverse I z y) := by
    filter_upwards [J.coeFn_compLpL (energyValue I z), I.coeFn_compLpL (energyTransverse I z)] with y h e
    change energyValue I z y = _ at e
    rw [← e, ← h, fixed]
  unfold secondTagVaryingPair
  simp only [transverseMask_transverse, transverseMask_gradient, symmetric_column_pair J sym, grad]
  congr 1
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [secondTagFormAction_ae B (A.compLpL 2 volume (energyTransverse I q)),
    secondTagFormAction_ae B (energyTransverse I q), A.coeFn_compLpL (energyTransverse I q),
    loc, act] with y a b c d e
  rw [a, b, c]
  exact d _ _ e

variable (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
local notation "X" => ContinuousLinearMap.comp (energyValue (n := 3) I) T.toGraph.toContinuousLinearMap

theorem formTranspose (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (u : energyGraph 3 V) (w : energyGraph n X)
    (hit : energyValue X w =
      SliceTransport.inXOrder ((Jx).compLpL 2 volume (energyValue V u)))
    (z : T.Carrier) (fixed : (Jy) ((X) z) = (X) z) :
    inner ℝ (scalarTest φ hs hc (energyTransverse X w)) z =
      secondTagVaryingPair I B
        (moveGraph V I R D (xProbeFormValue I φ hs hc) u) (T.toGraph z) := by
  let q := moveGraph V I R D (xProbeFormValue I φ hs hc) u
  let p := xProbeForm X φ hs hc w
  have vp : (X) p = scalarTest φ hs hc (energyValue X w) :=
    DFunLike.congr_fun (xProbeFormValue X φ hs hc) w
  have vq : energyValue I q = (D).compLpL 2 volume (energyValue V u) :=
    moveGraph_value V I R D (xProbeFormValue I φ hs hc) u
  have eq : T.toGraph p = transverseMask I A J cmp q := by
    refine energyValue_injective (m := 3) I inj ?_
    exact (vp.trans ((congrArg (scalarTest φ hs hc) hit).trans
      (xProbeMasked J φ hs hc (energyValue V u)))).trans
        ((transverseMask_value I A J cmp q).trans (congrArg Jy vq)).symm
  exact (T.represents p z).trans
    ((congrArg (fun a => secondTagVaryingPair I B a (T.toGraph z)) eq).trans
      (fixedPair I J A B inj cmp sym loc q (T.toGraph z) fixed))

end ThermalCrystals.Ground.ColdGain
