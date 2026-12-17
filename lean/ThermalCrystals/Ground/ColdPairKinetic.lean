import ThermalCrystals.Ground.ColdXKinetic
import ThermalCrystals.Ground.ColdPairScalarRead
import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.ColdMaskedCut

/-! # The X kinetic response on a scalar Y test

First remove the temporary Y cutoff on the support of the test.
Then use the observed first X derivatives of the ordered pair.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H E : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B

/-- Realize the padded value on the masked state. The test sees the
uncut transverse column, so the three maps act on one scalar probe. -/
private theorem readPaddedTest (V : Q →L[ℝ] Column n H) (M : Q →L[ℝ] Q)
    (N : Column n H →L[ℝ] Column n H) (cmp : V.comp M = N.comp V)
    (J P : H →L[ℝ] H) (w : energyGraph 3 V) (η : Cutoff 3)
    {τ : Phys → ℝ} (d : MemLp τ 2 volume) (flat : ∀ y ∈ tsupport τ, η y = 1)
    (K : Q →L[ℝ] H) (y : Column 3 H) (z : Column n (Column 3 H))
    (hit : z = SliceTransport.inXOrder
      (cutColumn η ((obs (obsX J)) ((obs N) (energyValue V w)))))
    (transfer : ∀ u : energyGraph 3 V,
      z = SliceTransport.inXOrder ((obs (obsX J)) (energyValue V u)) →
      y = (obs J) ((obs K) (energyTransverse V u))) :
    probe d ((obs P) y) = (P.comp J) (K (M (probe d (energyTransverse V w)))) := by
  let v := transverseMask V M N cmp w
  let u := cutEnergy V η v
  have value := maskedCutValue V M N (obsX J) cmp w η
  have root := hit.trans (congrArg (SliceTransport.inXOrder (m := 3) (n := n) (H := H)) value)
  let b := energyTransverse V u
  have read : probe d b = M (probe d (energyTransverse V w)) :=
    (probeOnPlateau η d flat (energyTransverse V v)).trans
      (ColumnTransport.probe_map M d (energyTransverse V w))
  let D := (P.comp J).comp K
  have observed : (obs P) y = (obs D) b :=
    (congrArg (obs P) (transfer u root)).trans
      ((fiber_comp J P ((obs K) b)).trans (fiber_comp K (P.comp J) b))
  exact (congrArg (probe (H := H) d) observed).trans
    ((ColumnTransport.probe_map D d b).trans (congrArg D read))

/-- The Y test may be the twice differentiated product of the final cutoff
and a scalar test. Only its support matters to the temporary cutoff. -/
theorem paddedKineticProbe (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (J P : H →L[ℝ] H) (ξ : Cutoff n) (padY : Cutoff 3) {q : Column 3 (Column n H)} (s : YSeed I q)
    (X : E →L[ℝ] Column 3 H) (r : energyGraph n X)
    (hit : energyValue X r = seedColumn I J ξ padY s [])
    {φ : Space n → ℝ} {τ : Phys → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (d : MemLp τ 2 volume) (flat : ∀ y ∈ tsupport τ, padY y = 1) :
    let V := energyValue (n := n) I
    let a := cutEnergy I ξ (probe d (energyTransverse V s.root))
    probe d ((obs P) (xProbeKinetic X φ hx cx r)) =
      (P.comp J) (xProbeKinetic I φ hx cx a) := by
  intro V a
  let M := tagCutEnergyMap I inj ξ
  let N := tagCutMap (H := H) ξ
  have cmp : V.comp M = N.comp V := ContinuousLinearMap.ext fun z => cutEnergy_value I ξ z
  exact readPaddedTest (n := n) (Q := energyGraph n I) V M N cmp J P s.root padY d flat
    (xProbeKinetic I φ hx cx) (xProbeKinetic X φ hx cx r) (energyValue X r) hit
    (fun u => kineticTranspose I J φ hx cx X u r)

/-- The first gradients from pairScalarRead give the last sum of
m1ModeKinetic. The X derivative stays on the compact test. -/
theorem pairKineticProbe (I : Q →L[ℝ] H) (B : H →L[ℝ] H) (a : energyGraph n I)
    {φ : Space n → ℝ} {ψ : Phys → ℝ} (hx : ContDiff ℝ ∞ φ) (cx : HasCompactSupport φ)
    (b : MemLp ψ 2 volume) {T : List (Fin n) → Space n → Column 3 H}
    (mem : ∀ i, MemLp (T [i]) 2 volume)
    (grad : ∀ i, (obsX B) (energyGradient I i a) =
      (probe (H := H) b).compLpL 2 volume (jetColumn (T [i]))) :
    B (xProbeKinetic I φ hx cx a) =
      probe b (∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) • T [i] x) := by
  simp only [xProbeKinetic, sum_apply, comp_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold derivativeTest
  rw [← ColumnTransport.probe_map, grad i, ColumnTransport.probe_map]
  apply congrArg (probe (H := H) b)
  rw [probeJetColumn]
  exact mem i

end ThermalCrystals.Ground.ColdGain
