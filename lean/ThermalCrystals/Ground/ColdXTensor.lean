import ThermalCrystals.Ground.ColdXPrincipal
import ThermalCrystals.Ground.ColdSignedGain
import ThermalCrystals.Ground.ColdSeedColumn
import ThermalCrystals.Ground.LiftGraphCut
import ThermalCrystals.Ground.LiftSignedTensor
import ThermalCrystals.Ground.ColdMaskedCut

/-! # Signed X equation from the once-masked receiver law -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter ContinuousLinearMap
open scoped InnerProductSpace ContDiff ENNReal

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (I : Q →L[ℝ] H) (J : H →L[ℝ] H) (A : Q →L[ℝ] Q)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
local notation "V" => energyValue (n := n) I
local notation "Jx" => J.compLpL 2 (volume : Measure (Space n))
local notation "Jy" => J.compLpL 2 (volume : Measure Phys)
local notation "X" => ContinuousLinearMap.comp (energyValue (n := 3) I) T.toGraph.toContinuousLinearMap
local notation "M" => receiverSeedXField (m := n) (n := 3) (energyTransverse (n := n) I) B

/-- On a fixed test the two gate actions disappear. Move the cutoff
to the two source columns before subtracting the chart error. -/
private theorem signedCutPair {E : Type*} (gate : E → E) (q : E → ℝ)
    (value : E → Column 3 H) (row : E → Column 3 Q) (η : Cutoff 3)
    (R e x : Column 3 H) (S y : Column 3 Q) (z : E)
    (fixed : gate z = z) (hv : value z = cutColumn η x) (hr : row z = cutColumn η y)
    (law : q (gate (gate z)) = inner ℝ R (value (gate z)) - inner ℝ S (row (gate z))) :
    q z - inner ℝ e x = inner ℝ (cutColumn η R - e) x - inner ℝ (cutColumn η S) y := by
  simp only [fixed, hv, hr] at law
  rw [law, inner_sub_left, cutColumn_symmetric η R x, cutColumn_symmetric η S y]
  exact sub_right_comm _ _ _

/-- Localize an interior equation on tests held fixed by its gate. -/
theorem fixedReceiverSignedCut (I : Q →L[ℝ] H) (inj : Function.Injective I)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (A : Q →L[ℝ] Q) (J : H →L[ℝ] H) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (Ω : Set Phys) (ho : IsOpen Ω)
    (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ Ω)
    (u : energyGraph 3 I) (R : Column 3 H) (S : Column 3 Q)
    (law : M1FirstTensor I B A Ω u R S)
    (t : energyGraph 3 I) (fixed : J.compLpL 2 volume (energyValue I t) = energyValue I t) :
    secondTagVaryingPair I B (cutEnergy I η u) t =
      inner ℝ (cutColumn η R - chartError I η u) (energyValue I t) -
        inner ℝ (cutColumn η S) (energyTransverse I t) := by
  have fix : transverseMask I A J cmp t = t :=
    energyValue_injective I inj ((transverseMask_value I A J cmp t).trans fixed)
  have keep : transverseMask I A J cmp (cutEnergy I η t) = cutEnergy I η t := by
    rw [transverseMask_cutEnergy, fix]
  have h := m1_first_tensor_extend I inj B A J cmp sym ho u R S law
    (cutEnergy I η t) (cutEnergy_interior I Ω η sub t)
  exact (receiver_varyingPair_cut I B η u t).trans
    (signedCutPair (E := energyGraph 3 I) (transverseMask (n := 3) I A J cmp)
      (secondTagVaryingPair I B u) (energyValue (n := 3) I) (energyTransverse (n := 3) I) η
      R (chartError I η u) (energyValue I t) S (energyTransverse I t) (cutEnergy I η t)
      keep (cutEnergy_value I η t) (cutEnergy_transverse I η t) h)

/-- Transfer one copy of a symmetric observation from the inserted test
to a source in X order. The observation may act on the whole Y column. -/
private theorem observedSourcePair (O : Column 3 H →L[ℝ] Column 3 H)
    (sym : O.toLinearMap.IsSymmetric)
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (G : Column 3 (Column n H)) {v : Column 3 (Column n H)} {b p : Column 3 H}
    (read : v = (scalarTest (H := H) φ hs hc).adjoint.compLpL 2 volume b)
    (gate : b = O p) :
    inner ℝ G v = inner ℝ (scalarTest (H := Column 3 H) φ hs hc
      (O.compLpL 2 volume (SliceTransport.inXOrder G))) p := by
  let D := scalarTest (H := H) φ hs hc
  let E := scalarTest (H := Column 3 H) φ hs hc
  let U := SliceTransport.inXOrder (m := 3) (n := n) G
  let q := D.compLpL 2 (volume : Measure Phys) G
  have pair : inner ℝ b q = inner ℝ v G :=
    (fiber_adjoint_pair (n := 3) (F := Column n H) (H := H) D G b).trans
      (congrArg (fun w : Column 3 (Column n H) => inner ℝ w G) read.symm)
  have transpose : E U = q := xProbeTranspose (H := H) (n := n) φ hs hc G
  have move : E (O.compLpL 2 volume U) = O (E U) :=
    ColumnTransport.probe_map O (hs.continuous.memLp_of_hasCompactSupport hc) U
  calc
    inner ℝ G v = inner ℝ v G := real_inner_comm v G
    _ = inner ℝ b q := pair.symm
    _ = inner ℝ q b := real_inner_comm q b
    _ = inner ℝ q (O p) := congrArg (inner ℝ q) gate
    _ = inner ℝ (O q) p := (sym q p).symm
    _ = inner ℝ (E (O.compLpL 2 volume U)) p :=
      congrArg (fun w : Column 3 H => inner ℝ w p) (move.trans (congrArg O transpose)).symm

/-- The test under the tight gate is fixed by the outer mask.
The source is observed once, while the left side sees the gate twice. -/
theorem receiverSignedXTensor (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (P : Gate X) (tight : (Jy).comp P.observe = P.observe)
    (Ω : Set (Space n)) (U : Set Phys) (ho : IsOpen U) (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ U)
    (v : energyGraph 3 V) (R : Column 3 (Column n H))
    (S : Column 3 (energyGraph n I)) (F : Column n T.Carrier)
    (law : M1FirstTensor V M (energyMaskMap (m := n) I inj A J cmp) U v R S)
    (flux : ∀ (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : T.Carrier),
      inner ℝ (cutColumn η S) ((xInsert I φ hs hc).compLpL 2 volume
        (energyTransverse I (T.toGraph (P.form (P.form z))))) =
          -inner ℝ (scalarTest φ hs hc F) (P.form z))
    (w : energyGraph n X)
    (hit : energyValue X w = SliceTransport.inXOrder
      ((Jx).compLpL 2 volume (energyValue V (cutEnergy V η v)))) :
    M1ReceiverXTensor X P.form Ω w
      (P.observe.compLpL 2 volume
        (SliceTransport.inXOrder (cutColumn η R - chartError V η v))) F := by
  intro φ hs hc _ z
  let G := cutColumn η R - chartError V η v
  let a := P.form (P.form z)
  have eval : (X) a = P.observe ((X) (P.form z)) := DFunLike.congr_fun P.commute (P.form z)
  have fixed : (Jy) ((X) a) = (X) a := by
    rw [eval]
    exact DFunLike.congr_fun tight _
  let L := xInsert I φ hs hc
  let D := scalarTest (H := H) φ hs hc
  have ins := xInsertValue I φ hs hc
  let t := moveGraph (F := energyGraph n I) (G := Column n H) I V L D.adjoint ins (T.toGraph a)
  have ft : (Jx).compLpL 2 volume (energyValue V t) = energyValue V t :=
    xInsertFixed I φ hs hc J sym (T.toGraph a) fixed
  let gate := energyMaskMap (m := n) I inj A J cmp
  have cg : (V).comp gate = (Jx).comp V :=
    ContinuousLinearMap.ext fun q => transverseMask_value I A J cmp q
  have source := fixedReceiverSignedCut (Q := energyGraph n I) (H := Column n H)
    V (energyValue_injective (m := n) I inj) M gate Jx cg
    (symmetric_column_pair (n := n) J sym) U ho η sub v R S law t ft
  have read : energyValue V t = D.adjoint.compLpL 2 volume ((X) a) :=
    moveGraph_value I V L D.adjoint ins (T.toGraph a)
  have rhs := observedSourcePair P.observe P.symmetric φ hs hc G read eval
  have sf : inner ℝ (cutColumn η S) (energyTransverse V t) =
      -inner ℝ (scalarTest (H := T.Carrier) φ hs hc F) (P.form z) := flux φ hs hc z
  have principal := principalTranspose I J A B T inj cmp sym loc (cutEnergy V η v) w hit φ hs hc a fixed
  have eq := (principal.trans source).trans (congrArg₂ (· - ·) rhs sf)
  simpa only [sub_neg_eq_add, xProbeKinetic, sum_apply, comp_apply, sum_inner,
    derivativeTest, scalarTest, probe_apply, a, G] using eq

/-- The once-gated law is the signed law with zero lower flux. -/
private theorem firstTensorOfOnce {I : Q →L[ℝ] H}
    {B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure (Space n))} {A : Q →L[ℝ] Q}
    {Ω : Set (Space n)} {v : energyGraph n I} {R : Column n H}
    (law : ReceiverTopOnceTensor I B A Ω v R) : M1FirstTensor I B A Ω v R 0 := by
  intro φ hs hc sub z
  have hm : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  refine (law φ hs hc sub z).trans ?_
  rw [← probe_apply hm (0 : Column n Q), map_zero, inner_zero_left, sub_zero]

omit [CompleteSpace H] in
/-- Both tests of the zero flux vanish by linearity, before specifying
the energy graph or the form space. -/
private theorem zeroFluxPair (η : Cutoff 3) (D : Column n H →L[ℝ] H)
    (a : Column 3 Q) (b : H) :
    inner ℝ (cutColumn η (0 : Column 3 Q)) a = -inner ℝ (D 0) b := by
  have cut : cutColumn η (0 : Column 3 Q) = 0 := map_zero (tagCutMap (H := Q) η)
  rw [cut, map_zero, inner_zero_left, inner_zero_left, neg_zero]

/-- The test under the tight gate is fixed by the outer mask.
The source is observed once, while the left side sees the gate twice. -/
theorem receiverXTensor (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (P : Gate X) (tight : (Jy).comp P.observe = P.observe)
    (Ω : Set (Space n)) (U : Set Phys) (ho : IsOpen U) (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ U)
    (v : energyGraph 3 V) (R : Column 3 (Column n H))
    (law : ReceiverTopOnceTensor V M (energyMaskMap (m := n) I inj A J cmp) U v R)
    (w : energyGraph n X)
    (hit : energyValue X w = SliceTransport.inXOrder
      ((Jx).compLpL 2 volume (energyValue V (cutEnergy V η v)))) :
    M1ReceiverXTensor X P.form Ω w
      (P.observe.compLpL 2 volume
        (SliceTransport.inXOrder (cutColumn η R - chartError V η v))) 0 := by
  refine receiverSignedXTensor I J A B T inj cmp sym loc P tight Ω U ho η sub v R 0 0
    (firstTensorOfOnce (n := 3) (Q := energyGraph n I) (H := Column n H) law) ?_ w hit
  intro φ hs hc z
  exact zeroFluxPair (n := n) (Q := energyGraph n I) (H := T.Carrier)
    η (scalarTest φ hs hc) _ (P.form z)

/-- Cutting the transverse state in X and then in Y realizes the same
masked column for the root and for every first derivative. -/
theorem maskedReceiverCut (W : Q →L[ℝ] Column n H) (J : H →L[ℝ] H)
    (ξ : Cutoff n) (η : Cutoff 3) (C : Q →L[ℝ] Q)
    (cx : W.comp C = (tagCutMap ξ).comp W) (u : energyGraph 3 W) :
    SliceTransport.inXOrder (maskedReceiver J ξ η (energyValue W u)) =
      SliceTransport.inXOrder ((J.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (energyValue W
        (cutEnergy W η (transverseMask W C (tagCutMap ξ) cx u)))) := by
  let L := J.compLpL 2 (volume : Measure (Space n))
  exact congrArg (SliceTransport.inXOrder (m := 3) (n := n) (H := H))
    (maskedCutValue W C (tagCutMap ξ) L cx u η)

/-- Apply the same statement to the exact state used by the seed.
The two scalar cuts occur on different variables. -/
theorem seedRootXTensor (inj : Function.Injective I) (cmp : I.comp A = J.comp I)
    (sym : J.toLinearMap.IsSymmetric) (loc : MaskLocal I J A B)
    (P : Gate X) (tight : (Jy).comp P.observe = P.observe)
    (Ω : Set (Space n)) (U : Set Phys) (ho : IsOpen U)
    (ξ : Cutoff n) (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ U)
    {f : Column 3 (Column n H)} (s : YSeed I f)
    (R : Column 3 (Column n H)) (w : energyGraph n X)
    (hit : energyValue X w = seedColumn I J ξ η s []) :
    let C := tagCutEnergyMap I inj ξ
    let D := tagCutMap (H := H) ξ
    let cx : (V).comp C = D.comp V := ContinuousLinearMap.ext fun q => cutEnergy_value I ξ q
    let v := transverseMask V C D cx s.root
    ReceiverTopOnceTensor V M (energyMaskMap (m := n) I inj A J cmp) U v R →
    M1ReceiverXTensor X P.form Ω w
      (P.observe.compLpL 2 volume
        (SliceTransport.inXOrder (cutColumn η R - chartError V η v))) 0 := by
  intro C D cx v law
  refine receiverXTensor I J A B T inj cmp sym loc P tight Ω U ho η sub v R law w ?_
  exact hit.trans (maskedReceiverCut V J ξ η C cx s.root)

end ThermalCrystals.Ground.ColdGain
