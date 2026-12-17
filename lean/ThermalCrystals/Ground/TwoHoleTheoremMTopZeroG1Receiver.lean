import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideTransfer
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBottom

/-! # Recover localized kinetic gradients from the empty-word field readout -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private local_box_read from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroWideTransfer

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))

/-- Separately typed boundary: the receiver box of a swapped jet is the cut of
its slices. Proved once, at default options, so the public proof never asks
`isDefEq` to unfold `topZeroBox`/`topZeroOuter` against `topZeroSlices`. -/
private theorem box_swap_slices (χ : Cutoff n) (η : Cutoff 3) (g : Space n × Phys → H) :
    topZeroBox η χ (fun z => g z.swap) =
      (tagCutMap (H := H) η).compLpL 2 volume (cutColumn χ (topZeroSlices g)) := by
  simp only [topZeroBox, topZeroOuter, Prod.swap_swap]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem ycut_gradient (χ : Cutoff n) (η : Cutoff 3) (j : Fin 3) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let P := (energyGradient I j).comp R
    let C := topZeroReceiverCut I inj T η
    let Y := tagCutMap (H := H) η
    let D := tagCutMap (H := H) (cutDeriv j η)
    let recCut := transverseMask (n := n) J C Y (topZero_receiver_cut_value I inj T η)
    ∀ w : energyGraph n J,
      P.compLpL 2 volume (energyTransverse J (cutEnergy J χ (recCut w))) =
        cutColumn χ (D.compLpL 2 volume (energyValue J w)) +
        cutColumn χ (Y.compLpL 2 volume (P.compLpL 2 volume (energyTransverse J w))) := by
  intro R J P C Y D recCut w
  let Z := energyTransverse J w
  -- Explicit chart and projection equalities, each a stored `rfl`/simp lemma,
  -- replace the definitional `change`: nothing below asks `isDefEq` to unfold
  -- `tagCutMap`, `energyGradient` or the `comp` coercions against each other.
  have hR (x : T.Carrier) : R x = T.toGraph x := congrFun (ContinuousLinearEquiv.coe_coe T.toGraph) x
  have hP (x : T.Carrier) : P x = energyGradient I j (T.toGraph x) :=
    (ContinuousLinearMap.comp_apply (energyGradient I j) R x).trans
      (congrArg (fun y => energyGradient I j y) (hR x))
  have hJ (x : T.Carrier) : J x = energyValue I (T.toGraph x) :=
    (ContinuousLinearMap.comp_apply (energyValue I) R x).trans
      (congrArg (fun y => energyValue I y) (hR x))
  have step (v : T.Carrier) : P (C v) = D (J v) + Y (P v) := by
    have h : T.toGraph (C v) = cutEnergy I η (T.toGraph v) := T.toGraph.apply_symm_apply _
    calc P (C v) = energyGradient I j (T.toGraph (C v)) := hP (C v)
      _ = energyGradient I j (cutEnergy I η (T.toGraph v)) :=
          congrArg (fun y => energyGradient I j y) h
      _ = cutColumn (cutDeriv j η) (energyValue I (T.toGraph v)) +
            cutColumn η (energyGradient I j (T.toGraph v)) := cutEnergy_gradient I η (T.toGraph v) j
      _ = D (J v) + Y (P v) :=
          (congrArg₂ (fun a b : Column 3 H => a + b)
            ((congrArg (fun y => D y) (hJ v)).trans (tagCutMap_apply (H := H) (cutDeriv j η) _))
            ((congrArg (fun y => Y y) (hP v)).trans (tagCutMap_apply (H := H) η _))).symm
  have row : P.compLpL 2 volume (C.compLpL 2 volume Z) =
      D.compLpL 2 volume (J.compLpL 2 volume Z) +
      Y.compLpL 2 volume (P.compLpL 2 volume Z) := by
    refine (fiber_comp C P Z).trans (Eq.trans ?_ (congrArg₂ (fun a b : Column n (Column 3 H) => a + b)
      (fiber_comp J D Z) (fiber_comp P Y Z)).symm)
    apply Lp.ext
    filter_upwards [(P.comp C).coeFn_compLpL Z, (D.comp J).coeFn_compLpL Z,
      (Y.comp P).coeFn_compLpL Z,
      Lp.coeFn_add ((D.comp J).compLpL 2 volume Z) ((Y.comp P).compLpL 2 volume Z)]
      with x hp hd hy ha
    simp only [hp, ha, Pi.add_apply, hd, hy, ContinuousLinearMap.comp_apply, step]
  have hv : energyValue J w = J.compLpL 2 volume Z := rfl
  have split (a b : Column n (Column 3 H)) : cutColumn χ (a + b) = cutColumn χ a + cutColumn χ b :=
    (tagCutMap_apply (H := Column 3 H) χ (a + b)).symm.trans
      ((map_add (tagCutMap (H := Column 3 H) χ) a b).trans
        (congrArg₂ (fun x y : Column n (Column 3 H) => x + y)
          (tagCutMap_apply (H := Column 3 H) χ a) (tagCutMap_apply (H := Column 3 H) χ b)))
  calc P.compLpL 2 volume (energyTransverse J (cutEnergy J χ (recCut w)))
      = P.compLpL 2 volume (cutColumn χ (C.compLpL 2 volume Z)) :=
        congrArg (fun x : Column n T.Carrier => P.compLpL 2 volume x)
          ((cutEnergy_transverse J χ (recCut w)).trans
            (congrArg (fun x : Column n T.Carrier => cutColumn χ x)
              (transverseMask_transverse J C Y (topZero_receiver_cut_value I inj T η) w)))
    _ = cutColumn χ (P.compLpL 2 volume (C.compLpL 2 volume Z)) := cutColumn_compLp P χ _
    _ = cutColumn χ (D.compLpL 2 volume (J.compLpL 2 volume Z) +
          Y.compLpL 2 volume (P.compLpL 2 volume Z)) :=
        congrArg (fun x : Column n (Column 3 H) => cutColumn χ x) row
    _ = cutColumn χ (D.compLpL 2 volume (J.compLpL 2 volume Z)) +
          cutColumn χ (Y.compLpL 2 volume (P.compLpL 2 volume Z)) := split _ _
    _ = cutColumn χ (D.compLpL 2 volume (energyValue J w)) +
          cutColumn χ (Y.compLpL 2 volume (P.compLpL 2 volume (energyTransverse J w))) :=
        congrArg (fun x : Column n (Column 3 H) => cutColumn χ (D.compLpL 2 volume x) +
          cutColumn χ (Y.compLpL 2 volume (P.compLpL 2 volume Z))) hv.symm

/-- Timing boundary 1: the exact native producer term on its own type
(`type_of%`), with no transport. -/
private theorem g1_bottom_native (χ : Cutoff n) (η : Cutoff 3)
    {V : Space n × Phys → F} {f : Space n × Phys → H}
    {dx : Fin n → Space n × Phys → H} {dy : Fin 3 → Space n × Phys → H}
    (mV : MemLp V 2 volume) (mf : MemLp f 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wx : HasMixedWeakGradientX f dx) (wy : HasMixedWeakGradientY f dy)
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] f) :
    type_of% (topZero_bottom_varying_graph I B T χ η mV mf mx my wx wy hO sub bottom) :=
  topZero_bottom_varying_graph I B T χ η mV mf mx my wx wy hO sub bottom

/-- Timing boundary 2: transport of the native witness to G1Receiver's own
terms. GraphBottom states the producer under its local `topZeroGraphInner`
instance; G1Receiver's terms are elaborated without it. The witness is taken
with `Classical.choose` and the proof projected from `Classical.choose_spec`
(no `obtain` on the `let`-headed native existential); each consumer field is
named with its consumer type before the conjunction is built. Unused transverse
conjunct dropped. -/
private theorem g1_bottom (χ : Cutoff n) (η : Cutoff 3)
    {V : Space n × Phys → F} {f : Space n × Phys → H}
    {dx : Fin n → Space n × Phys → H} {dy : Fin 3 → Space n × Phys → H}
    (mV : MemLp V 2 volume) (mf : MemLp f 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wx : HasMixedWeakGradientX f dx) (wy : HasMixedWeakGradientY f dy)
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] f) :
    ∃ u : energyGraph n ((energyValue I).comp T.toGraph.toContinuousLinearMap),
      energyValue ((energyValue I).comp T.toGraph.toContinuousLinearMap) u =
          topZeroBox η χ (fun z => f z.swap) ∧
      (∀ j, ((energyGradient I j).comp T.toGraph.toContinuousLinearMap).compLpL 2 volume
          (energyTransverse ((energyValue I).comp T.toGraph.toContinuousLinearMap) u) =
        topZeroBox (cutDeriv j η) χ (fun z => f z.swap) + topZeroBox η χ (fun z => dy j z.swap)) ∧
      (∀ i, energyGradient ((energyValue I).comp T.toGraph.toContinuousLinearMap) i u =
        topZeroBox η (cutDeriv i χ) (fun z => f z.swap) + topZeroBox η χ (fun z => dx i z.swap)) := by
  have native := g1_bottom_native I T χ η mV mf mx my wx wy hO sub bottom
  have spec := Classical.choose_spec native
  have value : energyValue ((energyValue I).comp T.toGraph.toContinuousLinearMap)
      (Classical.choose native) = topZeroBox η χ (fun z => f z.swap) := spec.1
  have gy : ∀ j, ((energyGradient I j).comp T.toGraph.toContinuousLinearMap).compLpL 2 volume
      (energyTransverse ((energyValue I).comp T.toGraph.toContinuousLinearMap)
        (Classical.choose native)) =
      topZeroBox (cutDeriv j η) χ (fun z => f z.swap) + topZeroBox η χ (fun z => dy j z.swap) :=
    spec.2.2.1
  have gx : ∀ i, energyGradient ((energyValue I).comp T.toGraph.toContinuousLinearMap) i
      (Classical.choose native) =
      topZeroBox η (cutDeriv i χ) (fun z => f z.swap) + topZeroBox η χ (fun z => dx i z.swap) :=
    spec.2.2.2
  exact ⟨Classical.choose native, value, gy, gx⟩

include inj in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Compare the localized varying graph constructed from V to the field
w. Cancel each derivative of a spatial cutoff using only the empty-word
readout on its original support. No derivative of the form section V
is used. -/
theorem topZero_g1_kinetic_read (χ : Cutoff n) (η : Cutoff 3)
    {V : Space n × Phys → F} {f : Space n × Phys → H}
    {dx : Fin n → Space n × Phys → H} {dy : Fin 3 → Space n × Phys → H}
    (mV : MemLp V 2 volume) (mf : MemLp f 2 volume)
    (mx : ∀ i, MemLp (dx i) 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wx : HasMixedWeakGradientX f dx) (wy : HasMixedWeakGradientY f dy)
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] f) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let Y := tagCutMap (H := H) η
    ∀ w : energyGraph n J,
      (∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → energyValue J w x y = f (x,y)) →
      cutColumn χ (Y.compLpL 2 volume (energyValue J w)) =
        cutColumn χ (Y.compLpL 2 volume (topZeroSlices f)) ∧
      (∀ i, cutColumn χ (Y.compLpL 2 volume (energyGradient J i w)) =
        cutColumn χ (Y.compLpL 2 volume (topZeroSlices (dx i)))) ∧
      ∀ j, cutColumn χ (Y.compLpL 2 volume
        (((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J w))) =
        cutColumn χ (Y.compLpL 2 volume (topZeroSlices (dy j))) := by
  intro R J Y w read
  let C := topZeroReceiverCut I inj T η
  let recCut := transverseMask (n := n) J C Y (topZero_receiver_cut_value I inj T η)
  have produced := g1_bottom I T χ η mV mf mx my wx wy hO sub bottom
  let u := Classical.choose produced
  have spec := Classical.choose_spec produced
  have value : energyValue J u = topZeroBox η χ (fun z => f z.swap) := spec.1
  have injJ : Function.Injective J := (energyValue_injective I inj).comp T.toGraph.injective
  have val := local_box_read χ η mf (energyValue J w) read
  have same : u = cutEnergy J χ (recCut w) := by
    apply energyValue_injective J injJ
    exact value.trans <| val.trans <|
      (congrArg (cutColumn χ)
        (transverseMask_value J C Y (topZero_receiver_cut_value I inj T η) w).symm).trans
        (cutEnergy_value J χ (recCut w)).symm
  refine ⟨val.symm.trans ((box_swap_slices χ η f).trans (cutColumn_compLp Y χ (topZeroSlices f))),
    ?_, ?_⟩
  · intro i
    have s : tsupport (⇑(cutDeriv i χ)) ⊆ tsupport (⇑χ) :=
      tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1 : ℝ))
    have hit := local_box_read (cutDeriv i χ) η mf (energyValue J w)
      (read.mono fun _ h => h.mono fun _ a hx hy => a (s hx) hy)
    have gx : energyGradient J i u =
        topZeroBox η (cutDeriv i χ) (fun z => f z.swap) + topZeroBox η χ (fun z => dx i z.swap) :=
      spec.2.2 i
    have eq := (congrArg₂ (fun a b : Column n (Column 3 H) => cutColumn (cutDeriv i χ) a + cutColumn χ b)
        (transverseMask_value J C Y (topZero_receiver_cut_value I inj T η) w)
        (transverseMask_gradient J C Y (topZero_receiver_cut_value I inj T η) w i)).symm.trans
      ((cutEnergy_gradient J χ (recCut w) i).symm.trans
        ((congrArg (fun v => energyGradient J i v) same).symm.trans
          (gx.trans (congrArg (fun x => x + topZeroBox η χ (fun z => dx i z.swap)) hit))))
    exact (add_left_cancel eq).trans
      ((box_swap_slices χ η (dx i)).trans (cutColumn_compLp Y χ (topZeroSlices (dx i))))
  · intro j
    have s : tsupport (⇑(cutDeriv j η)) ⊆ tsupport (⇑η) :=
      tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))
    have hit := local_box_read χ (cutDeriv j η) mf (energyValue J w)
      (read.mono fun _ h => h.mono fun _ a hx hy => a hx (s hy))
    have gy : ((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J u) =
        topZeroBox (cutDeriv j η) χ (fun z => f z.swap) + topZeroBox η χ (fun z => dy j z.swap) :=
      spec.2.1 j
    have eq := (ycut_gradient I inj T χ η j w).symm.trans
      ((congrArg (fun v => ((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J v))
          same).symm.trans
        (gy.trans (congrArg (fun x => x + topZeroBox η χ (fun z => dy j z.swap)) hit)))
    exact (add_left_cancel eq).trans
      ((box_swap_slices χ η (dy j)).trans (cutColumn_compLp Y χ (topZeroSlices (dy j))))

end ThermalCrystals.Ground.LiftRegularity
