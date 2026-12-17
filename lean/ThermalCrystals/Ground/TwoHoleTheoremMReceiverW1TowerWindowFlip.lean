import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1WindowRepresentative
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1LetterTest
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.LiftSliceTransport
import ThermalCrystals.Ground.LiftGraphTransport
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftGraphRead

/-! # Convert the X-first empty and first receiver graphs on one window -/

noncomputable section
open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ContDiff
universe u

namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {n : ℕ} {Q H E : Type u}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "Z" => Space n × Phys

/-- Evaluation of the graph is the fibre map after the transverse projection, as maps. -/
private theorem value_comp {F G : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] (I : F →L[ℝ] G) :
    energyValue (n := n) I = (I.compLpL 2 volume).comp (energyTransverse I) :=
  ContinuousLinearMap.ext fun z => energyValue_apply I z

set_option backward.isDefEq.respectTransparency false in
/-- Reverse the graph order for a supplied varying-domain row. The
same joint value witnesses both orientations. -/
theorem m1_window_flip (I : Q →L[ℝ] H) (R : E ≃L[ℝ] energyGraph 3 I)
    (v : energyGraph n ((energyValue I).comp R.toContinuousLinearMap)) :
    let V := energyValue (n := n) I
    let J := (energyValue I).comp R.toContinuousLinearMap
    ∃ (w : energyGraph 3 V) (f : Z → H), MemLp f 2 volume ∧
      topZeroOuter f = energyValue V w ∧ topZeroSlices f = energyValue J v := by
  intro V J
  refine (WindowTransport.joint_rebased (m := n) I R.toContinuousLinearMap v).elim fun r rep => ?_
  have mf := I.comp_memLp' r.mem
  let f := fun z => I (r.value z)
  let L := I.compLpL 2 (volume : Measure (Space n))
  have map : (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume
      (topZeroOuter r.value) = topZeroOuter f :=
    SliceTransport.map_outer I r.mem
  refine (topZero_graph_of_tested_rows (n := n) (m := 3) I (topZeroOuter r.value)
    (fun i => topZeroOuter (r.dx i)) (fun j => topZeroOuter (r.dy j)) (by
      intro φ hs hc b
      rw [← ColumnTransport.probe_map,map]
      exact topZero_outer_weakX mf r.memX r.weakX hs.continuous hc) (by
      rw [map]
      exact topZero_outer_weakY mf r.memY r.weakY)).elim fun w hw => ?_
  have tr := hw.1
  refine ⟨w,f,mf,?_,rep⟩
  refine map.symm.trans ((DFunLike.congr_arg (L.compLpL 2 volume) tr.symm).trans
    ((fiber_comp (energyTransverse I) L (energyTransverse V w)).trans
    ((congrArg (fun K : energyGraph n I →L[ℝ] Column n H => K.compLpL 2 volume (energyTransverse V w))
      (value_comp I).symm).trans (energyValue_apply V w).symm)))

/-- Match the cut of the derivative by testing the empty graph. The
derivative hits the product of the original padded cutoff and the
compact probe. The localized first-letter graph is used only by value. -/
theorem m1_window_letter (V : E →L[ℝ] Column n H) (w : energyGraph 3 V)
    (χ : Cutoff n) (η : Cutoff 3) {X : Set (Space n)} {Y : Set Phys}
    (hx : MeasurableSet X) (sx : tsupport (⇑χ) ⊆ X) (sy : tsupport (⇑η) ⊆ Y)
    (U : List (Fin 3) → Z → H) (k : Fin 3) (order : M1ModeLetter X Y U [] k)
    {f g : Z → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (val : topZeroOuter f = energyValue V w)
    (root : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → f (x,y) = U [] (x,y))
    (first : ∀ᵐ x ∂(volume : Measure (Space n)), ∀ᵐ y ∂(volume : Measure Phys),
      g (x,y) = η y • χ x • U [k] (x,y)) :
    (tagCutMap χ).compLpL 2 volume (cutColumn η (energyGradient V k w)) = topZeroOuter g := by
  apply topZero_probe_ext
  intro φ hs hc b
  let ψ := φ * ⇑η
  have c : MemLp ψ 2 volume :=
    (hs.continuous.mul η.continuous).memLp_of_hasCompactSupport hc.mul_right
  have weak : HasHilbertWeakGradientN (topZeroOuter f) (fun i => energyGradient V i w) :=
    (congrArg (fun u : Column 3 (Column n H) => HasHilbertWeakGradientN (⇑u) (fun i => ⇑(energyGradient V i w))) val).mpr
      (energyValue_gradient (n := 3) V w)
  have rep : ∀ᵐ x ∂volume, ⇑(topZeroSlices g x) =ᵐ[volume] fun y => η y • χ x • U [k] (x,y) := by
    filter_upwards [topZeroSlices_ae mg,first] with x e h
    exact e.trans h
  have s1a := ColumnTransport.probe_map (tagCutMap χ) b (cutColumn η (energyGradient V k w))
  have s1b := ColumnTransport.probe_cut η b c (energyGradient V k w)
  have t1 : probe (H := Column n H) b ((tagCutMap χ).compLpL 2 volume (cutColumn η (energyGradient V k w))) =
      tagCutMap χ (probe (H := Column n H) b (cutColumn η (energyGradient V k w))) := s1a
  have t2 : probe (H := Column n H) b (cutColumn η (energyGradient V k w)) =
      probe (H := Column n H) c (energyGradient V k w) := s1b
  have t3 := DFunLike.congr_arg (tagCutMap χ) t2
  have s1 : probe (H := Column n H) b ((tagCutMap χ).compLpL 2 volume (cutColumn η (energyGradient V k w))) =
      cutColumn χ (probe (H := Column n H) c (energyGradient V k w)) :=
    t1.trans (t3.trans (tagCutMap_apply χ _))
  have s2 : probe (H := Column n H) b (topZeroOuter g) =
      (probe (H := H) b).compLpL 2 volume (topZeroSlices g) :=
    topZero_outer_probe mg hs.continuous hc
  have pg : (probe (H := H) b).compLpL 2 volume (topZeroSlices g) =
      cutColumn χ (probe (H := Column n H) c (energyGradient V k w)) :=
    M1ModeLetter.probe_gradient χ η hx sx sy U k order mf root (topZeroSlices g)
      rep (fun i => energyGradient V i w) weak hs hc b c
  exact s1.trans (pg.symm.trans s2.symm)

end ThermalCrystals.Ground.LiftRegularity
