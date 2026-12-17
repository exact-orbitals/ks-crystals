import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.LiftSecondTagFormDomain
import ThermalCrystals.Ground.LiftColumnOrder
import ThermalCrystals.Ground.MixedJetSlice
import ThermalCrystals.Ground.LiftColumnTransport
import ThermalCrystals.Ground.LiftSliceTransport

/-! # Use the same empty-X receiver graph in the X difference estimate -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal ContDiff

universe u v

namespace ThermalCrystals.Ground.LiftRegularity

variable {m n : ℕ} {Q : Type u} {H : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance stepTransposeGraphInner {F : Type u} {E : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (I : F →L[ℝ] E) : InnerProductSpace ℝ (energyGraph n I) :=
  Submodule.innerProductSpace (energyGraph n I)

private theorem outer_exists (v : Column 3 (Column m H)) :
    ∃ f : Space m × Phys → H, MemLp f 2 volume ∧ topZeroOuter f = v := by
  obtain ⟨f, mf, outer, _⟩ := SliceTransport.inXOrder_spec v
  exact ⟨f, mf, outer.symm⟩

-- The slice laws in the form used below. The laws belong to SliceTransport.
private theorem map_slices (I : Q →L[ℝ] H) {f : Space m × Space n → Q}
    (mf : MemLp f 2 volume) :
    (I.compLpL 2 (volume : Measure (Space n))).compLpL 2 volume (topZeroSlices f) =
      topZeroSlices (fun z => I (f z)) :=
  SliceTransport.map_slices I mf

private theorem split_x {f : Space m × Phys → H} (mf : MemLp f 2 volume)
    {φ : Space m → ℝ} (h : Continuous φ) (c : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := h.memLp_of_hasCompactSupport c
    probe b (topZeroSlices f) = (probe (H := H) b).compLpL 2 volume (topZeroOuter f) :=
  SliceTransport.probe_slices mf h c

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem same_x_weak (I : Q →L[ℝ] H) (u : Column 3 (energyGraph m I))
    {f : Space m × Phys → H} (mf : MemLp f 2 volume)
    (val : topZeroOuter f = (energyValue (n := m) I).compLpL 2 volume u) :
    ∃ X : Fin m → Column m (Column 3 H),
      HasHilbertWeakGradientN (topZeroSlices f) (fun i => X i) := by
  choose dx mx rx using fun i : Fin m => outer_exists ((energyGradient (n := m) I i).compLpL 2 volume u)
  have ev : ∀ᵐ y ∂(volume : Measure Phys),
      ⇑(energyValue (n := m) I (u y)) =ᵐ[volume] fun x => f (x,y) := by
    have e := topZeroOuter_ae mf
    rw [val] at e
    filter_upwards [e, (energyValue (n := m) I).coeFn_compLpL u] with y eq he
    rwa [← he]
  have der (i : Fin m) : ∀ᵐ y ∂(volume : Measure Phys),
      ⇑(energyGradient (n := m) I i (u y)) =ᵐ[volume] fun x => dx i (x,y) := by
    have e := topZeroOuter_ae (mx i)
    rw [rx i] at e
    filter_upwards [e, (energyGradient (n := m) I i).coeFn_compLpL u] with y eq he
    rwa [← he]
  have weak : HasMixedWeakGradientX f dx := by
    refine @mixedWeakGradientX_of_slices_holds.{v} m 3 H _ _ f dx
      (mf.locallyIntegrable (by norm_num)) (fun i => (mx i).locallyIntegrable (by norm_num)) ?_
    filter_upwards [ev, ae_all_iff.mpr der] with y hy hd
    exact weakGradient_congr_ae (energyValue_gradient I (u y)) hy hd
  exact ⟨fun i => topZeroSlices (dx i), SliceTransport.gradient mf mx weak⟩

private theorem step_transpose_weak_transport {k : ℕ} {f g : Column k H}
    {df dg : Fin k → Column k H} (value : f = g) (grad : ∀ i, df i = dg i)
    (h : HasHilbertWeakGradientN (n := k) (H := H) g (fun i => dg i)) :
    HasHilbertWeakGradientN (n := k) (H := H) f (fun i => df i) := by
  have d : df = dg := funext grad
  subst f
  subst df
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem same_y_weak (I : Q →L[ℝ] H) (w : energyGraph 3 (energyValue (n := m) I))
    {f : Space m × Phys → H} (mf : MemLp f 2 volume)
    (val : topZeroOuter f = energyValue (n := 3) (energyValue (n := m) I) w) :
    ∃ Y : Fin 3 → Column m (Column 3 H),
      ∀ (φ : Space m → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
        let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
        HasHilbertWeakGradientN (n := 3) (H := H)
          (probe (H := Column 3 H) b (topZeroSlices f))
          (fun i => probe (H := Column 3 H) b (Y i)) := by
  let V := energyValue (n := m) I
  have rows (i : Fin 3) := outer_exists (energyGradient (n := 3) V i w)
  let dy (i : Fin 3) := (rows i).choose
  have my (i : Fin 3) : MemLp (dy i) 2 volume := (rows i).choose_spec.1
  have ry (i : Fin 3) : topZeroOuter (dy i) = energyGradient (n := 3) V i w :=
    (rows i).choose_spec.2
  refine ⟨fun i => topZeroSlices (dy i),?_⟩
  intro φ hs hc b
  let L := probe (H := H) b
  let A := L.compLpL 2 (volume : Measure Phys)
  have ev : probe (H := Column 3 H) b (topZeroSlices f) = A (energyValue (n := 3) V w) :=
    (SliceTransport.probe_slices mf hs.continuous hc).trans (congrArg A val)
  have ed (i : Fin 3) : probe (H := Column 3 H) b (topZeroSlices (dy i)) =
      A (energyGradient (n := 3) V i w) :=
    (SliceTransport.probe_slices (my i) hs.continuous hc).trans (congrArg A (ry i))
  have weak := weakGradient_fiber L (energyValue (n := 3) V w)
    (fun i => energyGradient (n := 3) V i w) (energyValue_gradient V w)
  exact step_transpose_weak_transport ev ed weak

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Flip the recovered y-outer graph into the varying X-outer graph.
No additional representative or gradient of the [j,k] value is assumed.
The same joint f reads both kinetic observations. -/
theorem m1_step_transpose_of_types (I : Q →L[ℝ] H)
    (B : Lp (Q →L[ℝ] Q) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (w : energyGraph 3 (energyValue (n := m) I)) :
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    ∃ (v : energyGraph m J) (f : Space m × Phys → H), MemLp f 2 volume ∧
      energyValue (n := 3) (energyValue (n := m) I) w = topZeroOuter f ∧ energyValue J v = topZeroSlices f := by
  intro J
  let V := energyValue (n := m) I
  let P : energyGraph m I →L[ℝ] Column m Q := energyTransverse (n := m) I
  let U : Column 3 (energyGraph m I) := energyTransverse (n := 3) V w
  let C : Column 3 (Column m Q) := P.compLpL 2 (volume : Measure Phys) U
  have outer := outer_exists (m := m) (H := Q) C
  let q : Space m × Phys → Q := outer.choose
  have mq : MemLp q 2 volume := outer.choose_spec.1
  have hq : topZeroOuter (n := m) (m := 3) q = C := outer.choose_spec.2
  let f : Space m × Phys → H := fun z => I (q z)
  have mf : MemLp f 2 volume := I.comp_memLp' mq
  have val : topZeroOuter f = energyValue (n := 3) V w := by
    have e : (I.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume (topZeroOuter q) =
        topZeroOuter f := SliceTransport.map_outer I mq
    exact e.symm.trans ((congrArg ((I.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume) hq).trans
      (fiber_comp P (I.compLpL 2 (volume : Measure (Space m))) U))
  have xRows := same_x_weak (m := m) (Q := Q) (H := H) I U mf val
  let X : Fin m → Column m (Column 3 H) := xRows.choose
  have hx : HasHilbertWeakGradientN (n := m) (H := Column 3 H) (topZeroSlices f)
      (fun i => X i) := xRows.choose_spec
  have yRows := same_y_weak (m := m) (Q := Q) (H := H) I w mf val
  let Y : Fin 3 → Column m (Column 3 H) := yRows.choose
  have hy := yRows.choose_spec
  let L := I.compLpL 2 (volume : Measure Phys)
  have mapped : L.compLpL 2 volume (topZeroSlices q) = topZeroSlices f := SliceTransport.map_slices I mq
  have yTest (φ : Space m → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      let b : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
      HasHilbertWeakGradientN (n := 3) (H := H)
        (L (probe (H := Column 3 Q) b (topZeroSlices q)))
        (fun i => probe (H := Column 3 H) b (Y i)) := by
    intro b
    have e : L (probe (H := Column 3 Q) b (topZeroSlices q)) =
        probe (H := Column 3 H) b (topZeroSlices f) :=
      (ColumnTransport.probe_map (n := m) L b (topZeroSlices q)).symm.trans
        (congrArg (probe (H := Column 3 H) b) mapped)
    exact step_transpose_weak_transport e (fun _ => rfl) (hy φ hs hc)
  have xTest : HasHilbertWeakGradientN (n := m) (H := Column 3 H)
      (L.compLpL 2 (volume : Measure (Space m)) (topZeroSlices q)) (fun i => X i) :=
    step_transpose_weak_transport mapped (fun _ => rfl) hx
  let J₀ := energyValue (n := 3) I
  have graphRows := topZero_graph_of_tested_rows (n := 3) (m := m) I (topZeroSlices q) Y X yTest xTest
  let r : energyGraph m J₀ := graphRows.choose
  have tr := graphRows.choose_spec.1
  have gx := graphRows.choose_spec.2.2
  let R := T.toGraph.toContinuousLinearMap
  let t := energyTransverse J₀ r
  let s := T.toGraph.symm.toContinuousLinearMap.compLpL 2 volume t
  have back : R.compLpL 2 volume s = t := by
    apply Lp.ext
    filter_upwards [R.coeFn_compLpL s, T.toGraph.symm.toContinuousLinearMap.coeFn_compLpL t]
      with x ex hx
    change s x = T.toGraph.symm (t x) at hx
    rw [ex, hx]
    exact T.toGraph.apply_symm_apply _
  have restored : J.compLpL 2 volume s = energyValue J₀ r :=
    (fiber_comp R J₀ s).symm.trans (congrArg (J₀.compLpL 2 volume) back)
  have weak : HasHilbertWeakGradientN (n := m) (H := Column 3 H)
      (J.compLpL 2 (volume : Measure (Space m)) s) (fun i => X i) :=
    step_transpose_weak_transport restored (fun i => (gx i).symm)
      (energyValue_gradient (n := m) J₀ r)
  refine ⟨energyOf J s X weak,f,mf,val.symm,?_⟩
  exact restored.trans ((fiber_comp (energyTransverse (n := 3) I) L t).symm.trans
    ((congrArg (L.compLpL 2 volume) tr).trans mapped))

section SameUniverse

variable {Q' H' : Type u}
    [NormedAddCommGroup Q'] [InnerProductSpace ℝ Q'] [CompleteSpace Q']
    [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

theorem m1_step_transpose (I : Q' →L[ℝ] H')
    (B : Lp (Q' →L[ℝ] Q') ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (w : energyGraph 3 (energyValue (n := m) I)) :
    let J := (energyValue (n := 3) I).comp T.toGraph.toContinuousLinearMap
    ∃ (v : energyGraph m J) (f : Space m × Phys → H'), MemLp f 2 volume ∧
      energyValue (n := 3) (energyValue (n := m) I) w = topZeroOuter f ∧ energyValue J v = topZeroSlices f :=
  m1_step_transpose_of_types I B T w

end SameUniverse

end ThermalCrystals.Ground.LiftRegularity
