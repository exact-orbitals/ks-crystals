import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.LiftSecondTagFormDomain

/-! # Construct the localized bottom graph in X-first coordinates -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground.LiftRegularity
open private probe_box from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
open private weak_slices swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev flipRow {A : Type*} (f : Space n × Phys → A) (z : Phys × Space n) : A :=
  f z.swap

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomMatch045 (I : F →L[ℝ] H)
    (χ : Cutoff n) (η : Cutoff 3)
    {V : Space n × Phys → F} {f : Space n × Phys → H}
    (mV : MemLp V 2 volume) (mf : MemLp f 2 volume)
    {O : Set (Space n × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] f) :
    (I.compLpL 2 (volume : Measure Phys)).compLpL 2 (volume : Measure (Space n))
      (topZeroBox η χ (flipRow V)) = topZeroBox η χ (flipRow f) := by
  let O' : Set (Phys × Space n) := Prod.swap ⁻¹' O
  have mo : MeasurableSet O' := hO.preimage measurable_swap
  have inside : tsupport (⇑η) ×ˢ tsupport (⇑χ) ⊆ O' := fun _ h => sub ⟨h.2, h.1⟩
  have read : (fun z => I (flipRow V z)) =ᵐ[volume.restrict O'] flipRow f := by
    have sw : MeasurePreserving Prod.swap
        ((volume : Measure Phys).prod (volume : Measure (Space n)))
        ((volume : Measure (Space n)).prod (volume : Measure Phys)) := Measure.measurePreserving_swap
    rw [EventuallyEq, ae_restrict_iff' hO] at bottom
    rw [EventuallyEq, ae_restrict_iff' mo]
    exact sw.quasiMeasurePreserving.ae bottom
  exact topZeroBox_match (n := 3) (m := n) (W := flipRow V) (f := flipRow f)
    I η χ (swap_lp mV) (swap_lp mf) mo inside read


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomY045 (I : F →L[ℝ] H)
    (χ : Cutoff n) (η : Cutoff 3)
    {f : Space n × Phys → H} {dy : Fin 3 → Space n × Phys → H}
    (mf : MemLp f 2 volume) (my : ∀ j, MemLp (dy j) 2 volume)
    (wy : HasMixedWeakGradientY f dy) (q : Column n (Column 3 F))
    (ev : (I.compLpL 2 (volume : Measure Phys)).compLpL 2 (volume : Measure (Space n))
      q = topZeroBox η χ (flipRow f))
    (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
      let Y := fun j => topZeroBox (cutDeriv j η) χ (flipRow f) + topZeroBox η χ (flipRow (dy j))
      let L := I.compLpL 2 (volume : Measure Phys)
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      HasHilbertWeakGradientN (n := 3) (H := H)
        (L (probe (H := Column 3 F) b q))
        (fun j => ⇑(probe (H := Column 3 H) b (Y j))) := by
  intro Y L b
  let c : MemLp (φ * ⇑χ) 2 volume :=
    (hφ.continuous.mul χ.continuous).memLp_of_hasCompactSupport cφ.mul_right
  let U := probe (H := Column 3 H) c (topZeroOuter (flipRow f))
  let dU := fun j => probe (H := Column 3 H) c (topZeroOuter (flipRow (dy j)))
  have h := topZero_outer_weakX (n := 3) (m := n)
    (f := flipRow f) (g := fun j => flipRow (dy j))
    (swap_lp mf) (fun j => swap_lp (my j)) (mixedWeakY_swap wy)
    (hφ.continuous.mul χ.continuous) cφ.mul_right
  have valEq : L (probe (H := Column 3 F) b q) = cutColumn η U :=
    (probe_fiber (n := n) L b q).symm.trans
      ((congrArg (probe (H := Column 3 H) b) ev).trans
        (probe_box η χ (flipRow f) hφ.continuous cφ))
  have grad (j : Fin 3) : probe (H := Column 3 H) b (Y j) =
      cutColumn (cutDeriv j η) U + cutColumn η (dU j) :=
    (map_add (probe (H := Column 3 H) b) (topZeroBox (cutDeriv j η) χ (flipRow f))
      (topZeroBox η χ (flipRow (dy j)))).trans
        (congrArg₂ (· + ·) (probe_box (cutDeriv j η) χ (flipRow f) hφ.continuous cφ)
          (probe_box η χ (flipRow (dy j)) hφ.continuous cφ))
  rw [valEq]
  simp only [grad]
  exact cutColumn_gradient η U dU h

open private topZeroGraphInner from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
attribute [local instance] topZeroGraphInner

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomGraph045 (I : F →L[ℝ] H) (q : Column n (Column 3 F))
    (Y : Fin 3 → Column n (Column 3 H)) (X : Fin n → Column n (Column 3 H))
    (ytest : ∀ (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ),
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      HasHilbertWeakGradientN (n := 3) (H := H)
        (I.compLpL 2 (volume : Measure Phys) (probe (H := Column 3 F) b q))
        (fun j => ⇑(probe (H := Column 3 H) b (Y j))))
    (xweak : HasHilbertWeakGradientN (n := n) (H := Column 3 H)
      ((I.compLpL 2 (volume : Measure Phys)).compLpL 2 volume q) (fun i => X i)) :
    let J := energyValue (n := 3) I
    ∃ v : energyGraph n J,
      (energyTransverse (n := 3) I).compLpL 2 (volume : Measure (Space n))
        (energyTransverse (n := n) J v) = q ∧
      (∀ j : Fin 3, (energyGradient (n := 3) I j).compLpL 2 (volume : Measure (Space n))
        (energyTransverse (n := n) J v) = Y j) ∧
      (∀ i : Fin n, energyGradient (n := n) J i v = X i) :=
  topZero_graph_of_tested_rows (n := 3) (m := n) (F := F) (H := H) I q Y X ytest xweak

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomOuter048 (f : Space n × Phys → H) :
    topZeroOuter (n := 3) (m := n) (flipRow f) = topZeroSlices f := by
  unfold topZeroOuter
  apply congrArg (topZeroSlices (n := n) (m := 3) (H := H))
  funext z
  cases z
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomNS048 (u : Space n → Column 3 H)
    (g : Fin n → Space n → Column 3 H) :
    @HasHilbertWeakGradientN n (Column 3 H) _
      (MeasureTheory.L2.innerProductSpace (𝕜 := ℝ) :
        InnerProductSpace ℝ (Column 3 H)).toNormedSpace u g →
    HasHilbertWeakGradientN (n := n) (H := Column 3 H) u g := by
  intro h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomX048 (I : F →L[ℝ] H) (χ : Cutoff n) (η : Cutoff 3)
    {f : Space n × Phys → H} {dx : Fin n → Space n × Phys → H}
    (mf : MemLp f 2 volume) (mx : ∀ i, MemLp (dx i) 2 volume)
    (wx : HasMixedWeakGradientX f dx) (q : Column n (Column 3 F)) :
    let raw := topZeroBox η χ (flipRow f)
    let X := fun i => topZeroBox η (cutDeriv i χ) (flipRow f) + topZeroBox η χ (flipRow (dx i))
    let L := I.compLpL 2 (volume : Measure Phys)
    L.compLpL 2 (volume : Measure (Space n)) q = raw →
    HasHilbertWeakGradientN (n := n) (H := Column 3 H)
      (L.compLpL 2 (volume : Measure (Space n)) q) (fun i => X i) := by
  intro raw X L ev
  rw [ev]
  have h := cutColumn_gradient χ (topZeroSlices f) (fun i => topZeroSlices (dx i))
    (weak_slices mf mx wx)
  have r := weakGradient_fiber (tagCutMap (H := H) η) (cutColumn χ (topZeroSlices f))
    (fun i => cutColumn (cutDeriv i χ) (topZeroSlices f) + cutColumn χ (topZeroSlices (dx i))) h
  simp only [raw, X, topZeroBox, bottomOuter048]
  simp only [map_add] at r
  refine bottomNS048 (n := n) (H := H) _ _ ?_
  exact r

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomBack048 (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (t : Column n (energyGraph 3 I)) :
    let R : T.Carrier →L[ℝ] ↥(energyGraph 3 I) := T.toGraph.toContinuousLinearMap
    let S : ↥(energyGraph 3 I) →L[ℝ] T.Carrier := T.toGraph.symm.toContinuousLinearMap
    let s : Column n T.Carrier := S.compLpL 2 (volume : Measure (Space n)) t
    R.compLpL 2 (volume : Measure (Space n)) s = t := by
  intro R S s
  apply Lp.ext
  filter_upwards [R.coeFn_compLpL s, S.coeFn_compLpL t] with x ex hx
  change s x = T.toGraph.symm (t x) at hx
  exact ex.trans ((congrArg R hx).trans (T.toGraph.apply_symm_apply (t x)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomRestore048 (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (s : Column n T.Carrier) (t : Column n (energyGraph 3 I))
    (A : ↥(energyGraph 3 I) →L[ℝ] Column 3 H) :
    let R : T.Carrier →L[ℝ] ↥(energyGraph 3 I) := T.toGraph.toContinuousLinearMap
    R.compLpL 2 (volume : Measure (Space n)) s = t →
    (A.comp R).compLpL 2 (volume : Measure (Space n)) s =
      A.compLpL 2 (volume : Measure (Space n)) t := by
  intro R back
  apply Lp.ext
  filter_upwards [(A.comp R).coeFn_compLpL s, A.coeFn_compLpL t,
    R.coeFn_compLpL s] with x hc ha hr
  have e : R (s x) = t x :=
    hr.symm.trans (congrArg (fun u : Column n (energyGraph 3 I) => u x) back)
  exact hc.trans ((congrArg A e).trans ha.symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomWeak049 (J₀ : F →L[ℝ] H) (v : energyGraph n J₀)
    (y : Column n H) (X : Fin n → Column n H)
    (ev : y = energyValue (n := n) J₀ v)
    (gx : ∀ i : Fin n, energyGradient (n := n) J₀ i v = X i) :
    HasHilbertWeakGradientN (n := n) (H := H) y (fun i => X i) := by
  have rows : X = fun i => energyGradient (n := n) J₀ i v := funext fun i => (gx i).symm
  rw [ev, rows]
  exact energyValue_gradient J₀ v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomFinish049 (J : F →L[ℝ] H) (s : Column n F)
    (raw : Column n H) (X : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN (n := n) (H := H)
      (J.compLpL 2 (volume : Measure (Space n)) s) (fun i => X i))
    (val : J.compLpL 2 (volume : Measure (Space n)) s = raw) :
    ∃ u : energyGraph n J, energyValue J u = raw ∧ energyTransverse J u = s ∧
      (∀ i : Fin n, energyGradient J i u = X i) := by
  exact ⟨energyOf (n := n) J s X weak, val, rfl, fun i => gradient_rowsOf s X i⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomRaw049 (I : F →L[ℝ] H)
    (t : Column n (energyGraph 3 I)) (q : Column n (Column 3 F)) (raw : Column n (Column 3 H)) :
    let L := I.compLpL 2 (volume : Measure Phys)
    let A := energyTransverse (n := 3) I
    let J₀ := energyValue (n := 3) I
    L.compLpL 2 (volume : Measure (Space n)) q = raw →
    A.compLpL 2 (volume : Measure (Space n)) t = q →
    J₀.compLpL 2 (volume : Measure (Space n)) t = raw := by
  intro L A J₀ ev tr
  have step : J₀.compLpL 2 (volume : Measure (Space n)) t =
      L.compLpL 2 (volume : Measure (Space n)) (A.compLpL 2 (volume : Measure (Space n)) t) :=
    (fiber_comp A L t).symm
  exact step.trans ((congrArg (L.compLpL 2 (volume : Measure (Space n))) tr).trans ev)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private def bottomRows050 {Q : Type*} (J : F →L[ℝ] H)
    (A : Column n F → Q) (D : Fin 3 → Column n F → Column n H)
    (q : Q) (raw : Column n H) (Y : Fin 3 → Column n H) (X : Fin n → Column n H) : Prop :=
  ∃ u : energyGraph n J,
    energyValue J u = raw ∧ A (energyTransverse J u) = q ∧
    (∀ j : Fin 3, D j (energyTransverse J u) = Y j) ∧
    (∀ i : Fin n, energyGradient J i u = X i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomCarry050 {Q : Type*} {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (J₀ : G →L[ℝ] H) (v : energyGraph n J₀) (J : F →L[ℝ] H)
    (A : Column n F → Q) (D : Fin 3 → Column n F → Column n H)
    (q : Q) (raw : Column n H) (Y : Fin 3 → Column n H) (X : Fin n → Column n H)
    (s : Column n F)
    (value : J.compLpL 2 (volume : Measure (Space n)) s = energyValue (n := n) J₀ v)
    (ev : energyValue (n := n) J₀ v = raw)
    (tr : A s = q) (gy : ∀ j : Fin 3, D j s = Y j)
    (gx : ∀ i : Fin n, energyGradient (n := n) J₀ i v = X i) :
    bottomRows050 (n := n) J A D q raw Y X := by
  have weak := bottomWeak049 (n := n) (F := G) (H := H) J₀ v
    (J.compLpL 2 (volume : Measure (Space n)) s) X value gx
  have doneRows := bottomFinish049 (n := n) (F := F) (H := H) J s raw X weak (value.trans ev)
  unfold bottomRows050
  refine Exists.elim doneRows (fun u out => ?_)
  have ht : energyTransverse J u = s := out.2.1
  exact ⟨u, out.1, (congrArg A ht).trans tr,
    fun j => (congrArg (D j) ht).trans (gy j), out.2.2⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem bottomJoin050 (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (s : Column n T.Carrier) (q : Column n (Column 3 F)) (raw : Column n (Column 3 H))
    (Y : Fin 3 → Column n (Column 3 H)) (X : Fin n → Column n (Column 3 H)) :
    let L := I.compLpL 2 (volume : Measure Phys)
    let J₀ : ↥(energyGraph 3 I) →L[ℝ] Column 3 H := energyValue (n := 3) I
    ∀ v : energyGraph n J₀,
    let t : Column n (energyGraph 3 I) := energyTransverse (n := n) J₀ v
    let R : T.Carrier →L[ℝ] ↥(energyGraph 3 I) := T.toGraph.toContinuousLinearMap
    let J : T.Carrier →L[ℝ] Column 3 H := J₀.comp R
    let A := energyTransverse (n := 3) I
    let D := energyGradient (n := 3) I
    let P : Column n T.Carrier → Column n (Column 3 F) :=
      fun z => (A.comp R).compLpL 2 (volume : Measure (Space n)) z
    let E : Fin 3 → Column n T.Carrier → Column n (Column 3 H) :=
      fun j z => ((D j).comp R).compLpL 2 (volume : Measure (Space n)) z
    L.compLpL 2 (volume : Measure (Space n)) q = raw →
    A.compLpL 2 (volume : Measure (Space n)) t = q →
    (∀ j : Fin 3, (D j).compLpL 2 (volume : Measure (Space n)) t = Y j) →
    (∀ i : Fin n, energyGradient (n := n) J₀ i v = X i) →
    R.compLpL 2 (volume : Measure (Space n)) s = t →
    bottomRows050 (n := n) (F := T.Carrier) (H := Column 3 H)
      (Q := Column n (Column 3 F)) J P E q raw Y X := by
  intro L J₀ v t R J A D P E ev tr gy gx back
  have restore (K : ↥(energyGraph 3 I) →L[ℝ] Column 3 H) :
      (K.comp R).compLpL 2 (volume : Measure (Space n)) s =
        K.compLpL 2 (volume : Measure (Space n)) t :=
    bottomRestore048 (n := n) I B T s t K back
  have transRow : P s = q :=
    (fiber_comp R A s).symm.trans
      ((congrArg (A.compLpL 2 (volume : Measure (Space n))) back).trans tr)
  exact bottomCarry050 (n := n) (F := T.Carrier) (H := Column 3 H)
    (G := ↥(energyGraph 3 I)) (Q := Column n (Column 3 F)) J₀ v J P E q raw Y X s
    (restore J₀) (bottomRaw049 (n := n) I t q raw ev tr) transRow
    (fun j => (restore (D j)).trans (gy j)) gx

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The varying y form on the X-first bottom graph only needs the
localized zeroth spectator form row. Both kinetic gradient families
include the derivatives of the actual spatial cutoffs. -/
theorem topZero_bottom_varying_graph (I : F →L[ℝ] H)
    (B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys))
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (χ : Cutoff n) (η : Cutoff 3)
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
    ∃ u : energyGraph n J,
      energyValue J u = topZeroBox η χ (fun z => f z.swap) ∧
      ((energyTransverse I).comp R).compLpL 2 volume (energyTransverse J u) =
        topZeroBox η χ (fun z => V z.swap) ∧
      (∀ j, ((energyGradient I j).comp R).compLpL 2 volume (energyTransverse J u) =
        topZeroBox (cutDeriv j η) χ (fun z => f z.swap) +
        topZeroBox η χ (fun z => dy j z.swap)) ∧
      (∀ i, energyGradient J i u =
        topZeroBox η (cutDeriv i χ) (fun z => f z.swap) +
        topZeroBox η χ (fun z => dx i z.swap)) := by
  intro R J
  let q := topZeroBox η χ (flipRow V)
  let raw := topZeroBox η χ (flipRow f)
  let Y := fun j => topZeroBox (cutDeriv j η) χ (flipRow f) + topZeroBox η χ (flipRow (dy j))
  let X := fun i => topZeroBox η (cutDeriv i χ) (flipRow f) + topZeroBox η χ (flipRow (dx i))
  let L := I.compLpL 2 (volume : Measure Phys)
  have ev : L.compLpL 2 volume q = raw :=
    bottomMatch045 (n := n) I χ η (V := V) (f := f) mV mf hO sub bottom
  have ytest (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      HasHilbertWeakGradientN (n := 3) (H := H)
        (L (probe (H := Column 3 F) b q))
        (fun j => ⇑(probe (H := Column 3 H) b (Y j))) :=
    bottomY045 (n := n) I χ η (f := f) (dy := dy) mf my wy q ev φ hφ cφ
  have xweak := bottomX048 (n := n) I χ η (f := f) (dx := dx) mf mx wx q ev
  have graph := bottomGraph045 (n := n) (F := F) (H := H) I q Y X ytest xweak
  refine Exists.elim graph (fun v rows => ?_)
  let J₀ : ↥(energyGraph 3 I) →L[ℝ] Column 3 H := energyValue (n := 3) I
  let t : Column n (energyGraph 3 I) := energyTransverse (n := n) J₀ v
  let S : ↥(energyGraph 3 I) →L[ℝ] T.Carrier := T.toGraph.symm.toContinuousLinearMap
  let s : Column n T.Carrier := S.compLpL 2 (volume : Measure (Space n)) t
  have back : R.compLpL 2 (volume : Measure (Space n)) s = t :=
    bottomBack048 (n := n) I B T t
  have joined := bottomJoin050 (n := n) I B T s q raw Y X v ev rows.1 rows.2.1 rows.2.2 back
  unfold bottomRows050 at joined
  exact joined

end ThermalCrystals.Ground.LiftRegularity
