import ThermalCrystals.Ground.LiftReceiverRow
import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
import ThermalCrystals.Ground.LiftSliceTransport

/-! # Read all receiver observations from one root equality -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity

variable {m p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem box_probe (χ : Cutoff m) (η : Cutoff 3) {g : Space m × Phys → H}
    (mg : MemLp g 2 volume) {φ : Space m → ℝ} (hs : Continuous φ) (hc : HasCompactSupport φ) :
    let b : MemLp φ 2 volume := hs.memLp_of_hasCompactSupport hc
    probe (H := Column 3 H) b (m1_box χ η g) =
      (probe (H := H) b).compLpL 2 (volume : Measure Phys) (topZeroBox χ η g) := by
  intro b
  let c : MemLp (φ * ⇑χ) 2 volume :=
    (hs.mul χ.continuous).memLp_of_hasCompactSupport hc.mul_right
  let P : Column m H →L[ℝ] H := probe (H := H) b
  let Q : Column m H →L[ℝ] H := probe (H := H) c
  let X : Column m H →L[ℝ] Column m H := tagCutMap (H := H) χ
  have pair : P.comp X = Q := ColumnTransport.probe_cut_comp (H := H) χ b c
  let Y := tagCutMap (H := H) η
  let U := topZeroSlices g
  let O := topZeroOuter g
  unfold m1_box
  calc
    _ = probe c (Y.compLpL 2 volume U) :=
      ColumnTransport.probe_cut (H := Column 3 H) χ b c (Y.compLpL 2 volume U)
    _ = Y (probe c U) := ColumnTransport.probe_map Y c U
    _ = cutColumn η (Q.compLpL 2 volume O) :=
      congrArg Y (SliceTransport.probe_slices mg (hs.mul χ.continuous) hc.mul_right)
    _ = Q.compLpL 2 volume (cutColumn η O) := (cutColumn_compLp Q η O).symm
    _ = _ := by
      change Q.compLpL 2 volume (cutColumn η O) =
        P.compLpL 2 volume (X.compLpL 2 volume (cutColumn η O))
      rw [fiber_comp X P, pair]

private theorem box_transfer (A : H →L[ℝ] H) (χ : Cutoff m) (η : Cutoff 3)
    {f g : Space m × Phys → H} (mf : MemLp f 2 volume) (mg : MemLp g 2 volume)
    (eq : (A.compLpL 2 (volume : Measure (Space m))).compLpL 2 volume (topZeroOuter f) =
      topZeroBox χ η g) :
    (A.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices f) = m1_box χ η g := by
  apply topZero_probe_ext (m := m) (H := Column 3 H)
  intro φ hs hc b
  let P : Column m H →L[ℝ] H := probe (H := H) b
  exact (SliceTransport.probe_mapped_slices A mf hs.continuous hc).trans
    ((congrArg (P.compLpL 2 (volume : Measure Phys)) eq).trans
      (box_probe χ η mg hs.continuous hc).symm)

set_option maxHeartbeats 1050000 in
/-- Match the value on the open window, use local weak uniqueness
along the word, then restrict to the smaller cutoff and swap the axes. -/
theorem m1_read_word (V : F →L[ℝ] Column m H) (A J : H →L[ℝ] H)
    (χ : Cutoff m) (η : Cutoff 3) {Ω : Set Phys} (ho : IsOpen Ω) (sub : tsupport (⇑η) ⊆ Ω)
    (w : energyGraph 3 V) (dw : Fin 3 → energyGraph 3 V)
    (read : ∀ i, energyValue V (dw i) = energyGradient V i w)
    {U : List (Fin m) → List (Fin 3) → Space m × Phys → H} (jet : IsMixedSobolevJet p 2 U)
    (v : List (Fin 3)) (hv : v.length ≤ 2) {f : Space m × Phys → H} (mf : MemLp f 2 volume) :
    let X := tagCutMap (H := H) χ
    let K := J.compLpL 2 (volume : Measure (Space m))
    let T := A.compLpL 2 (volume : Measure (Space m))
    let L := T.comp (K.comp X)
    cutColumn η (K.compLpL 2 volume (X.compLpL 2 volume (receiverRow V w dw v))) =
      topZeroOuter f →
    ⇑(L.compLpL 2 volume (energyValue V w)) =ᵐ[volume.restrict Ω]
      ⇑(X.compLpL 2 volume (topZeroOuter (U [] []))) →
    (A.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices f) =
      m1_box χ η (U [] v) := by
  intro X K T L matchY base
  have weak (v : List (Fin 3)) (hv : v.length < 2) :
      HasHilbertWeakGradientN (X.compLpL 2 volume (topZeroOuter (U [] v)))
        (fun i => X.compLpL 2 volume (topZeroOuter (U [] (i::v)))) :=
    weakGradient_fiber X _ (fun i => topZeroOuter (U [] (i::v)))
      (topZero_outer_weakY (jet.memLp [] v (by simp) hv.le)
        (fun i => jet.memLp [] (i::v) (by simp) (by simpa using hv))
        (jet.weakY [] v (by simp) hv))
  let J₀ (v : List (Fin 3)) : Column 3 (Column m H) :=
    X.compLpL 2 (volume : Measure Phys) (topZeroOuter (U [] v))
  have last := weak_word_on_open ho
    (fun t => L.compLpL 2 volume (receiverRow V w dw t)) J₀ v
    (fun t ht => weakGradient_fiber L _ (fun j => receiverRow V w dw (j::t))
      (receiverWeak V w dw read t (ht.trans_le hv)))
    (fun t ht => weak t (ht.trans_le hv)) base
  refine box_transfer A χ η mf (jet.memLp [] v (by simp) hv) ?_
  let d := receiverRow V w dw v
  let u := topZeroOuter (U [] v)
  let T₃ : Column 3 (Column m H) →L[ℝ] Column 3 (Column m H) :=
    T.compLpL 2 (volume : Measure Phys)
  let K₃ : Column 3 (Column m H) →L[ℝ] Column 3 (Column m H) :=
    K.compLpL 2 (volume : Measure Phys)
  let X₃ : Column 3 (Column m H) →L[ℝ] Column 3 (Column m H) :=
    X.compLpL 2 (volume : Measure Phys)
  let L₃ : Column 3 (Column m H) →L[ℝ] Column 3 (Column m H) :=
    L.compLpL 2 (volume : Measure Phys)
  have pack₁ := congrArg T₃ (fiber_comp (n := 3) X K d)
  have pack₂ := fiber_comp (n := 3) (K.comp X) T d
  have pack : T₃ (K₃ (X₃ d)) = L₃ d := pack₁.trans pack₂
  have trim : cutColumn η (L₃ d) = cutColumn η (X₃ u) :=
    cutColumn_of_local η ho sub (L₃ d) (X₃ u) last
  change T₃ (topZeroOuter f) = X₃ (cutColumn η u)
  calc
    _ = T₃ (cutColumn η (K₃ (X₃ d))) := congrArg T₃ matchY.symm
    _ = cutColumn η (T₃ (K₃ (X₃ d))) := cutColumn_compLp (n := 3) T η (K₃ (X₃ d))
    _ = cutColumn η (L₃ d) := congrArg (fun v : Column 3 (Column m H) => cutColumn η v) pack
    _ = cutColumn η (X₃ u) := trim
    _ = _ := (cutColumn_compLp (n := 3) X η u).symm

end ThermalCrystals.Ground.LiftRegularity
