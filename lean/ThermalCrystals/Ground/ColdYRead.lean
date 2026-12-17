import ThermalCrystals.Ground.ColdYObservation
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseRead

/-! # One wide observation for every receiver row of the seed

The physical graph must provide a joint representative f of
the indicated masked derivative. Its wide reading then follows from
the root, with no choice of a second representative.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity
attribute [local instance] GraphTransport.graphInner

variable {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace F] in
/-- Read any word from a root comparison, before specializing the fibre
to the graph of the physical evaluation. -/
private theorem FirstRows.readWord {m p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {V : E →L[ℝ] Column m H} {P : energyGraph 3 V →L[ℝ] Column 3 F}
    {q : Column 3 (Column m H)} (s : FirstRows V P q)
    (A J : H →L[ℝ] H) (χ : Cutoff m) (η : Cutoff 3)
    {Ω : Set Phys} (ho : IsOpen Ω) (sub : tsupport (⇑η) ⊆ Ω)
    {W : List (Fin m) → List (Fin 3) → Space m × Phys → H}
    (jet : IsMixedSobolevJet p 2 W) :
    let X := tagCutMap (H := H) χ
    let K := J.compLpL 2 (volume : Measure (Space m))
    let T := A.compLpL 2 (volume : Measure (Space m))
    let L := T.comp (K.comp X)
    ⇑(L.compLpL 2 volume (energyValue V s.root)) =ᵐ[volume.restrict Ω]
      ⇑(X.compLpL 2 volume (topZeroOuter (W [] []))) →
    ∀ v : List (Fin 3), v.length ≤ 2 →
      ∀ f : Space m × Phys → H, MemLp f 2 volume →
        cutColumn η (K.compLpL 2 volume
          (X.compLpL 2 volume (receiverRow V s.root s.first v))) = topZeroOuter f →
        (A.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices f) =
          m1_box χ η (W [] v) := by
  intro X K T L base v hv f mf row
  exact m1_read_word V A J χ η ho sub s.root s.first s.read jet v hv mf row base

/-- The same evaluation works for the value, the three single
letters and all nine ordered pairs, including repeated indices. -/
theorem observeRows {d : ℕ} {b D D' : ℝ} (I : F →L[ℝ] H) (A J : H →L[ℝ] H)
    (α χ : Cutoff (2*d+3)) (β : Cutoff 3) {Ω : Set Phys} (ho : IsOpen Ω)
    (sx : tsupport (⇑χ) ⊆ ball 0 b) (sy : tsupport (⇑β) ⊆ ball 0 b)
    (flatX : ∀ x ∈ tsupport (⇑χ), α x = 1) (flatY : ∀ y ∈ Ω, β y = 1)
    {u : PartialWaveSpace d × Phys → H}
    {U W : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H}
    (fine : G1RetainedModeJet (d := d) b D u U)
    (wide : G1RetainedModeJet (d := d) b D' (fun z => A (J (u z))) W)
    (seed : YSeed I (topZeroBox α β (U [] [])))
    (η : Cutoff 3) (sub : tsupport (⇑η) ⊆ Ω) :
    let V := energyValue (n := 2*d+3) I
    let X := tagCutMap (H := H) χ
    let K := J.compLpL 2 (volume : Measure (PartialWaveSpace d))
    ∀ v : List (Fin 3), v.length ≤ 2 →
      ∀ f : PartialWaveSpace d × Phys → H, MemLp f 2 volume →
        cutColumn η (K.compLpL 2 volume
          (X.compLpL 2 volume (receiverRow V seed.root seed.first v))) = topZeroOuter f →
        (A.compLpL 2 (volume : Measure Phys)).compLpL 2 volume (topZeroSlices f) =
          m1_box χ η (W [] v) :=
  seed.readWord A J χ η ho sub wide.1
    (observeSeed (d := d) I A J α χ β ho sx sy flatX flatY fine wide seed)

end ThermalCrystals.Ground.ColdGain
