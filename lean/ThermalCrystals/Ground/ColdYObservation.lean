import ThermalCrystals.Ground.ColdYColumn
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphBox
import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.MixedRetainedMode

/-! # Match the observed Y root to the incoming rows

The Y estimate uses a mask J. Its output is observed with A.
Match their composition once, on the empty word. An X cutoff
inside the plateau of the seed and an open Y plateau suffice.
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

/-- Matching the two empty words on the padded ball identifies the observed
column on every product of cutoffs supported there. -/
theorem matchModeBox {d : ℕ} {b D D' : ℝ} (B : H →L[ℝ] H)
    (χ : Cutoff (2*d+3)) (β : Cutoff 3)
    (sx : tsupport (⇑χ) ⊆ ball 0 b) (sy : tsupport (⇑β) ⊆ ball 0 b)
    {u : PartialWaveSpace d × Phys → H}
    {U W : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H}
    (fine : G1RetainedModeJet (d := d) b D u U)
    (wide : G1RetainedModeJet (d := d) b D' (fun z => B (u z)) W) :
    (B.compLpL 2 (volume : Measure (PartialWaveSpace d))).compLpL 2 volume
      (topZeroBox χ β (U [] [])) = topZeroBox χ β (W [] []) := by
  refine topZeroBox_match B χ β (fine.1.memLp [] [] (by simp) (by simp))
    (wide.1.memLp [] [] (by simp) (by simp)) (O := ball 0 b) measurableSet_ball
    ((Set.prod_mono sx sy).trans (ball_prod_same _ _ _).subset) ?_
  filter_upwards [fine.2.2, wide.2.2] with z a t
  exact (congrArg B a).trans t.symm

private theorem onPlateau {n : ℕ} (α χ : Cutoff n) (β : Cutoff 3)
    (flat : ∀ x ∈ tsupport (⇑χ), α x = 1) (u : Space n × Phys → H) :
    (tagCutMap χ).compLpL 2 volume (topZeroBox α β u) = topZeroBox χ β u := by
  have shrink : (tagCutMap (H := H) χ).comp (tagCutMap α) = tagCutMap χ :=
    ContinuousLinearMap.ext fun v => cutColumn_plateau χ α flat v
  unfold topZeroBox
  rw [fiber_comp, shrink]

/-- A cutoff is invisible on its plateau, also for a Hilbert-valued column. -/
private theorem onReceiver (β : Cutoff 3) {Ω : Set Phys} (ho : IsOpen Ω)
    (flat : ∀ y ∈ Ω, β y = 1) (v : Column 3 H) :
    ⇑(cutColumn β v) =ᵐ[volume.restrict Ω] ⇑v := by
  filter_upwards [ae_restrict_of_ae (cutColumn_ae β v), ae_restrict_mem ho.measurableSet]
    with y cut hy
  exact cut.trans (by rw [flat y hy, one_smul])

/-- Factor the observation and remove the Y cutoff on its plateau.
This step works on any Hilbert fibre, before taking it to be an X column. -/
private theorem observeWindow (X M L : H →L[ℝ] H) (act : ∀ z, L z = M (X z))
    (β : Cutoff 3) {Ω : Set Phys} (ho : IsOpen Ω) (flat : ∀ y ∈ Ω, β y = 1)
    (v : Column 3 H) {r s t : Column 3 H} (value : r = s)
    (narrow : X.compLpL 2 volume s = t)
    (hit : M.compLpL 2 volume t = X.compLpL 2 volume (cutColumn β v)) :
    ⇑(L.compLpL 2 volume r) =ᵐ[volume.restrict Ω] ⇑(X.compLpL 2 volume v) := by
  rw [ColumnTransport.factor (n := 3) X M L act r, value, narrow, hit, cutColumn_compLp X β v]
  exact onReceiver β ho flat _

/-- This is the empty-word equality for the two successive local
weak derivative comparisons. The bound on the observed
rows comes from the incoming jet. The norm of A may vary with the cell. -/
theorem observeSeed {d : ℕ} {b D D' : ℝ} (I : F →L[ℝ] H) (A J : H →L[ℝ] H)
    (α χ : Cutoff (2*d+3)) (β : Cutoff 3) {Ω : Set Phys} (ho : IsOpen Ω)
    (sx : tsupport (⇑χ) ⊆ ball 0 b) (sy : tsupport (⇑β) ⊆ ball 0 b)
    (flatX : ∀ x ∈ tsupport (⇑χ), α x = 1) (flatY : ∀ y ∈ Ω, β y = 1)
    {u : PartialWaveSpace d × Phys → H}
    {U W : List (Fin (2*d+3)) → List (Fin 3) → PartialWaveSpace d × Phys → H}
    (fine : G1RetainedModeJet (d := d) b D u U)
    (wide : G1RetainedModeJet (d := d) b D' (fun z => A (J (u z))) W)
    (seed : YSeed I (topZeroBox α β (U [] []))) :
    let V := energyValue (n := 2*d+3) I
    let X := tagCutMap (H := H) χ
    let K := J.compLpL 2 (volume : Measure (PartialWaveSpace d))
    let T := A.compLpL 2 (volume : Measure (PartialWaveSpace d))
    let L := T.comp (K.comp X)
    ⇑(L.compLpL 2 volume (energyValue V seed.root)) =ᵐ[volume.restrict Ω]
      ⇑(X.compLpL 2 volume (topZeroOuter (W [] []))) := by
  intro V X K T L
  let M := (A.comp J).compLpL 2 (volume : Measure (PartialWaveSpace d))
  have hit := matchModeBox (d := d) (A.comp J) χ β sx sy fine wide
  exact observeWindow X M L (fun u => fiber_comp J A (X u)) β ho flatY
    (topZeroOuter (W [] [])) seed.value (onPlateau α χ β flatX (U [] [])) hit

end ThermalCrystals.Ground.ColdGain
