import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0GraphDrift

/-! # Full ordinary remainder on the empty receiver graph -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
variable {d : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3

def m2ReceiverRootCost (χ : Cutoff N) (ω : Cutoff 3) (κ ζ c C : ℝ) (b : List (Fin N)) : ℝ :=
  m2ReceiverXCost χ ω κ C b + topZeroPrincipalCost ζ c (topZeroBoxCost χ ω C) b +
    topZeroYErrorCost χ ω C b + topZeroXErrorCost χ ω C b

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1550000 in
/-- The principal receiver term and both chart errors retain the
old estimates. The only borderline term is the new X drift row. -/
theorem m2_receiver_root_cost (hn : 2 < N)
    (I : F →L[ℝ] H) (inj : Function.Injective I)
    {B : Lp (F →L[ℝ] F) ∞ (volume : Measure Phys)}
    (T : SecondTagFormDomain (energyGraph 3 I) (secondTagVaryingPair I B))
    (χ : Cutoff N) (η : Cutoff 3) (κ ζ c : ℝ)
    {V : Space N × Phys → F} (mV : MemLp V 2 volume)
    {U : List (Fin N) → List (Fin 3) → Space N × Phys → H}
    (jet : IsMixedSobolevJet (d+3) 2 U)
    {C : ℝ} (hC : 0 ≤ C) (cap : mixedJetNormSq U (d+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure (Space N × Phys)),
      U [] [] z = t (‖z.1‖,z.2))
    {O : Set (Space N × Phys)} (hO : MeasurableSet O)
    (sub : tsupport (⇑χ) ×ˢ tsupport (⇑η) ⊆ O)
    (bottom : (fun z => I (V z)) =ᵐ[volume.restrict O] U [] []) :
    let R := T.toGraph.toContinuousLinearMap
    let J := (energyValue I).comp R
    let Y := tagCutMap (H := H) η
    let A := topZeroReceiverCut I inj T η
    let recCut := transverseMask (n := N) J A Y (topZero_receiver_cut_value I inj T η)
    let E := (topZeroChartErrorMap I η).comp R
    ∀ w : energyGraph N J,
      (∀ᵐ x ∂(volume : Measure (Space N)), ∀ᵐ y ∂(volume : Measure Phys),
        x ∈ tsupport (⇑χ) → y ∈ tsupport (⇑η) → energyValue J w x y = U [] [] (x,y)) →
      let kin := originalDriftForcing J κ (fun _ => 0) w +
        ((principalSecondTag I ζ c).comp R).compLpL 2 volume (energyTransverse J w)
      let errY := E.compLpL 2 volume (energyTransverse J w)
      let errX := chartError J χ (recCut w)
      TopZeroHasRows (d+2) (cutColumn χ (Y.compLpL 2 volume kin - errY) - errX)
        (m2ReceiverRootCost χ η κ ζ c C) := by
  intro R J Y A recCut E w read kin errY errX
  have all := topZero_g1_kinetic_rows (p := d+2) (q := 1) I inj T χ η
    mV jet hC cap hO sub bottom w read
  have base := all χ η Subset.rfl Subset.rfl
  have ex : TopZeroHasRows (d+2) errX (topZeroXErrorCost χ η C) :=
    topZero_g1_x_error J A Y (topZero_receiver_cut_value I inj T η) χ η C w
      (fun α ha => ⟨(all α η ha Subset.rfl).1, (all α η ha Subset.rfl).2.1⟩)
  have ey : TopZeroHasRows (d+2) (cutColumn χ errY) (topZeroYErrorCost χ η C) :=
    topZero_g1_y_error I T χ η C w
      (fun β hb => ⟨(all χ β Subset.rfl hb).1, (all χ β Subset.rfl hb).2.2⟩)
  have principal := topZero_g1_principal I T χ η ζ c (topZeroBoxCost χ η C) w base.1 base.2.2
  have matchRows := topZero_g1_kinetic_read I inj T χ η
    (dx := fun i => U [i] []) (dy := fun j => U [] [j])
    mV (jet.memLp [] [] (by simp) (by simp))
    (fun i => jet.memLp [i] [] (by simp) (by simp))
    (fun j => jet.memLp [] [j] (by simp) (by simp))
    (jet.weakX [] [] (by simp) (by simp)) (jet.weakY [] [] (by simp) (by simp))
    hO sub bottom w read
  let Id := ContinuousLinearMap.id ℝ (Column 3 H)
  have one : ‖Id‖ ≤ 1 := Id.opNorm_le_bound zero_le_one (fun x => by rw [one_mul] <;> exact le_rfl)
  have eid (v : Column N (Column 3 H)) : Id.compLpL 2 volume v = v := Lp.ext (Id.coeFn_compLpL v)
  have box_def : cutColumn χ (Y.compLpL 2 volume (topZeroSlices (U [] []))) =
      m1_box χ η (U [] []) := by
    unfold m1_box; rfl
  have drift := m2_receiver_graph_drift hn κ χ η jet cap rad [] (by simp) Id one J A Y
    (topZero_receiver_cut_value I inj T η) w
    (matchRows.1.trans (box_def.trans (eid _).symm))
  let X := tagCutMap (H := Column 3 H) χ
  change TopZeroHasRows (d+2) (X (Y.compLpL 2 volume kin - errY) - errX) _
  dsimp only [kin]
  rw [map_sub X, map_add, map_add X]
  exact topZero_rows_sub (topZero_rows_sub (topZero_rows_add drift principal) ey) ex

end ThermalCrystals.Ground.LiftRegularity
