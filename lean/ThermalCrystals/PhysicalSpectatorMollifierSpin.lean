import ThermalCrystals.PhysicalSpectatorW2Base
import ThermalCrystals.PhysicalSpectatorFoldedReadout
import ThermalCrystals.PhysicalSpectatorGibbsReadout

/-! # The physical probability probe in one chosen spin row -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

theorem densityReadoutTest_nonneg (S : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    (x : Phys) {r : ℝ} (hr : 0 < r) (θ : Cell) : 0 ≤ densityReadoutTest S hη x hr θ := by
  change 0 ≤ ∑' m : Fin 3 → ℤ, floorMollifierAt η r _
  exact tsum_nonneg fun _ => hη.nonnegAtScale hr _

theorem densityReadoutTest_mass (S : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η)
    (x : Phys) {r : ℝ} (hr : 0 < r) : (∫ θ, densityReadoutTest S hη x hr θ ∂cellMeasure S) = 1 := by
  let s := floorScaledSmear hη hr
  have eq := (periodizedSmear_mass S s.smooth s.compact).trans s.mass
  change (∫ θ, periodizedSmear S s.profile (toCell (toCoord S x) - θ) ∂cellMeasure S) = _
  rw [cellMeasure,integral_smul_measure,integral_sub_left_eq_self]
  simpa only [cellMeasure,integral_smul_measure] using eq

def spinProbeAmplitude (S : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η) (x : Phys) {r : ℝ}
    (hr : 0 < r) (s : Fin 2) : C(Cell × Fin 2,ℝ) :=
  ⟨fun t => Real.sqrt (densityReadoutTest S hη x hr t.1) * (if t.2 = s then 1 else 0),
    (Real.continuous_sqrt.comp ((densityReadoutTest S hη x hr).continuous.comp continuous_fst)).mul
      ((continuous_of_discreteTopology (f:=fun b : Fin 2 => if b = s then (1:ℝ) else 0)).comp continuous_snd)⟩

theorem spinProbeAmplitude_sq (S : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η) (x : Phys) {r : ℝ}
    (hr : 0 < r) (s : Fin 2) (t : Cell × Fin 2) :
    (spinProbeAmplitude S hη x hr s t)^2 = if t.2 = s then densityReadoutTest S hη x hr t.1 else 0 := by
  by_cases eq : t.2 = s <;> simp [spinProbeAmplitude,eq,Real.sq_sqrt (densityReadoutTest_nonneg S hη x hr t.1)]

theorem spinProbeAmplitude_unit (S : Lattice) {η : Phys → ℝ} (hη : FloorMollifier η) (x : Phys) {r : ℝ}
    (hr : 0 < r) (s : Fin 2) : ‖amplitudeMode S (spinProbeAmplitude S hη x hr s)‖ = 1 := by
  let a := spinProbeAmplitude S hη x hr s
  let F := amplitudeMode S a
  have hs : ‖F‖^2 = 1 := by
    rw [lp_norm_sq]
    have eq : (∫ t, ‖F t‖^2 ∂spaceSpinMeasure S) = ∫ t, a t^2 ∂spaceSpinMeasure S := by
      apply integral_congr_ae
      filter_upwards [amplitude_ae S a] with t ht
      change ‖amplitudeMode S a t‖^2 = _
      rw [ht,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [eq,integral_prod (fun t : Cell × Fin 2 => a t ^ 2)
      ((a.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))]
    simp only [a,spinProbeAmplitude_sq,integral_count,tsum_fintype,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact densityReadoutTest_mass S hη x hr
  exact (sq_eq_one_iff.mp hs).resolve_right (by linarith [norm_nonneg F])

/-- The single-spin occupation cost is bounded by the actual folded physical
measure, with the conventional spin sum and no extra cell-volume factor. -/
theorem GibbsCell.spinProbe_readout_le {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) {η : Phys → ℝ} (hη : FloorMollifier η) (x : Phys) {r : ℝ} (hr : 0 < r) (s : Fin 2) :
    let S := Λ.supercell l hl
    let a := spinProbeAmplitude S hη x hr s
    (∫ q, ∑ i : Fin (M.q*l^3), a (q i)^2 ∂B.configurationLaw) ≤
      ∫ θ, densityReadoutTest Λ hη x hr θ ∂B.primitiveMeasure := by
  intro S a
  rw [← B.mollifier_mass_on_supercell hη x hr]
  apply integral_mono
  · exact (continuous_finsetSum _ fun i _ => (a.continuous.comp (continuous_apply i)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (continuous_finsetSum _ fun i _ => (densityReadoutTest S hη x hr).continuous.comp
      (continuous_fst.comp (continuous_apply i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro q
    apply Finset.sum_le_sum
    intro i _
    rw [spinProbeAmplitude_sq]
    split <;> first | rfl | exact densityReadoutTest_nonneg S hη x hr _

end ThermalCrystals.PhysicalBoundary
