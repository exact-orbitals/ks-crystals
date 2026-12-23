module

public import ThermalCrystals.SpectatorSwapContraction
public import ThermalCrystals.SpectatorInsertionGraph
public import ThermalCrystals.SpectatorMollifierFold
public import ThermalCrystals.SpectatorOccupationBound

/-! # A probability density for one spin -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Interacting
open Spectator
theorem densityAverageTest_nonneg (S : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    (x : Phys) {r : ℝ} (hr : 0 < r) (θ : Cell) : 0 ≤ densityAverageTest S hη x hr θ := by
  change 0 ≤ ∑' m : Fin 3 → ℤ, dilatedProfile η r _
  exact tsum_nonneg fun _ => (hη.dilate hr).nonneg _

theorem densityAverageTest_mass (S : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η)
    (x : Phys) {r : ℝ} (hr : 0 < r) : (∫ θ, densityAverageTest S hη x hr θ ∂cellMeasure S) = 1 := by
  let s := (hη.dilate hr).toNeutral
  have eq := (periodizedSmear_mass S s.smooth s.compact).trans s.mass
  change (∫ θ, periodizedSmear S s.profile (toCell (toCoord S x) - θ) ∂cellMeasure S) = _
  rw [cellMeasure,integral_smul_measure,integral_sub_left_eq_self]
  simpa only [cellMeasure,integral_smul_measure] using eq

/-- The square root of the periodized probability density about `x`, for electrons of spin `s`. -/
def spinMollifierAmplitude (S : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η) (x : Phys) {r : ℝ}
    (hr : 0 < r) (s : Fin 2) : C(Cell × Fin 2,ℝ) :=
  ⟨fun t => Real.sqrt (densityAverageTest S hη x hr t.1) * (if t.2 = s then 1 else 0),
    (Real.continuous_sqrt.comp ((densityAverageTest S hη x hr).continuous.comp continuous_fst)).mul
      ((continuous_of_discreteTopology (f:=fun b : Fin 2 => if b = s then (1:ℝ) else 0)).comp continuous_snd)⟩

theorem spinMollifierAmplitude_sq (S : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η) (x : Phys) {r : ℝ}
    (hr : 0 < r) (s : Fin 2) (t : Cell × Fin 2) :
    (spinMollifierAmplitude S hη x hr s t)^2 = if t.2 = s then densityAverageTest S hη x hr t.1 else 0 := by
  by_cases eq : t.2 = s <;> simp [spinMollifierAmplitude,eq,Real.sq_sqrt (densityAverageTest_nonneg S hη x hr t.1)]

theorem spinMollifierAmplitude_unit (S : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η) (x : Phys) {r : ℝ}
    (hr : 0 < r) (s : Fin 2) : ‖amplitudeMode S (spinMollifierAmplitude S hη x hr s)‖ = 1 := by
  let a := spinMollifierAmplitude S hη x hr s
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
    simp only [a,spinMollifierAmplitude_sq,integral_count,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact densityAverageTest_mass S hη x hr
  exact (sq_eq_one_iff.mp hs).resolve_right (by linarith [norm_nonneg F])

/-- The mean number of electrons of spin `s ∈ T`, weighted by the probability density, is at most
the integral of the density of the electrons with spin in `T` against its periodization over the
primitive lattice. -/
theorem GibbsCell.spinMollifier_average_le {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) {η : Phys → ℝ} (hη : GreenSmear 1 η) (x : Phys) {r : ℝ} (hr : 0 < r)
    {T : Finset (Fin 2)} {s : Fin 2} (hs : s ∈ T) :
    let S := Λ.supercell l hl
    let a := spinMollifierAmplitude S hη x hr s
    (∫ q, ∑ i : Fin (M.q*l^3), a (q i)^2 ∂B.configurationLaw) ≤
      ∫ θ, densityAverageTest Λ hη x hr θ ∂B.spinMeasure T := by
  intro S a
  have probe i : Integrable (fun q => a (q i)^2) B.configurationLaw :=
    ((a.continuous.comp (continuous_apply i)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have test i : Integrable (fun q => densityAverageTest S hη x hr (q i).1) B.configurationLaw :=
    ((densityAverageTest S hη x hr).continuous.comp
      (continuous_fst.comp (continuous_apply i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← B.mollifier_mass_on_supercell hη x hr T,integral_finsetSum _ fun i _ => probe i]
  refine Finset.sum_le_sum fun i _ => ?_
  have hT := measurableSet_spin T i
  rw [← integral_indicator hT]
  refine integral_mono (probe i) ((test i).indicator hT) fun q => ?_
  change a (q i)^2 ≤ _
  rw [spinMollifierAmplitude_sq]
  split_ifs with h
  · have hq : q ∈ {q : SectorConfig (M.q*l^3) | (q i).2 ∈ T} := by change (q i).2 ∈ T; rwa [h]
    rw [indicator_of_mem hq]
  · exact indicator_nonneg (fun _ _ => densityAverageTest_nonneg S hη x hr _) q

end ThermalCrystals.Interacting
