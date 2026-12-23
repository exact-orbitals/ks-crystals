module

public import ThermalCrystals.SpectatorNuclearTransfer
public import ThermalCrystals.NewtonShellLaw
public import ThermalCrystals.CellCoordinates

/-!
# Hardy's inequality for one electron in the Gibbs state

The mean of `|x_i - a|⁻²`, summed over the electrons in a window `U`, is bounded by the local
kinetic energy and the local number of electrons, for every point `a`. The mean in the Gibbs state
is bounded uniformly in the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals


/-- The sum of `|x_i - a|⁻²` over the electrons in `U`. -/
def hardyOneBodyObservable {ι : Type*} [Fintype ι] (U : Set Phys) (pos : ι → Phys)
    (a : Phys) : ℝ≥0∞ :=
  ∑ i, U.indicator (fun _ => (1 : ℝ≥0∞)) (pos i) * ENNReal.ofReal (‖pos i - a‖⁻¹ ^ 2)

theorem hardyOneBodyObservable_measurable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {U : Set Phys} (hU : MeasurableSet U) {pos : α → ι → Phys}
    (hp : ∀ i, Measurable fun q => pos q i) (a : Phys) :
    Measurable fun q => hardyOneBodyObservable U (pos q) a :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_const.indicator hU).comp (hp i)).mul
      ((((hp i).sub measurable_const).norm.inv.pow_const 2).ennreal_ofReal)

theorem hardyOneBodyObservable_ne_top {ι : Type*} [Fintype ι] (U : Set Phys)
    (pos : ι → Phys) (a : Phys) : hardyOneBodyObservable U pos a ≠ ⊤ := by
  unfold hardyOneBodyObservable
  refine (ENNReal.sum_lt_top.mpr fun i _ => ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top).ne
  by_cases h : pos i ∈ U <;> simp [Set.indicator, h]

/-- Hardy's inequality for one electron, for a smooth periodic function. -/
theorem hardy_one_body_core {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U) (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    {u : C(SectorConfig (N + 1), ℂ)} {d : Fin (N + 1) → Fin 3 → C(SectorConfig (N + 1), ℂ)}
    (hd : HasSectorGradient S u d)
    (hsmooth : ∀ (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2) (s : Fin 2),
      ContDiff ℝ ∞ fun z => u (i.insertNth (S.lift id z, s) r))
    (a : Phys) :
    (∫⁻ q, hardyOneBodyObservable U (fun i => chartLift S b (q i).1) a *
        ENNReal.ofReal (‖u q‖ ^ 2) ∂fermionConfigMeasure S (N + 1)) ≤
      8 * hardySectorEnergy S b χ U u (fun i j => d i j) := by
  classical
  let μ := spaceSpinMeasure S
  let p := chartLift S b ∘ (Prod.fst : Cell × Fin 2 → Cell)
  have hp : Measurable p := (measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst
  have hpi (i : Fin (N + 1)) : Measurable fun q : SectorConfig (N + 1) => p (q i) :=
    hp.comp (measurable_pi_apply (X := fun _ : Fin (N + 1) => Cell × Fin 2) i)
  let ρ : SectorConfig (N + 1) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖u q‖ ^ 2)
  have hρ : Measurable ρ := (u.continuous.norm.measurable.pow_const 2).ennreal_ofReal
  let E : Fin (N + 1) → SectorConfig (N + 1) → ℝ≥0∞ :=
    hardyLocalEnergy χ U (fun q i => p (q i)) (fun q => u q) (fun j k q => d j k q)
  have hE : ∀ i, Measurable (E i) :=
    measurable_hardyLocalEnergy hχ hU hpi u.continuous.measurable
      (fun i j => (d i j).continuous.measurable)
  let F (i : Fin (N + 1)) (q : SectorConfig (N + 1)) : ℝ≥0∞ :=
    (p ⁻¹' U).indicator (fun t => hardyPole a (p t)) (q i) * ρ q
  have hF (i : Fin (N + 1)) : Measurable (F i) :=
    (((measurable_hardyPole measurable_const hp).indicator (hU.preimage hp)).comp
      (measurable_pi_apply (X := fun _ : Fin (N + 1) => Cell × Fin 2) i)).mul hρ
  have hobs (q : SectorConfig (N + 1)) :
      hardyOneBodyObservable U (fun i => chartLift S b (q i).1) a * ρ q = ∑ i, F i q := by
    unfold hardyOneBodyObservable
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F]
    congr 1
    by_cases h : chartLift S b (q i).1 ∈ U
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show q i ∈ p ⁻¹' U from h)]
      simp [hardyPole, p, inv_pow]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show q i ∉ p ⁻¹' U from h)]
      simp
  have ht (i : Fin (N + 1)) : (∫⁻ q, F i q ∂fermionConfigMeasure S (N + 1)) ≤
      8 * (∫⁻ q, E i q ∂fermionConfigMeasure S (N + 1)) := by
    change (∫⁻ q, F i q ∂Measure.pi (fun _ => μ)) ≤ 8 * (∫⁻ q, E i q ∂Measure.pi (fun _ => μ))
    rw [lintegral_hardy_tag i (hF i), lintegral_hardy_tag i (hE i),
      ← lintegral_const_mul' 8 _ (by norm_num)]
    apply lintegral_mono
    intro r
    have hslice := hardy_sector_slice S b hU hUD hχ hχc hχD hone hd i r (hsmooth i r) a
    dsimp only at hslice
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) hslice
    simp only [F, Fin.insertNth_apply_same, ρ, Set.indicator]
    split_ifs <;> simp [p]
  calc
    _ = ∫⁻ q, ∑ i, F i q ∂fermionConfigMeasure S (N + 1) := lintegral_congr hobs
    _ = ∑ i, ∫⁻ q, F i q ∂fermionConfigMeasure S (N + 1) :=
      lintegral_finsetSum _ fun i _ => hF i
    _ ≤ ∑ i, 8 * (∫⁻ q, E i q ∂fermionConfigMeasure S (N + 1)) := Finset.sum_le_sum fun i _ => ht i
    _ = _ := by
      rw [← Finset.mul_sum, ← lintegral_finsetSum _ fun i _ => hE i]
      rfl

/-- Hardy's inequality for one electron, for an H¹ state. -/
theorem hardy_one_body_state {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U) (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f) (a : Phys) :
    (∫⁻ q, hardyOneBodyObservable U (fun i => chartLift S b (q i).1) a *
        ENNReal.ofReal (‖f q‖ ^ 2) ∂fermionConfigMeasure S N) ≤
      8 * hardySectorEnergy S b χ U f (fun i j => hardySectorGradient S f i j) := by
  cases N with
  | zero => simp [hardyOneBodyObservable]
  | succ n =>
    have hp i : Measurable fun q : SectorConfig (n + 1) => chartLift S b (q i).1 :=
      ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp
        (measurable_pi_apply (X := fun _ : Fin (n + 1) => Cell × Fin 2) i)
    exact hardy_bound_of_truncations S b hU hχ hχc f hf (hardyOneBodyObservable_measurable hU hp a)
      (fun q => hardyOneBodyObservable_ne_top U _ a) (by norm_num) fun M =>
        hardy_one_body_core S b hU hUD hχ hχc hχD hone (hardyTruncate_hasGradient S M f)
          (hardyTruncate_smoothSlice S M f) a

end ThermalCrystals

namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- Hardy's inequality for one electron in the Gibbs state. -/
theorem GibbsCell.oneBodyHardy_expectation (B : GibbsCell M β l hl) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U)
    (hUD : U ⊆ hardyChartRegion (Λ.supercell l hl) b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (hone : ∀ y ∈ U, χ y = 1) (a : Phys) :
    (∫⁻ q, hardyOneBodyObservable U
        (fun i => chartLift (Λ.supercell l hl) b (q i).1) a ∂B.configurationLaw) ≤
      8 * ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
        hardySectorEnergy (Λ.supercell l hl) b χ U (B.ψ j)
          (fun i k => hardySectorGradient (Λ.supercell l hl) (B.ψ j) i k) := by
  let S := Λ.supercell l hl
  have hp (i : Fin (M.q*l^3)) :
      Measurable (fun q : SectorConfig (M.q*l^3) => chartLift S b (q i).1) :=
    ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp
      (measurable_pi_apply i)
  rw [B.lintegral_observable _ (hardyOneBodyObservable_measurable hU hp a),
    ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro j
  dsimp only
  rw [mul_left_comm]
  apply mul_le_mul_right
  simp_rw [mul_comm (ENNReal.ofReal (‖B.ψ j _‖ ^ 2))]
  exact hardy_one_body_state S b hU hUD hχ hχc hχD hone (B.ψ j) (B.graph j).memH1 a

/-- In the Gibbs state, the mean of `|x_i - a|⁻²`, summed over the electrons in the window, is
bounded uniformly in the supercell. -/
theorem collarOneBodyHardy {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    CollarOneBodyHardy Λ M β := by
  intro R hR
  let χb : ContDiffBump (0:Phys) := ⟨R, 2*R, hR, by linarith⟩
  have hχt : tsupport (χb : Phys → ℝ) = closedBall 0 (2*R) := χb.tsupport_eq
  obtain ⟨Cb, hCb, budget⟩ := gibbs_local_kinetic_bound M hβ
    (R := 2*R) (by positivity) (χ := χb)
    χb.contDiff (le_of_eq hχt) (U := closedBall 0 R) (closedBall_subset_closedBall (by linarith))
  refine ⟨8*Cb, by positivity, ?_⟩
  filter_upwards [eventually_coord_small Λ (2*R)] with l smalll
  intro hl B z _
  have small := smalll hl
  let S := Λ.supercell l hl
  set b := relocChartBase
  set pos := chartLift S b with hposdef
  have hpos (y : Phys) (hy : ‖y‖ ≤ 2*R) : pos (greenProjection S y) = y :=
    (hardyChartPosition_of_small S y (small y hy)).1
  have hregion (y : Phys) (hy : ‖y‖ ≤ 2*R) : y ∈ hardyChartRegion S b :=
    (hardyChartPosition_of_small S y (small y hy)).2
  have hproj (θ : Cell) : greenProjection S (pos θ) = θ := hardyChartPosition_project S b θ
  have hmem (θ : Cell) :
      θ ∈ greenProjection S '' closedBall 0 R ↔ pos θ ∈ closedBall (0:Phys) R := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hpos y ((mem_closedBall_zero_iff.mp hy).trans (by linarith))]; exact hy
    · intro h; exact ⟨pos θ, h, hproj θ⟩
  have hχD : tsupport (χb : Phys → ℝ) ⊆ hardyChartRegion S b := by
    rw [hχt]; intro y hy; exact hregion y (mem_closedBall_zero_iff.mp hy)
  have hUD : closedBall (0:Phys) R ⊆ hardyChartRegion S b := fun y hy =>
    hregion y ((mem_closedBall_zero_iff.mp hy).trans (by linarith))
  have hone : ∀ y ∈ closedBall (0:Phys) R, χb y = 1 := fun y hy => χb.one_of_mem_closedBall hy
  have hexp := B.oneBodyHardy_expectation b measurableSet_closedBall hUD χb.contDiff
    χb.hasCompactSupport hχD hone z
  have hQ := budget l hl B b
  calc
    _ = ∫⁻ q, hardyOneBodyObservable (closedBall 0 R) (fun i => pos (q i).1) z
          ∂B.configurationLaw := by
      apply lintegral_congr
      intro q
      unfold hardyOneBodyObservable
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      by_cases h : (q i).1 ∈ greenProjection S '' closedBall 0 R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hmem _).mp h)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun h' => h ((hmem _).mpr h'))]
    _ ≤ _ := hexp
    _ ≤ 8 * ENNReal.ofReal Cb := mul_le_mul_right hQ _
    _ = ENNReal.ofReal (8*Cb) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end ThermalCrystals.Interacting
