import ThermalCrystals.PhysicalSpectatorRelocationNuclear

/-! # The one-body local Hardy bound in the Gibbs state

For each electron tag in a physical window `U`, the inverse-square distance to
an arbitrary fixed point is controlled by the local kinetic and mass budget of
the physical kets. This is the one-body observable of the fixed-center
two-tag estimate in `GibbsPairsHardy`, proved with the same per-tag slice
bound (`hardy_sector_slice`) and the same smooth-truncation limit, then
averaged in the actual canonical Gibbs mixture with the supercell-uniform
local kinetic budget. It discharges `CollarOneBodyHardy`.
-/

noncomputable section
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals

open private lintegral_hardy_tag hardyPole measurable_hardyPole hardyPhysicalSlice
  hardy_sector_slice hardyTruncateC hardyTruncateGradC hardyTruncate_hasGradient
  hardyTruncate_smoothSlice hardyTruncate_toLp hardyTruncateGrad_tendsto hardy_budget_tendsto
  hardy_limit_of_observable_bounds hardySectorBudget_congr hardyLocalEnergy
  measurable_hardyLocalEnergy from ThermalCrystals.GibbsPairsHardy

/-- The one-body inverse-square observable: every tag whose position lies in
the window `U` contributes its inverse-square distance to the point `a`. -/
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

/-- **One-body Hardy bound on a smooth periodic sector.** The bound holds at
every point `a`, with the constant `8` of the localized Hardy inequality. -/
theorem hardy_one_body_core {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U) (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    {u : C(SectorConfig (N + 1), ℂ)} {d : Fin (N + 1) → Fin 3 → C(SectorConfig (N + 1), ℂ)}
    (hd : HasSectorPhysicalGradient S u d)
    (hsmooth : ∀ (i : Fin (N + 1)) (r : Fin N → Cell × Fin 2) (s : Fin 2),
      ContDiff ℝ ∞ fun z => u (i.insertNth (S.lift id z, s) r))
    (a : Phys) :
    (∫⁻ q, hardyOneBodyObservable U (fun i => hardyChartPosition S b (q i).1) a *
        ENNReal.ofReal (‖u q‖ ^ 2) ∂fermionConfigMeasure S (N + 1)) ≤
      8 * hardySectorBudget S b χ U u (fun i j => d i j) := by
  classical
  let μ := spaceSpinMeasure S
  let p := hardyChartPosition S b ∘ (Prod.fst : Cell × Fin 2 → Cell)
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
      hardyOneBodyObservable U (fun i => hardyChartPosition S b (q i).1) a * ρ q = ∑ i, F i q := by
    unfold hardyOneBodyObservable
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F]
    congr 1
    by_cases h : hardyChartPosition S b (q i).1 ∈ U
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

/-- **One-body Hardy bound for a vector of the physical H¹ sector.** -/
theorem hardy_one_body_state {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U) (hUD : U ⊆ hardyChartRegion S b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion S b) (hone : ∀ y ∈ U, χ y = 1)
    (f : SpaceSpinL2 S N) (hf : sectorMemH1 S f) (a : Phys) :
    (∫⁻ q, hardyOneBodyObservable U (fun i => hardyChartPosition S b (q i).1) a *
        ENNReal.ofReal (‖f q‖ ^ 2) ∂fermionConfigMeasure S N) ≤
      8 * hardySectorBudget S b χ U f (fun i j => hardySectorGradient S f i j) := by
  cases N with
  | zero => simp [hardyOneBodyObservable]
  | succ n =>
    let N := n + 1
    let μ := fermionConfigMeasure S N
    let pos (q : SectorConfig N) (i : Fin N) := hardyChartPosition S b (q i).1
    let u M := hardyTruncateC S M f
    let d M := hardyTruncateGradC S M f
    let fM M := continuousSectorLp S (u M)
    let DM M (i : Fin N) (j : Fin 3) := continuousSectorLp S (d M i j)
    let Q := hardySectorBudget S b χ U f (fun i j => hardySectorGradient S f i j)
    let EM M := hardySectorBudget S b χ U (fM M) (fun i j => DM M i j)
    have hM (M : ℕ) : fM M = sectorTruncate S M f := hardyTruncate_toLp S M f
    have hL2 : Tendsto fM atTop (𝓝 f) :=
      (show fM = _ from funext hM) ▸ sectorTruncate_tendsto_L2 S f
    have hE : Tendsto EM atTop (𝓝 Q) :=
      (hardy_budget_tendsto S b hχ hχc hU hL2 (hardyTruncateGrad_tendsto S f hf)).1
    have hEeq (M : ℕ) : EM M = hardySectorBudget S b χ U (u M) (fun i j => d M i j) :=
      hardySectorBudget_congr S b χ U
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (u M))
        (fun i j => ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (d M i j))
    have haeq (M : ℕ) (O : SectorConfig N → ℝ≥0∞) :
        (∫⁻ q, O q * ENNReal.ofReal (‖fM M q‖ ^ 2) ∂μ) =
          ∫⁻ q, O q * ENNReal.ofReal (‖u M q‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (u M)] with q hq
      exact congrArg (fun z : ℂ => O q * ENNReal.ofReal (‖z‖ ^ 2)) hq
    have hp i : Measurable fun q => pos q i :=
      ((measurePreserving_hardyChartPosition S b).measurable.comp measurable_fst).comp
        (measurable_pi_apply (X := fun _ : Fin N => Cell × Fin 2) i)
    apply hardy_limit_of_observable_bounds hL2 (hardyOneBodyObservable_measurable hU hp a)
      (fun q => hardyOneBodyObservable_ne_top U (pos q) a) hE (by norm_num)
    intro M
    rw [haeq, hEeq]
    exact hardy_one_body_core S b hU hUD hχ hχc hχD hone (hardyTruncate_hasGradient S M f)
      (fun i r s => hardyTruncate_smoothSlice S M f i r s) a

end ThermalCrystals

namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- **The one-body Hardy observable in the actual Gibbs configuration law.**
The canonical weights and spin trace are those of the configuration law; the
budget is the Gibbs-averaged localized kinetic and mass form. -/
theorem GibbsCell.oneBodyHardy_expectation (B : GibbsCell M β l hl) (b : Fin 3 → ℝ)
    {U : Set Phys} (hU : MeasurableSet U)
    (hUD : U ⊆ hardyChartRegion (Λ.supercell l hl) b) {χ : Phys → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχD : tsupport χ ⊆ hardyChartRegion (Λ.supercell l hl) b)
    (hone : ∀ y ∈ U, χ y = 1) (a : Phys) :
    (∫⁻ q, hardyOneBodyObservable U
        (fun i => hardyChartPosition (Λ.supercell l hl) b (q i).1) a ∂B.configurationLaw) ≤
      8 * ∑' j, ENNReal.ofReal (canonicalGibbs B.levels j) *
        hardySectorBudget (Λ.supercell l hl) b χ U (B.ψ j)
          (fun i k => hardySectorGradient (Λ.supercell l hl) (B.ψ j) i k) := by
  let S := Λ.supercell l hl
  have hp (i : Fin (M.q*l^3)) :
      Measurable (fun q : SectorConfig (M.q*l^3) => hardyChartPosition S b (q i).1) :=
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

/-- **`CollarOneBodyHardy` holds at every positive temperature.** The proof
uses only the supercell-uniform local kinetic budget, whose Newton, Poisson and
Weyl inputs are all proved in the library. The bound holds at every fixed
point, so the restriction `‖z‖ ≤ 4R` is not used. -/
theorem collarOneBodyHardy_proved {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ} (hβ : 0 < β) :
    CollarOneBodyHardy Λ M β := by
  intro R hR
  let χb : ContDiffBump (0:Phys) := ⟨R, 2*R, hR, by linarith⟩
  have hχt : tsupport (χb : Phys → ℝ) = closedBall 0 (2*R) := χb.tsupport_eq
  obtain ⟨Cb, hCb, budget⟩ := gibbs_local_kinetic_budget M hβ newtonEnclosedMassLaw
    euclidean_newton_poisson euclidean_harmonic_weyl (R := 2*R) (by positivity) (χ := χb)
    χb.contDiff (le_of_eq hχt) (U := closedBall 0 R) (closedBall_subset_closedBall (by linarith))
  refine ⟨8*Cb, by positivity, ?_⟩
  filter_upwards [eventually_coord_small Λ (2*R)] with l smalll
  intro hl B z _
  have small := smalll hl
  let S := Λ.supercell l hl
  set b := relocChartBase
  set pos := hardyChartPosition S b with hposdef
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

/-- `CollarRelocationCost` from the far-field piece alone, at every positive
temperature. -/
theorem collarRelocationCost_of_farField {Λ : Lattice} (M : NeutralMotif Λ) {β : ℝ}
    (hβ : 0 < β) (hFar : CollarFarFieldCost Λ M β) : CollarRelocationCost Λ M β :=
  collarRelocationCost_of_far_hardy M hβ newtonEnclosedMassLaw hFar (collarOneBodyHardy_proved M hβ)

end ThermalCrystals.PhysicalBoundary
