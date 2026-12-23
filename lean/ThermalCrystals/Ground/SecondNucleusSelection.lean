module

public import ThermalCrystals.Ground.SelectedColumnL2
public import ThermalCrystals.Ground.SecondTraceAverages
public import ThermalCrystals.Ground.FirstTagSourceColumn
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.RetainedTraceValue
public import ThermalCrystals.Ground.NestedTwoTagMasks
public import ThermalCrystals.Ground.OneHoleSelectedSpectatorRegularity
public import ThermalCrystals.Ground.SingleSelection
public import ThermalCrystals.Ground.TwoHoleOrbitalGeometry
public import ThermalCrystals.Ground.TwoHoleLiftBase
public import ThermalCrystals.Ground.MixedSobolevPointValue

/-! # Holding one more electron, tested near the second nucleus

Hold one spectator of a one-tag column at `R + y` and integrate over `y` against a bounded weight.
For the chart column, its angular coefficients and its lifted profiles the result is the
corresponding integral of the two-tag column. The smooth two-hole mask absorbs a one-hole mask with
smaller holes. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal

namespace ThermalCrystals.Ground

section Weighted

variable {α : Type*} [MeasurableSpace α] {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K]

/-- `L²` functions are integrable against a bounded weight on a set of finite measure. -/
theorem integrableOn_weight_smul_Lp {μ : Measure α} {s : Set α} (hs : μ s ≠ ∞) {φ : α → ℂ}
    (hφm : AEStronglyMeasurable φ μ) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C) (f : Lp K 2 μ) :
    IntegrableOn (fun x => φ x • f x) s μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hf : Integrable (fun x => f x) (μ.restrict s) :=
    ((Lp.memLp f).restrict s).integrable one_le_two
  exact hf.bdd_smul C hφm.restrict (ae_of_all _ fun x => hφ x)

omit [InnerProductSpace ℂ K] in
/-- Cauchy–Schwarz on a set of finite measure: `∫_s ‖f‖ ≤ μ(s)^{1/2} ‖f‖₂`. -/
theorem integral_norm_le_sqrt_measure_mul_norm {μ : Measure α} {s : Set α} (hs : μ s ≠ ∞)
    (f : Lp K 2 μ) :
    ∫ x in s, ‖f x‖ ∂μ ≤ (μ s).toReal ^ (1 / 2 : ℝ) * ‖f‖ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
  have hf : AEStronglyMeasurable (fun x => f x) (μ.restrict s) :=
    (Lp.aestronglyMeasurable f).restrict
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hf
  have h2 : eLpNorm (fun x => f x) 2 (μ.restrict s) ≤ eLpNorm (fun x => f x) 2 μ :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  rw [Measure.restrict_apply_univ] at h1
  have hint : Integrable (fun x => f x) (μ.restrict s) :=
    ((Lp.memLp f).restrict s).integrable one_le_two
  have heq : ∫ x in s, ‖f x‖ ∂μ = (eLpNorm (fun x => f x) 1 (μ.restrict s)).toReal := by
    rw [integral_norm_eq_lintegral_eNorm hf, eLpNorm_one_eq_lintegral_eNorm]
    exact hf
  have hexp : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hexp] at h1
  rw [heq, mul_comm]
  have hfin2 : eLpNorm (fun x => f x) 2 μ ≠ ∞ := Lp.eLpNorm_ne_top f
  have hfinμ : (μ s) ^ (1 / 2 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hs
  calc (eLpNorm (fun x => f x) 1 (μ.restrict s)).toReal
      ≤ (eLpNorm (fun x => f x) 2 μ * μ s ^ (1 / 2 : ℝ)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hfin2 hfinμ) (h1.trans ?_)
        gcongr
    _ = ‖f‖ * (μ s).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Lp.norm_def]

/-- **Weighted set integral on `L²`.** -/
def weightedSetIntegral (μ : Measure α) {s : Set α} (hs : μ s ≠ ∞) (φ : α → ℂ)
    (hφm : AEStronglyMeasurable φ μ) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C) :
    Lp K 2 μ →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x in s, φ x • f x ∂μ
      map_add' := fun f g => by
        rw [← integral_add (integrableOn_weight_smul_Lp hs hφm hφ f)
          (integrableOn_weight_smul_Lp hs hφm hφ g)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with x hx
        rw [hx, Pi.add_apply, smul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul a f)] with x hx
        rw [hx, Pi.smul_apply, smul_comm] }
    (max C 0 * (μ s).toReal ^ (1 / 2 : ℝ)) fun f => by
      change ‖∫ x in s, φ x • f x ∂μ‖ ≤ _
      have hC : 0 ≤ max C 0 := le_max_right _ _
      calc ‖∫ x in s, φ x • f x ∂μ‖ ≤ ∫ x in s, ‖φ x • f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in s, max C 0 * ‖f x‖ ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_
              (ae_of_all _ fun x => ?_)
            · have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hs
              exact (((Lp.memLp f).restrict s).integrable one_le_two).norm.const_mul _
            · change ‖φ x • f x‖ ≤ max C 0 * ‖f x‖
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right ((hφ x).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max C 0 * ∫ x in s, ‖f x‖ ∂μ := integral_const_mul _ _
        _ ≤ max C 0 * ((μ s).toReal ^ (1 / 2 : ℝ) * ‖f‖) :=
            mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_measure_mul_norm hs f) hC
        _ = _ := by ring

end Weighted

section ChartPull

open Transport

variable (S : Lattice) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Displacements `y` with `R + y` in the fundamental chart region centred at `R`. -/
def chartDisp (R : Phys) : Set Phys :=
  (fun y => R + y) ⁻¹' hardyChartRegion S (centredChart S R)

theorem measurableSet_chartDisp (R : Phys) : MeasurableSet (chartDisp S R) :=
  (measurableSet_chartRegion S R).preimage (measurable_const_add R)

/-- The projection is measure preserving from a fundamental chart region onto the cell. -/
theorem measurePreserving_reducePosition_chartRegion (c : Phys) :
    MeasurePreserving (Interacting.reducePosition S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) (cellMeasure S) := by
  have hchart : MeasurePreserving (chartPoint S c) (cellMeasure S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  refine ⟨measurable_reducePosition S, ?_⟩
  have hid : Interacting.reducePosition S ∘ chartPoint S c = id := funext (reducePosition_chartPoint S c)
  rw [← hchart.map_eq, Measure.map_map (measurable_reducePosition S) hchart.measurable, hid,
    Measure.map_id]

/-- `y ↦ reducePosition S (R + y)` is measure preserving from the chart displacements onto the cell.
-/
theorem measurePreserving_chartDisp (R : Phys) :
    MeasurePreserving (fun y => Interacting.reducePosition S (R + y))
      ((volume : Measure Phys).restrict (chartDisp S R)) (cellMeasure S) :=
  (measurePreserving_reducePosition_chartRegion S R).comp
    ((measurePreserving_add_left (volume : Measure Phys) R).restrict_preimage
      (measurableSet_chartRegion S R))

/-- Pullback of `L²(Cell; K)` to the chart displacements at `R`. -/
def chartPull (R : Phys) :
    Lp K 2 (cellMeasure S) →L[ℂ] Lp K 2 ((volume : Measure Phys).restrict (chartDisp S R)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y => Interacting.reducePosition S (R + y))
    (measurePreserving_chartDisp S R)).toContinuousLinearMap

theorem chartPull_coe (R : Phys) (g : Lp K 2 (cellMeasure S)) :
    chartPull S R g =ᵐ[(volume : Measure Phys).restrict (chartDisp S R)]
      fun y => g (Interacting.reducePosition S (R + y)) :=
  Lp.coeFn_compMeasurePreserving g (measurePreserving_chartDisp S R)

/-- An almost-everywhere property on the cell pulls back to almost every chart displacement. -/
theorem ae_chartDisp_of_ae {R : Phys} {P : Cell → Prop} (h : ∀ᵐ θ ∂cellMeasure S, P θ) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict (chartDisp S R), P (Interacting.reducePosition S (R + y)) :=
  (measurePreserving_chartDisp S R).quasiMeasurePreserving.ae h

/-- **Test functional at `R`:** `g ↦ ∫_{y ∈ s} φ y • g (reducePosition S (R + y)) dy` on
`L²(Cell; K)`, for a measurable `s ⊆ chartDisp S R` of finite volume and a bounded weight `φ`. -/
def chartTest (R : Phys) {s : Set Phys} (hs : (volume : Measure Phys).restrict (chartDisp S R) s ≠ ∞)
    (φ : Phys → ℂ) (hφm : AEStronglyMeasurable φ volume) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C) :
    Lp K 2 (cellMeasure S) →L[ℂ] K :=
  (weightedSetIntegral _ hs φ hφm.restrict hφ).comp (chartPull S R)

theorem chartTest_apply (R : Phys) {s : Set Phys} (hsm : MeasurableSet s)
    (hsub : s ⊆ chartDisp S R)
    (hs : (volume : Measure Phys).restrict (chartDisp S R) s ≠ ∞)
    (φ : Phys → ℂ) (hφm : AEStronglyMeasurable φ volume) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C)
    (g : Lp K 2 (cellMeasure S)) :
    chartTest S R hs φ hφm hφ g = ∫ y in s, φ y • g (Interacting.reducePosition S (R + y)) := by
  change ∫ y in s, φ y • (chartPull S R g) y ∂(volume.restrict (chartDisp S R)) = _
  rw [Measure.restrict_restrict hsm, Set.inter_eq_self_of_subset_left hsub]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (chartPull_coe S R g)] with y hy
  rw [hy]

/-- Single selection followed by a pointwise continuous linear map `A` on the two-tag fibre. -/
def selectionMap {n m : ℕ} (hn : n = m + 1) (A : ColumnSpace' S m →L[ℂ] ColumnSpace' S m) :
    ColumnSpace S n →L[ℂ] Lp (ColumnSpace' S m) 2 (cellMeasure S) :=
  (A.compLpL 2 (cellMeasure S)).comp (selectionL2 S hn)

theorem selectionMap_coe {n m : ℕ} (hn : n = m + 1) (A : ColumnSpace' S m →L[ℂ] ColumnSpace' S m)
    (v : ColumnSpace S n) :
    selectionMap S hn A v =ᵐ[cellMeasure S] fun θ => A (holdOneMoreL2 S hn v θ) := by
  filter_upwards [A.coeFn_compLpL (selectionL2 S hn v), selectionL2_coe S hn v] with θ h1 h2
  change (A.compLpL 2 (cellMeasure S) (selectionL2 S hn v)) θ = _
  rw [h1, h2]

end ChartPull

section Sphere

/-- Finite integrals have finite integrals on almost every sphere. -/
theorem ae_lintegral_sphere_lt_top {G : Phys → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ x, G x < ∞) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), ∫⁻ ω, G (r • (ω : Phys)) ∂sphMeasure < ∞ := by
  rw [lintegral_polar_radial hG] at hfin
  have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2) *
      ∫⁻ ω, G (r • (ω : Phys)) ∂sphMeasure := by
    refine (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul ?_
    exact (hG.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))).lintegral_prod_right'
  filter_upwards [ae_lt_top' hmeas.aemeasurable hfin.ne, ae_restrict_mem measurableSet_Ioi]
    with r hr hr0
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos hr0 2
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.mul_top hr2] at hr
  exact lt_irrefl _ hr

/-- A function integrable on a ball is integrable on almost every sphere of smaller radius. -/
theorem ae_integrable_sphere_of_integrableOn {H : Type*} [NormedAddCommGroup H] {f : Phys → H}
    {ρ : ℝ} (hf : IntegrableOn f (ball (0 : Phys) ρ)) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r < ρ →
      Integrable (fun ω : sphere (0 : Phys) 1 => f (r • (ω : Phys))) sphMeasure := by
  have hi : Integrable ((ball (0 : Phys) ρ).indicator f) :=
    (integrable_indicator_iff measurableSet_ball).2 hf
  set u := hi.1.mk _ with hu_def
  have hu : StronglyMeasurable u := hi.1.stronglyMeasurable_mk
  have hfu : (ball (0 : Phys) ρ).indicator f =ᵐ[volume] u := hi.1.ae_eq_mk
  have hfin : ∫⁻ x, ‖u x‖ₑ < ∞ := (hi.congr hfu).2
  filter_upwards [ae_lintegral_sphere_lt_top hu.eNorm hfin, ae_sphere_of_ae hfu,
    ae_restrict_mem measurableSet_Ioi] with r hr hru hr0 hrρ
  have hmu : StronglyMeasurable fun ω : sphere (0 : Phys) 1 => u (r • (ω : Phys)) :=
    hu.comp_measurable (measurable_subtype_coe.const_smul r)
  refine (Integrable.congr ⟨hmu.aestronglyMeasurable, hr⟩ ?_)
  filter_upwards [hru] with ω hω
  have hn : r • (ω : Phys) ∈ ball (0 : Phys) ρ := by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0.le]
    exact hrρ
  rw [← hω, indicator_of_mem hn]

end Sphere

/-- Real and complex scalars commute on two-tag column spaces. -/
theorem smulCommClass_columnSpace' (S : Lattice) (m : ℕ) : SMulCommClass ℝ ℂ (ColumnSpace' S m) :=
  ⟨fun a b v => by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul a (b • v), Lp.coeFn_smul b v, Lp.coeFn_smul b (a • v),
      Lp.coeFn_smul a v] with p h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring⟩

section PointValue

/-- Bounded spectator multipliers commute. -/
theorem spectatorMul'_mask_comm (S : Lattice) {n : ℕ} {g h : TwoColumnIndex n → ℝ} (hg : Measurable g)
    (hh : Measurable h) {B C : ℝ} (hgB : ∀ p, |g p| ≤ B) (hhC : ∀ p, |h p| ≤ C)
    (u : ColumnSpace' S n) :
    spectatorMul' S n g (spectatorMul' S n h u) = spectatorMul' S n h (spectatorMul' S n g u) := by
  refine Lp.ext ?_
  filter_upwards [spectatorMul'_coe hg hgB (spectatorMul' S n h u), spectatorMul'_coe hh hhC u,
    spectatorMul'_coe hh hhC (spectatorMul' S n g u), spectatorMul'_coe hg hgB u]
    with p h1 h2 h3 h4
  rw [h1, h2, h3, h4, mul_left_comm]

/-- The one-hole mask on the remaining spectators commutes with the smooth two-hole mask. -/
theorem nuclearCutoffMask_twoHoleSmoothMask_comm (S : Lattice) (m : ℕ) (c c' R : Cell) (δ t : ℝ)
    (u : ColumnSpace' S m) :
    nuclearCutoffMask S m c δ (twoHoleSmoothMask S m c' R t u) =
      twoHoleSmoothMask S m c' R t (nuclearCutoffMask S m c δ u) :=
  spectatorMul'_mask_comm S (measurable_nuclearCutoff c δ m) (measurable_twoHoleSmooth c' R t m)
    (abs_nuclearCutoff_le c δ m) (abs_twoHoleSmooth_le c' R t m) u

theorem norm_nuclearCutoffMask_le (S : Lattice) (m : ℕ) (c : Cell) (δ : ℝ) :
    ‖nuclearCutoffMask S m c δ‖ ≤ 1 :=
  norm_spectatorMul'_le (measurable_nuclearCutoff c δ m) zero_le_one
    (abs_nuclearCutoff_le c δ m)

/-- If the mask at `t₀` of `P` is the one-hole mask of `x` times a number of modulus at most one,
then the mask of `P` at a larger scale is bounded by the mask of `x` at an intermediate scale. -/
theorem norm_twoHoleSmoothMask_le_of_eq (S : Lattice) (m : ℕ) (cc cR c' : Cell) {t₀ t₁ t₂ : ℝ}
    (h0 : 0 < t₀) (h01 : 2 * t₀ ≤ t₁) (h12 : 2 * t₁ ≤ t₂) (δ : ℝ) (P x : ColumnSpace' S m)
    {α : ℂ} (hα : ‖α‖ ≤ 1) (hP : twoHoleSmoothMask S m cc cR t₀ P = α • nuclearCutoffMask S m c' δ x) :
    ‖twoHoleSmoothMask S m cc cR t₂ P‖ ≤ ‖twoHoleSmoothMask S m cc cR t₁ x‖ := by
  have h1 : 0 < t₁ := by linarith
  rw [← twoHoleSmoothMask_comp_of_two_le S m cc cR h1 h12 P,
    ← twoHoleSmoothMask_comp_of_two_le S m cc cR h0 h01 P, hP, map_smul,
    ← nuclearCutoffMask_twoHoleSmoothMask_comm]
  calc ‖twoHoleSmoothMask S m cc cR t₂ (α • nuclearCutoffMask S m c' δ (twoHoleSmoothMask S m cc cR t₁ x))‖
      ≤ ‖α • nuclearCutoffMask S m c' δ (twoHoleSmoothMask S m cc cR t₁ x)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_twoHoleSmoothMask_le S m cc cR t₂))
    _ ≤ ‖nuclearCutoffMask S m c' δ (twoHoleSmoothMask S m cc cR t₁ x)‖ := by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hα
    _ ≤ ‖twoHoleSmoothMask S m cc cR t₁ x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_nuclearCutoffMask_le S m c' δ))

end PointValue

section Ground

open Transport

/-- Small balls of displacements lie in the chart at `R`. -/
theorem ball_subset_chartDisp (S : Lattice) (R : Phys) {ρ : ℝ}
    (hfit : ‖toCoordCLM S‖ * ρ < 1 / 2) : ball (0 : Phys) ρ ⊆ chartDisp S R := fun y hy =>
  GroundCell.mem_chartRegion S hfit (show R + y ∈ ball R ρ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hy)

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Tested single selection of the chart column.** For almost every `x`, testing the selected
chart column `A 𝒮(F(c + x))` near `R` gives the set integral of `A` applied to the two-hole chart
column. -/
theorem ae_chartTest_selectionL2_chartColumn (hN : 2 ≤ M.q * l ^ 3)
    (c R : Phys) {s : Set Phys}
    (hsm : MeasurableSet s) (hsub : s ⊆ chartDisp (Λ.supercell l hl) R)
    (hs : (volume : Measure Phys).restrict (chartDisp (Λ.supercell l hl) R) s ≠ ∞)
    (φ : Phys → ℂ) (hφm : AEStronglyMeasurable φ volume) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C)
    (A : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
    ∀ᵐ x : Phys,
      chartTest (Λ.supercell l hl) R hs φ hφm hφ
          (selectionMap (Λ.supercell l hl) (spectators_eq_succ hN) A (E.chartColumn c x)) =
        ∫ y in s, φ y • A (E.twoHoleChartColumn hN c R (x, y)) := by
  let S := Λ.supercell l hl
  let P : Cell → Prop := fun x' => ∀ᵐ θ ∂cellMeasure S,
      holdOneMoreL2 S (spectators_eq_succ hN) (E.column x') θ = E.twoColumn hN (x', θ)
  have h0 : ∀ᵐ x' ∂cellMeasure S, P x' := E.holdOneMoreL2_column hN
  have h0' : ∀ᵐ x : Phys, P (Interacting.reducePosition S x) := ae_reducePosition_of_ae_cellMeasure S (P := P) h0
  have h1 : ∀ᵐ x : Phys, P (Interacting.reducePosition S (c + x)) :=
    (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
      (p := fun x => P (Interacting.reducePosition S x)) h0'
  filter_upwards [h1] with x hx
  rw [chartTest_apply S R hsm hsub hs φ hφm hφ]
  refine setIntegral_congr_ae hsm ?_
  have h2 := (ae_restrict_iff' (measurableSet_chartDisp S R)).1
    (ae_chartDisp_of_ae S (R := R) (hx.and (selectionMap_coe S (spectators_eq_succ hN) A (E.chartColumn c x))))
  filter_upwards [h2] with y hy hys
  obtain ⟨hA, hB⟩ := hy (hsub hys)
  rw [hB]
  change φ y • A (holdOneMoreL2 S (spectators_eq_succ hN) (E.column (Interacting.reducePosition S (c + x))) (Interacting.reducePosition S (R + y))) = _
  rw [hA, twoHoleChartColumn, reducePosition_add, reducePosition_add]

/-- **Joint integrability on sphere × test set.** For almost every radius `r < ρ` the two-hole
chart column `(ω, y) ↦ F(rω, y)` is integrable on `S² × s` for any measurable `s ⊆ ball 0 ρ`. -/
theorem ae_integrable_prod_twoHoleChartColumn (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) {ρ : ℝ}
    (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ < 1 / 2) {s : Set Phys}
    (hsub : s ⊆ ball (0 : Phys) ρ) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r < ρ →
      Integrable (fun p : sphere (0 : Phys) 1 × Phys =>
        E.twoHoleChartColumn hN c R (r • (p.1 : Phys), p.2))
        (sphMeasure.prod ((volume : Measure Phys).restrict s)) := by
  let F := E.twoHoleChartColumn hN c R
  have hF : StronglyMeasurable F := E.twoHoleChartColumn_stronglyMeasurable hN c R
  have hFm : Measurable fun z : Phys × Phys => ‖F z‖ₑ := hF.eNorm
  have hL2 := E.lintegral_twoHoleChartColumn_lt_top hN c R hfit
  have hL1 : ∫⁻ z in ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ, ‖F z‖ₑ < ∞ := by
    have hle : ∀ z, ‖F z‖ₑ ≤ 1 + ‖F z‖ₑ ^ 2 := fun z => by
      rcases le_total ‖F z‖ₑ 1 with h | h
      · exact le_add_right h
      · exact le_add_left (le_self_pow₀ h two_ne_zero)
    calc ∫⁻ z in ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ, ‖F z‖ₑ
        ≤ ∫⁻ z in ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ, (1 + ‖F z‖ₑ ^ 2) := lintegral_mono hle
      _ = volume (ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ) +
            ∫⁻ z in ball (0 : Phys) ρ ×ˢ ball (0 : Phys) ρ, ‖F z‖ₑ ^ 2 := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
      _ < ∞ := by
          refine ENNReal.add_lt_top.2 ⟨?_, hL2⟩
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  let G : Phys → ℝ≥0∞ := (ball (0 : Phys) ρ).indicator fun x =>
    ∫⁻ y in s, ‖F (x, y)‖ₑ
  have hGm : Measurable G :=
    (hFm.lintegral_prod_right' (ν := (volume : Measure Phys).restrict s)).indicator
      measurableSet_ball
  have hGfin : ∫⁻ x, G x < ∞ := by
    refine lt_of_le_of_lt ?_ hL1
    rw [lintegral_indicator measurableSet_ball, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod _ hFm.aemeasurable]
    refine lintegral_mono fun x => lintegral_mono_set hsub
  filter_upwards [ae_lintegral_sphere_lt_top hGm hGfin, ae_restrict_mem measurableSet_Ioi]
    with r hr hr0 hrρ
  have hmap : Measurable fun p : sphere (0 : Phys) 1 × Phys => ((r • (p.1 : Phys), p.2) : Phys × Phys) :=
    ((measurable_subtype_coe.comp measurable_fst).const_smul r).prodMk measurable_snd
  refine ⟨(hF.comp_measurable hmap).aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖F (r • (p.1 : Phys), p.2)‖ₑ ∂(sphMeasure.prod ((volume : Measure Phys).restrict s)) < ∞
  rw [lintegral_prod (fun p : sphere (0 : Phys) 1 × Phys => ‖F (r • (p.1 : Phys), p.2)‖ₑ)
    (hFm.comp hmap).aemeasurable]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun ω => ?_)) hr
  have hn : r • (ω : Phys) ∈ ball (0 : Phys) ρ := by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0.le]
    exact hrρ
  simp only [G, indicator_of_mem hn]

/-- **Angular coefficients through the test.** For almost every radius `r < ρ`, the tested
selection (followed by the fibre map `A`) of the angular coefficient of the one-hole chart column
is the set integral of `A` applied to the angular coefficient of the two-hole chart column. -/
theorem ae_chartTest_selectionL2_angCoeff (hN : 2 ≤ M.q * l ^ 3)
    (c R : Phys) {ρ : ℝ}
    (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ < 1 / 2) {s : Set Phys} (hsm : MeasurableSet s)
    (hsub : s ⊆ ball (0 : Phys) ρ)
    (hs : (volume : Measure Phys).restrict (chartDisp (Λ.supercell l hl) R) s ≠ ∞)
    (φ : Phys → ℂ) (hφm : AEStronglyMeasurable φ volume) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C)
    (A : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (k : SphIdx) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), r < ρ →
      chartTest (Λ.supercell l hl) R hs φ hφm hφ
          (selectionMap (Λ.supercell l hl) (spectators_eq_succ hN) A (angCoeff k (E.chartColumn c) r)) =
        ∫ y in s, φ y • A (angCoeff k (fun x => E.twoHoleChartColumn hN c R (x, y)) r) := by
  let S := Λ.supercell l hl
  let T := (chartTest S R hs φ hφm hφ).comp (selectionMap S (spectators_eq_succ hN) A)
  let F := fun z => A (E.twoHoleChartColumn hN c R z)
  have hsubD : s ⊆ chartDisp S R := hsub.trans (ball_subset_chartDisp S R hfit)
  have hloc : IntegrableOn (E.chartColumn c) (ball (0 : Phys) ρ) := by
    have hmem : MemLp (E.chartColumn c) 2 (volume.restrict (ball (0 : Phys) ρ)) :=
      (E.column_memLp.comp_measurePreserving (measurePreserving_chartDisp S c)).mono_measure
        (Measure.restrict_mono (ball_subset_chartDisp S c hfit) le_rfl)
    have : IsFiniteMeasure ((volume : Measure Phys).restrict (ball (0 : Phys) ρ)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    exact hmem.integrable (by norm_num)
  obtain ⟨CY, hCY⟩ := exists_bound_Yk k
  filter_upwards [ae_integrable_sphere_of_integrableOn hloc,
    ae_sphere_of_ae (E.ae_chartTest_selectionL2_chartColumn hN c R hsm hsubD hs φ hφm hφ A),
    E.ae_integrable_prod_twoHoleChartColumn hN c R hfit hsub] with r h1 h2 h3 hrρ
  have hint := h1 hrρ
  have hprod : Integrable (Function.uncurry fun (ω : sphere (0 : Phys) 1) (y : Phys) =>
      Yk k ω • (φ y • F (r • (ω : Phys), y)))
      (sphMeasure.prod ((volume : Measure Phys).restrict s)) := by
    have hφF : Integrable (fun p : sphere (0 : Phys) 1 × Phys => φ p.2 • F (r • (p.1 : Phys), p.2))
        (sphMeasure.prod ((volume : Measure Phys).restrict s)) :=
      (A.integrable_comp (h3 hrρ)).bdd_smul (φ := fun p : sphere (0 : Phys) 1 × Phys => φ p.2) C
        hφm.restrict.comp_snd (ae_of_all _ fun p => hφ p.2)
    exact hφF.bdd_smul (𝕜 := ℝ) (φ := fun p : sphere (0 : Phys) 1 × Phys => Yk k p.1) CY
      ((continuous_Yk k).comp (continuous_subtype_val.comp continuous_fst)).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hCY p.1)
  have := smulCommClass_columnSpace' S (M.q * l ^ 3 - 2)
  have := smulCommClass_columnSpace' S (M.q * l ^ 3 - 2)
  change T (angCoeff k (E.chartColumn c) r) = _
  unfold angCoeff
  calc T (∫ ω, Yk k ω • E.chartColumn c (r • (ω : Phys)) ∂sphMeasure)
      = ∫ ω, T (Yk k ω • E.chartColumn c (r • (ω : Phys))) ∂sphMeasure :=
        (T.integral_comp_comm (integrable_Yk_smul k hint)).symm
    _ = (∫ ω, (∫ y in s, Yk k ω • (φ y • F (r • (ω : Phys), y))) ∂sphMeasure :
          ColumnSpace' S (M.q * l ^ 3 - 2)) := by
        refine integral_congr_ae ?_
        filter_upwards [h2] with ω hω
        rw [T.map_smul_of_tower, ContinuousLinearMap.comp_apply, hω]
        exact (integral_smul (𝕜 := ℝ) (Yk k ω) (fun y => φ y • F (r • (ω : Phys), y))).symm
    _ = (∫ y in s, ∫ ω, Yk k ω • (φ y • F (r • (ω : Phys), y)) ∂sphMeasure :
          ColumnSpace' S (M.q * l ^ 3 - 2)) :=
        integral_integral_swap hprod
    _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [(h3 hrρ).prod_left_ae] with y hy
        exact (integral_congr_ae (ae_of_all _ fun ω => by
            change Yk k ω • (φ y • A (E.twoHoleChartColumn hN c R (r • (ω : Phys), y))) =
              φ y • A (Yk k ω • E.twoHoleChartColumn hN c R (r • (ω : Phys), y))
            rw [A.map_smul_of_tower]; exact smul_comm _ _ _)).trans
          ((integral_smul (φ y) (fun ω : sphere (0 : Phys) 1 => A (Yk k ω •
            E.twoHoleChartColumn hN c R (r • (ω : Phys), y)))).trans
            (congrArg (φ y • ·) (A.integral_comp_comm (integrable_Yk_smul k hy))))

/-- **Lifted profiles through the tested selection.** For almost every `X` with `‖X‖ < ρ`, testing
`A 𝒮 U¹(X)` (the selected one-hole lifted profile) near `R` gives the set integral of `A` applied
to the two-hole lifted mode without its exponential factor, `e^{-ζ|y|} U²(X, y)`. -/
theorem ae_chartTest_selectionL2_liftedProfile (hN : 2 ≤ M.q * l ^ 3)
    (c R : Phys) {ρ : ℝ}
    (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ < 1 / 2) {s : Set Phys} (hsm : MeasurableSet s)
    (hsub : s ⊆ ball (0 : Phys) ρ)
    (hs : (volume : Measure Phys).restrict (chartDisp (Λ.supercell l hl) R) s ≠ ∞)
    (φ : Phys → ℂ) (hφm : AEStronglyMeasurable φ volume) {C : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ C)
    (A : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℂ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2))
    (Z ζ : ℝ) (k : ℕ) (a : Fin (2 * k + 1)) :
    ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖X‖ < ρ →
      chartTest (Λ.supercell l hl) R hs φ hφm hφ
          (selectionMap (Λ.supercell l hl) (spectators_eq_succ hN) A (oneHoleLiftedProfile E c Z k a X)) =
        ∫ y in s, φ y • (Real.exp (-ζ * ‖y‖) • A (E.twoHoleLiftedMode hN c R Z ζ k a (X, y))) := by
  let S := Λ.supercell l hl
  have := smulCommClass_columnSpace' S (M.q * l ^ 3 - 2)
  filter_upwards [ae_norm_of_ae (volume : Measure (MixedSobolev.PartialWaveSpace k))
    (E.ae_chartTest_selectionL2_angCoeff hN c R hfit hsm hsub hs φ hφm hφ A ⟨k, a⟩)] with X hX hXρ
  have h := hX hXρ
  unfold oneHoleLiftedProfile oneHoleRadialMoment
  have := smulCommClass_columnSpace' S (M.q * l ^ 3 - 2)
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, h]
  refine ((integral_smul (𝕜 := ℝ) (Real.exp (twoHoleKappa Z k * ‖X‖) * (‖X‖ ^ k)⁻¹)
    (fun y => φ y • A (angCoeff ⟨k, a⟩ (fun x => E.twoHoleChartColumn hN c R (x, y)) ‖X‖))
    (μ := (volume : Measure Phys).restrict s)).symm).trans ?_
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [twoHoleLiftedMode, twoHoleHarmonicCoeff]
  rw [A.map_smul_of_tower, A.map_smul_of_tower, smul_comm (_ : ℝ) (φ y), smul_smul, smul_smul]
  congr 2
  rw [show twoHoleKappa Z k = twoHoleKappa Z k from rfl, Real.exp_add, inv_pow,
    show -ζ * ‖y‖ = -(ζ * ‖y‖) by ring, Real.exp_neg]
  field_simp

end GroundCell

end Ground

open Transport

/-- The projection to the cell is Lipschitz with the norm of the coordinate map. -/
theorem dist_reducePosition_le (S : Lattice) (x y : Phys) :
    dist (Interacting.reducePosition S x) (Interacting.reducePosition S y) ≤ ‖toCoordCLM S‖ * dist x y :=
  dist_twoHoleProjection_le S x y

/-- **Absorption of the one-hole mask by the two-hole mask.** If `64 σ² ≤ 40 t²`, the smooth
two-hole mask at `t` absorbs the one-hole mask at `σ` with the same centre `c`. -/
theorem nuclearCutoffMask_twoHoleSmoothMask_absorb (S : Lattice) (m : ℕ) (c R : Cell) {σ t : ℝ}
    (hσ : 0 < σ) (hσt : 64 * σ ^ 2 ≤ 40 * t ^ 2) (u : ColumnSpace' S m) :
    nuclearCutoffMask S m c σ (twoHoleSmoothMask S m c R t u) = twoHoleSmoothMask S m c R t u := by
  refine Lp.ext ?_
  filter_upwards [spectatorMul'_coe (measurable_nuclearCutoff c σ m)
      (abs_nuclearCutoff_le c σ m) (twoHoleSmoothMask S m c R t u),
    twoHoleSmoothMask_coe S m c R t u] with p h1 h2
  change (spectatorMul' S m (nuclearCutoff c σ m) (twoHoleSmoothMask S m c R t u)) p = _
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  unfold nuclearCutoff twoHoleSmooth twoHoleFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_comm (holeFactor c σ _), holeFactor_mul_eq_of_le c hσ hσt]

/-- **The selected-spectator factor is one near `R`.** For distinct fixed centres `c ≠ R` there are
`d > 0` and `L₀` such that, for `l ≥ L₀`, the one-hole factor at `c` of reduced radius `σ / l`
equals one at `Interacting.reducePosition (R + y)` whenever `4 σ + ‖toCoordCLM Λ‖ ρ₁ ≤ d` and
`‖y‖ < ρ₁`. -/
theorem eventually_holeFactor_reducePosition_eq_one (Λ : Lattice) {c R : Phys} (hne : c ≠ R) :
    ∃ d > (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ σ : ℝ, 0 < σ → ∀ ρ₁ : ℝ,
      4 * σ + ‖toCoordCLM Λ‖ * ρ₁ ≤ d → ∀ y : Phys, ‖y‖ < ρ₁ →
        holeFactor (Interacting.reducePosition (Λ.supercell l hl) c) (σ / (l : ℝ))
          (Interacting.reducePosition (Λ.supercell l hl) (R + y)) = 1 := by
  obtain ⟨d, hd, L₀, h⟩ := eventually_dist_twoHoleProjection_ge Λ hne
  refine ⟨d, hd, L₀, fun l hl hlL σ hσ ρ₁ hρ y hy => ?_⟩
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have h1 : d / (l : ℝ) ≤ dist (Interacting.reducePosition S c) (Interacting.reducePosition S R) := h l hl hlL
  have h2 : dist (Interacting.reducePosition S (R + y)) (Interacting.reducePosition S R) ≤ ‖toCoordCLM Λ‖ * ‖y‖ / l := by
    refine (dist_reducePosition_le S _ _).trans_eq ?_
    rw [toCoordCLM_supercell_norm, dist_eq_norm, add_sub_cancel_left]
    ring
  have h3 : ‖toCoordCLM Λ‖ * ‖y‖ ≤ ‖toCoordCLM Λ‖ * ρ₁ :=
    mul_le_mul_of_nonneg_left hy.le (norm_nonneg _)
  apply holeFactor_eq_one (div_pos hσ hl0)
  have htri := dist_triangle (Interacting.reducePosition S c) (Interacting.reducePosition S (R + y)) (Interacting.reducePosition S R)
  have hkey : 4 * (σ / (l : ℝ)) ≤ d / l - ‖toCoordCLM Λ‖ * ‖y‖ / l := by
    rw [← mul_div_assoc, div_sub_div_same]
    exact div_le_div_of_nonneg_right (by linarith) hl0.le
  linarith

/-- The coordinate map of the supercell is smaller by the factor `l`: `‖toCoordCLM Λ‖ ρ₁ < t` gives
`‖toCoordCLM (Λ.supercell l)‖ ρ₁ < t / l`. -/
theorem toCoordCLM_supercell_mul_lt (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) {ρ₁ t : ℝ}
    (h : ‖toCoordCLM Λ‖ * ρ₁ < t) : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ₁ < t / (l : ℝ) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  rw [toCoordCLM_supercell_norm, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right h hl0

end ThermalCrystals.Ground
