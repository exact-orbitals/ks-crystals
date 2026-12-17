import ThermalCrystals.Ground.OneHoleNuclearSlot
import ThermalCrystals.Ground.OneHoleNuclearCappedHardy
import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements

/-! # The selected Hardy cost uses only one local energy

Use the translated bump itself. Its derivative bound is chosen at the
origin, independently of the supercell and the observation point.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

variable {S : Lattice} {n : ℕ} {r₀ : ℝ}

private theorem bump_grad (hr₀ : 0 < r₀) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ y z : Phys,
      ‖fderiv ℝ (fun t => s3aChartBump hr₀ (t-y)) z‖ ≤ B := by
  let f : Phys → ℝ := s3aChartBump hr₀
  have hs : ContDiff ℝ ∞ f := (s3aChartBump hr₀).contDiff
  have hc : HasCompactSupport f := (s3aChartBump hr₀).hasCompactSupport
  have hd : Continuous (fderiv ℝ f) := hs.continuous_fderiv (by simp)
  obtain ⟨B, hb⟩ := hd.bounded_above_of_compact_support (hc.fderiv ℝ)
  refine ⟨max B 1, le_max_right _ _, fun y z => ?_⟩
  rw [fderiv_comp_sub]
  exact (hb (z-y)).trans (le_max_left _ _)

private theorem cut_point (hr₀ : 0 < r₀) (y : Phys) (fit : ChartFits S (2*r₀))
    (u : SpaceSpinL2 S n) (i : Fin n) (q : SectorConfig n)
    {B : ℝ} (hB : 1 ≤ B)
    (bound : ∀ z : Phys, ‖fderiv ℝ (fun t => s3aChartBump hr₀ (t-y)) z‖ ≤ B) :
    oneHoleNuclear_cut_energy S i (centredChart S y) (fun t => s3aChartBump hr₀ (t-y)) u q ≤
      ENNReal.ofReal (2*B^2) * ENNReal.ofReal
        (oneHoleNuclear_slot (radialCoreBall S y (2*r₀)) u i q) := by
  let z := chartPoint S y (q i).1
  let χ (t : Phys) := s3aChartBump hr₀ (t-y)
  let D := ∑ d, ‖hardySectorGradient S u i d q‖^2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ENNReal.ofReal (2 * ‖fderiv ℝ χ z‖^2) * ENNReal.ofReal (‖u q‖^2) +
    ENNReal.ofReal (2 * χ z^2) * ENNReal.ofReal D ≤ _
  by_cases hit : (q i).1 ∈ radialCoreBall S y (2*r₀)
  · have dc : 2 * ‖fderiv ℝ χ z‖^2 ≤ 2 * B^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (bound z) 2) (by norm_num)
    have vc : 2 * χ z^2 ≤ 2 * B^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (s3aNuclearCutoff_nonneg S hr₀ y (q i).1)
        ((s3aNuclearCutoff_le_one S hr₀ y (q i).1).trans hB) 2) (by norm_num)
    unfold oneHoleNuclear_slot
    rw [indicator_of_mem hit, one_mul, ENNReal.ofReal_add (sq_nonneg _) hD, mul_add]
    exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal dc) le_rfl)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal vc) le_rfl)
  · have hoff : z - y ∉ tsupport (s3aChartBump hr₀ : Phys → ℝ) := by
      intro h
      apply hit
      apply (mem_radialCoreBall_iff_chartPoint fit le_rfl y (q i).1).mpr
      have hsub : tsupport (s3aChartBump hr₀ : Phys → ℝ) ⊆ closedBall (0:Phys) (2*r₀) :=
        (s3aChartBump hr₀).tsupport_eq.subset
      exact mem_closedBall_zero_iff.mp (hsub h)
    have hz : χ z = 0 := s3aNuclearCutoff_eq_zero_of_notMem S hr₀ y hit
    have hd : fderiv ℝ χ z = 0 := by
      unfold χ
      rw [fderiv_comp_sub]
      exact fderiv_of_notMem_tsupport ℝ hoff
    simp [hz, hd]

/-- The full selected multiplicity times the cut energy is controlled
by the all-label local integral. There is no gate or shell factor. -/
theorem oneHoleNuclear_cut_sum (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : Lattice} {m : ℕ} (i : Fin m) (y : Phys),
      ChartFits L (2*r₀) → ∀ (u : SpaceSpinL2 L m), u ∈ FermionSpace L m → sectorMemH1 L u →
        (m : ℝ≥0∞) * (∫⁻ q, oneHoleNuclear_cut_energy L i (centredChart L y)
          (fun z => s3aChartBump hr₀ (z-y)) u q ∂fermionConfigMeasure L m) ≤
        ENNReal.ofReal C * ENNReal.ofReal (oneHoleNuclear_local_cost (radialCoreBall L y (2*r₀)) u) := by
  obtain ⟨B, hB, bound⟩ := bump_grad hr₀
  refine ⟨2*B^2, by positivity, ?_⟩
  intro L m i y fit u hf hu
  let U := radialCoreBall L y (2*r₀)
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  refine le_trans (mul_le_mul' le_rfl (lintegral_mono fun q =>
    cut_point hr₀ y fit u i q hB (bound y))) (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm,
    ← ofReal_integral_eq_lintegral_ofReal (oneHoleNuclear_slot_integrable hU u i)
      (ae_of_all _ (oneHoleNuclear_slot_nonneg U u i)), oneHoleNuclear_local_cost,
    ← oneHoleNuclear_slot_exchange hU u hf hu i, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

end ThermalCrystals.Ground
