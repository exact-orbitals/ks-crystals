import ThermalCrystals.PhysicalBoundary

/-! # Neutral mass of the folded canonical Gibbs measure

Each normalized many-body eigenvector contributes one measure of mass one per
tag. Folding to the primitive cell and averaging over levels preserves these
masses. The only size factor is the division by the number of primitive cells.
-/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

private theorem orbitalMass (B : GibbsCell M β l hl) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖B.ψ n x‖ ^ 2) ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
  let f := B.ψ n
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  have hnorm : ‖f‖ = 1 := B.ortho.norm_eq_one n
  have hself : inner ℂ f f = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  rw [MeasureTheory.L2.inner_def] at hself
  simp_rw [inner_self_eq_norm_sq_to_K] at hself
  change (∫ x, (Complex.ofReal ‖f x‖) ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 at hself
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at hself
  have : (∫ x, ‖f x‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
    simpa using congrArg Complex.re hself
  simpa [f] using congrArg ENNReal.ofReal this

/-- The Gibbs mixture of the joint configuration measures is a probability in either spin trace. -/
instance GibbsCell.probability (B : GibbsCell M β l hl) : IsProbabilityMeasure B.configurationLaw := by
  constructor
  simp only [GibbsCell.configurationLaw, Measure.sum_apply _ MeasurableSet.univ,
    smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    orbitalMass, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (canonicalGibbs_pos B.levels n).le)
    (canonicalGibbs_summable B.levels), canonicalGibbs_sum_one]
  simp

/-- A nonnegative observable of the Gibbs law disintegrates over exactly the
same eigenvectors and weights that enter the mixture Ward estimate. -/
theorem GibbsCell.lintegral_observable (B : GibbsCell M β l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂B.configurationLaw) =
      ∑' n, ENNReal.ofReal (canonicalGibbs B.levels n) *
        ∫⁻ x, ENNReal.ofReal (‖B.ψ n x‖^2) * F x ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
  rw [GibbsCell.configurationLaw, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀
    ((Lp.aestronglyMeasurable (B.ψ n)).norm.pow 2).aemeasurable.ennreal_ofReal hF.aemeasurable

/-- A bounded nonnegative configuration observable has a summable sequence
of canonical orbital expectations. The computed sum equals its joint-law
expectation, including for a volume-dependent finite particle cap. -/
theorem GibbsCell.bounded_observable (B : GibbsCell M β l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ) (hF : Measurable F)
    {C : ℝ} (bounds : ∀ x, 0 ≤ F x ∧ F x ≤ C) :
    let term := fun n => canonicalGibbs B.levels n *
      ∫ x, ‖B.ψ n x‖^2 * F x ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable term ∧ ∑' n, term n = ∫ x, F x ∂B.configurationLaw := by
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let D := fun n x => ‖B.ψ n x‖^2
  have hD n : Integrable (D n) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (B.ψ n))).1 (Lp.memLp _)
  have hDF n : Integrable (fun x => D n x * F x) μ := by
    apply ((hD n).mul_const C).mono' ((hD n).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖D n x * F x‖ ≤ D n x * C
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (bounds x).1)]
      exact mul_le_mul_of_nonneg_left (bounds x).2 (sq_nonneg _)
  have hi n : (∫ x, D n x ∂μ) = 1 := by
    have h := orbitalMass B n
    rw [← ofReal_integral_eq_lintegral_ofReal (hD n) (ae_of_all _ fun _ => sq_nonneg _)] at h
    have hn : 0 ≤ ∫ x, D n x ∂μ := integral_nonneg fun x => sq_nonneg _
    simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] using congrArg ENNReal.toReal h
  have hpos n : 0 ≤ ∫ x, D n x * F x ∂μ := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (bounds x).1
  have hb n : (∫ x, D n x * F x ∂μ) ≤ C := by
    calc
      _ ≤ ∫ x, D n x * C ∂μ := integral_mono (hDF n) ((hD n).mul_const _)
        fun x => mul_le_mul_of_nonneg_left (bounds x).2 (sq_nonneg _)
      _ = C := by rw [integral_mul_const, hi, one_mul]
  have hw n := (canonicalGibbs_pos B.levels n).le
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (hpos n))
    (fun n => mul_le_mul_of_nonneg_left (hb n) (hw n)) ((canonicalGibbs_summable B.levels).mul_right C)
  refine ⟨hs, ?_⟩
  have hIF : Integrable F B.configurationLaw := (integrable_const C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (bounds x).1).trans_le (bounds x).2)
  have he := B.lintegral_observable (fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hIF (ae_of_all _ fun x => (bounds x).1)] at he
  have hterm n : (∫⁻ x, ENNReal.ofReal (D n x) * ENNReal.ofReal (F x) ∂μ) =
      ENNReal.ofReal (∫ x, D n x * F x ∂μ) := by
    have eqn x := ENNReal.ofReal_mul (q := F x) (show 0 ≤ D n x from sq_nonneg _)
    simp_rw [← eqn]
    exact (ofReal_integral_eq_lintegral_ofReal (hDF n)
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (bounds x).1)).symm
  change ENNReal.ofReal _ = ∑' n, ENNReal.ofReal _ *
    (∫⁻ x, ENNReal.ofReal (D n x) * ENNReal.ofReal (F x) ∂μ) at he
  simp_rw [hterm, ← ENNReal.ofReal_mul (hw _)] at he
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw n) (hpos n)) hs] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => (bounds x).1)
    (tsum_nonneg fun n => mul_nonneg (hw n) (hpos n))).1 he |>.symm

/-- The physical primitive measure has exactly the integer motif charge at every size. -/
theorem GibbsCell.mass (B : GibbsCell M β l hl) :
    B.primitiveMeasure Set.univ = (M.q : ℝ≥0∞) := by
  classical
  have hmap (i : Fin (M.q * l ^ 3)) :
      (Measure.map (fun x : Fin (M.q * l ^ 3) → Cell × Fin 2 => l • (x i).1)
        B.configurationLaw) Set.univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [GibbsCell.primitiveMeasure, smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [hmap, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  have hpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hpos 3), ENNReal.ofReal_pow hpos.le]
  simp only [Nat.cast_mul, Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [mul_left_comm, ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

/-- The constant test carries the same neutral mass through any prescribed weak limit. -/
theorem mass_of_gibbsLimit {ν : Measure Cell} [IsFiniteMeasure ν]
    (H : IsGibbsLimit M β ν) : ν.real Set.univ = M.q := by
  obtain ⟨l, hl, B, _, h⟩ := H
  have one := h (1 : C(Cell, ℝ))
  have hlim : Tendsto (fun _ : ℕ => (M.q : ℝ)) atTop (𝓝 (ν.real Set.univ)) := by
    simpa [MeasureTheory.measureReal_def, GibbsCell.mass] using one
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

end ThermalCrystals.PhysicalBoundary
