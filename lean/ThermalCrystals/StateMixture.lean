module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights

/-!
# Mixtures of the eigenstates of a supercell

The canonical Gibbs state and every ensemble of ground states have the form `∑ₙ wₙ |ψₙ⟩⟨ψₙ|`, with
the eigenstates `ψₙ` of the supercell Hamiltonian and nonnegative weights `wₙ` of sum one. The
estimates that use only this form are proved for a general mixture. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ThermalCrystals.Interacting

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

instance : CoeOut (StateMixture M β l hl) (GibbsCell M β l hl) := ⟨StateMixture.toGibbsCell⟩

/-- The canonical Gibbs state as a mixture. -/
abbrev GibbsCell.toMixture (B : GibbsCell M β l hl) : StateMixture M β l hl where
  toGibbsCell := B
  weight := canonicalGibbs B.levels
  weight_nonneg n := (canonicalGibbs_pos B.levels n).le
  weight_sum := (canonicalGibbs_sum_one B.levels) ▸ (canonicalGibbs_summable B.levels).hasSum

/-- **Detailed balance.** Let `A` satisfy `(E_i - E_j + λ) ⟨ψ_i, A ψ_j⟩ = ⟨ψ_i, R_j⟩` for `j` in a
finite set. Then `λ²` times the weighted sum of `‖A ψ_j‖²` over this set is at most twice the
weighted sum of `‖R_j‖²` plus a term with the adjoint of `A` and the factor `λ e^{-βλ/4}`. The Gibbs
state at the inverse temperature `β` has this property. In an ensemble of ground states the last
term is not needed. -/
def StateMixture.DetailedBalance (E : StateMixture M β l hl) : Prop :=
  ∀ (A : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) →L[ℂ] SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3))
    (J : Finset ℕ) (R : ℕ → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) {lam : ℝ}, 0 < lam →
    (∀ j ∈ J, A (E.ψ j) ∈ E.trace.space (Λ.supercell l hl)) →
    (∀ i j, j ∈ J → ((E.levels.energy i-E.levels.energy j+lam : ℝ):ℂ) *
      inner ℂ (E.ψ i) (A (E.ψ j)) = inner ℂ (E.ψ i) (R j)) →
    lam^2 * (∑ j ∈ J, E.weight j * ‖A (E.ψ j)‖^2) ≤
      2*(∑ j ∈ J, E.weight j * ‖R j‖^2) +
        (2*(∑' j, E.weight j * ‖A.adjoint (E.ψ j)‖^2)/(Real.exp 1*β)) *
          lam * Real.exp (-β*lam/4)

/-- A set of mixtures in every supercell. The uniform estimates are stated for such a family, for
example for all Gibbs states at one temperature. -/
abbrev StateFamily (M : NeutralMotif Λ) (β : ℝ) :=
  ∀ (l : ℕ) (hl : 1 ≤ l), Set (StateMixture M β l hl)

/-- The canonical Gibbs states of all supercells at the inverse temperature `β`. -/
def gibbsStates (M : NeutralMotif Λ) (β : ℝ) : StateFamily M β :=
  fun _ _ => Set.range GibbsCell.toMixture

/-- Each eigenstate is normalized. -/
theorem StateMixture.orbital_mass (E : StateMixture M β l hl) (n : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖E.ψ n x‖ ^ 2) ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
  let f := E.ψ n
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  have hnorm : ‖f‖ = 1 := E.ortho.norm_eq_one n
  have hself : inner ℂ f f = 1 := by rw [inner_self_eq_norm_sq_to_K, hnorm]; norm_num
  rw [MeasureTheory.L2.inner_def] at hself
  simp_rw [inner_self_eq_norm_sq_to_K] at hself
  change (∫ x, (Complex.ofReal ‖f x‖) ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 at hself
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at hself
  have : (∫ x, ‖f x‖ ^ 2 ∂fermionConfigMeasure (Λ.supercell l hl) _) = 1 := by
    simpa using congrArg Complex.re hself
  simpa [f] using congrArg ENNReal.ofReal this

/-- The law of the configuration is a probability measure. -/
instance StateMixture.probability (E : StateMixture M β l hl) : IsProbabilityMeasure E.configurationLaw := by
  constructor
  simp only [StateMixture.configurationLaw, Measure.sum_apply _ MeasurableSet.univ,
    smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    E.orbital_mass, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg E.weight_nonneg E.weight_sum.summable, E.weight_sum.tsum_eq]
  simp

/-- The expectation of a nonnegative observable is the weighted sum of its expectations in the
eigenstates. -/
theorem StateMixture.lintegral_observable (E : StateMixture M β l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂E.configurationLaw) =
      ∑' n, ENNReal.ofReal (E.weight n) *
        ∫⁻ x, ENNReal.ofReal (‖E.ψ n x‖^2) * F x ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
  rw [StateMixture.configurationLaw, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact lintegral_withDensity_eq_lintegral_mul₀
    ((Lp.aestronglyMeasurable (E.ψ n)).norm.pow 2).aemeasurable.ennreal_ofReal hF.aemeasurable

/-- If only finitely many eigenstates have a weight, the law has the density `∑ wₙ |ψₙ|²`. -/
theorem StateMixture.lintegral_of_finite (E : StateMixture M β l hl) {J : Finset ℕ}
    (off : ∀ n ∉ J, E.weight n = 0) (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ≥0∞)
    (hF : Measurable F) :
    (∫⁻ x, F x ∂E.configurationLaw) = ∫⁻ x, ENNReal.ofReal (∑ n ∈ J, E.weight n * ‖E.ψ n x‖^2) * F x
      ∂fermionConfigMeasure (Λ.supercell l hl) _ := by
  have hD (n : ℕ) : Measurable fun x => ENNReal.ofReal (‖E.ψ n x‖^2) * F x :=
    ((Lp.stronglyMeasurable (E.ψ n)).measurable.norm.pow_const 2).ennreal_ofReal.mul hF
  rw [E.lintegral_observable F hF,
    tsum_eq_sum fun n hn => by rw [off n hn, ENNReal.ofReal_zero, zero_mul],
    Finset.sum_congr rfl fun n _ => (lintegral_const_mul _ (hD n)).symm,
    ← lintegral_finsetSum _ fun n _ => (hD n).const_mul _]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (E.weight_nonneg n) (sq_nonneg _), Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [ENNReal.ofReal_mul (E.weight_nonneg n), mul_assoc]

/-- Some eigenstate has a positive weight. -/
theorem StateMixture.exists_weighted (E : StateMixture M β l hl) : ∃ n, E.weight n ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : HasSum E.weight 0 := by
    simp [show E.weight = fun _ => (0 : ℝ) from funext h]
  exact one_ne_zero (E.weight_sum.unique h0)

/-- For a bounded nonnegative observable the expectations in the eigenstates are summable, and
their sum is the expectation in the mixture. -/
theorem StateMixture.bounded_observable (E : StateMixture M β l hl)
    (F : (Fin (M.q * l ^ 3) → Cell × Fin 2) → ℝ) (hF : Measurable F)
    {C : ℝ} (bounds : ∀ x, 0 ≤ F x ∧ F x ≤ C) :
    let term := fun n => E.weight n *
      ∫ x, ‖E.ψ n x‖^2 * F x ∂fermionConfigMeasure (Λ.supercell l hl) _
    Summable term ∧ ∑' n, term n = ∫ x, F x ∂E.configurationLaw := by
  let μ := fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
  let D := fun n x => ‖E.ψ n x‖^2
  have hD n : Integrable (D n) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (E.ψ n))).1 (Lp.memLp _)
  have hDF n : Integrable (fun x => D n x * F x) μ := by
    apply ((hD n).mul_const C).mono' ((hD n).aestronglyMeasurable.mul hF.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖D n x * F x‖ ≤ D n x * C
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (bounds x).1)]
      exact mul_le_mul_of_nonneg_left (bounds x).2 (sq_nonneg _)
  have hi n : (∫ x, D n x ∂μ) = 1 := by
    have h := E.orbital_mass n
    rw [← ofReal_integral_eq_lintegral_ofReal (hD n) (ae_of_all _ fun _ => sq_nonneg _)] at h
    have hn : 0 ≤ ∫ x, D n x ∂μ := integral_nonneg fun x => sq_nonneg _
    simpa only [ENNReal.toReal_ofReal hn, ENNReal.toReal_one] using congrArg ENNReal.toReal h
  have hpos n : 0 ≤ ∫ x, D n x * F x ∂μ := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (bounds x).1
  have hb n : (∫ x, D n x * F x ∂μ) ≤ C := by
    calc
      _ ≤ ∫ x, D n x * C ∂μ := integral_mono (hDF n) ((hD n).mul_const _)
        fun x => mul_le_mul_of_nonneg_left (bounds x).2 (sq_nonneg _)
      _ = C := by rw [integral_mul_const, hi, one_mul]
  have hw n := E.weight_nonneg n
  have hs := Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (hpos n))
    (fun n => mul_le_mul_of_nonneg_left (hb n) (hw n)) (E.weight_sum.summable.mul_right C)
  refine ⟨hs, ?_⟩
  have hIF : Integrable F E.configurationLaw := (integrable_const C).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_of_nonneg (bounds x).1).trans_le (bounds x).2)
  have he := E.lintegral_observable (fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal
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

/-- The one-electron measure per primitive cell has mass `q`. -/
theorem StateMixture.mass (E : StateMixture M β l hl) :
    E.primitiveMeasure Set.univ = (M.q : ℝ≥0∞) := by
  classical
  have hmap (i : Fin (M.q * l ^ 3)) :
      (Measure.map (fun x : Fin (M.q * l ^ 3) → Cell × Fin 2 => l • (x i).1)
        E.configurationLaw) Set.univ = 1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [StateMixture.primitiveMeasure, smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [hmap, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  have hpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [ENNReal.ofReal_inv_of_pos (pow_pos hpos 3), ENNReal.ofReal_pow hpos.le]
  simp only [Nat.cast_mul, Nat.cast_pow, ENNReal.ofReal_natCast]
  rw [mul_left_comm, ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]

end ThermalCrystals.Interacting
