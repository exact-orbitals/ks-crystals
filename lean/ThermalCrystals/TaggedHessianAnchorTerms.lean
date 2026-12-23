module

public import ThermalCrystals.TaggedHessianCutoffResidual
public import ThermalCrystals.TaggedHessianAnchors

/-! # Smoothed counts in balls of radius `a` and `2a`

The smooth function of the count in the ball of radius `a` is at most the indicator of the ball of
radius `2a`, and the function for radius `2a` is one on that ball. The corresponding weights,
weighted kinetic energies and moments of the count are monotone. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier

/-! ### The smooth functions of the count -/

section Geometry

theorem countProfile_le_window (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) :
    (countProfile_cartesian S y ha).val x ∈ Icc (0:ℝ) 1 ∧
      (countProfile_cartesian S y ha).val x ≤ (countWindow S y a).indicator 1 x := by
  obtain ⟨_, L, _, left, _⟩ := Crowding.windowCutoff_lift S y (by linarith : 0 ≤ 2*a) fit
  rw [(countProfile_chart S y ha L left x 0).1]
  by_cases m : x ∈ greenProjection S '' closedBall y (2*a)
  · rw [indicator_of_mem m, indicator_of_mem (show x ∈ countWindow S y a from m)]
    exact ⟨ballCount_range _ _ _, (ballCount_range _ _ _).2⟩
  · rw [indicator_of_notMem m, indicator_of_notMem (show x ∉ countWindow S y a from m)]
    exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl⟩

theorem countWindow_mono (S : Lattice) (y : Phys) {a b : ℝ} (h : a ≤ b) :
    countWindow S y a ⊆ countWindow S y b :=
  image_mono (closedBall_subset_closedBall (by linarith))

/-- The function for radius `2a` is one on the support of the function for radius `a`. -/
theorem wideProfile_plateau (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*(2*a) < greenInjectivityRadius S) :
    ∀ x ∈ countWindow S y a, (countProfile_cartesian S y (mul_pos two_pos ha)).val x = 1 := by
  intro x hx
  apply countProfile_plateau S y (mul_pos two_pos ha) fit
  rwa [show 2*a/2 = a by ring]

end Geometry

/-! ### Monotonicity of the weights -/

section Mono
variable {S : Lattice} {n : ℕ}

theorem weight_eq (η χ : C(Cell, ℝ)) (k : ℕ) (i : Fin n) (q : SectorConfig n) :
    WeightedDerivatives.weight η χ k i q = η (q i).1 * (1 + ∑ m, χ (q m).1)^(k+2) := by
  simp only [WeightedDerivatives.weight, WeightedDerivatives.countBase, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply]
  rfl

theorem weight_integrable (η χ : C(Cell, ℝ)) (k : ℕ) (i : Fin n) (v : SpaceSpinL2 S n) :
    Integrable (fun q => WeightedDerivatives.weight η χ k i q * ‖v q‖^2) (fermionConfigMeasure S n) :=
  ((Lp.memLp _).norm.integrable_sq).bdd_mul (WeightedDerivatives.weight η χ k i).continuous.aestronglyMeasurable
    (c := ‖WeightedDerivatives.weight η χ k i‖) (.of_forall fun q => (WeightedDerivatives.weight η χ k i).norm_coe_le_norm q)

theorem weightedKinetic_mono (u : SpaceSpinL2 S n) {η χ η' χ' : C(Cell, ℝ)}
    (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (hηη : ∀ x, η x ≤ η' x) (hχχ : ∀ x, χ x ≤ χ' x) (k : ℕ) :
    WeightedDerivatives.weightedKinetic S η χ k u ≤ WeightedDerivatives.weightedKinetic S η' χ' k u := by
  unfold WeightedDerivatives.weightedKinetic
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  rw [pair_self, pair_self]
  refine integral_mono_of_nonneg (.of_forall fun q => ?_) (weight_integrable η' χ' k i _) (.of_forall fun q => ?_)
  · exact mul_nonneg ((hη _).trans (weight_lower η χ hη hχ k i q)) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [weight_eq, weight_eq]
    have s0 : 0 ≤ ∑ m, χ (q m).1 := Finset.sum_nonneg fun m _ => hχ _
    have s1 : ∑ m, χ (q m).1 ≤ ∑ m, χ' (q m).1 := Finset.sum_le_sum fun m _ => hχχ _
    exact mul_le_mul (hηη _) (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
      ((hη _).trans (hηη _))

theorem moment_mono {U V : Set Cell} (hUV : U ⊆ V) (hV : MeasurableSet V) (m : ℕ) (u : SpaceSpinL2 S n) :
    WeightedDerivatives.moment S U m u ≤ WeightedDerivatives.moment S V m u := by
  unfold WeightedDerivatives.moment
  refine integral_mono_of_nonneg (.of_forall fun q => ?_) (WeightedDerivatives.moment_integrable _ hV m u) (.of_forall fun q => ?_)
  · have := electronCount_nonneg U q; positivity
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by linarith [electronCount_nonneg U q]) (by linarith [electronCount_mono hUV q]) _

end Mono

/-- Every ball of fixed radius fits in all large supercells. -/
theorem eventually_fit (Λ : Lattice) {ρ : ℝ} :
    ∀ᶠ l in atTop, ∀ hl : 1 ≤ l, ρ < greenInjectivityRadius (Λ.supercell l hl) := by
  have inj := (greenInjectivityRadius_spec Λ).1
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (ρ / greenInjectivityRadius Λ)
  filter_upwards [eventually_ge_atTop L₀] with l hlL hl
  rw [Crowding.window_supercell_injectivity]
  exact (div_lt_iff₀ inj).mp (hL₀.trans_le (Nat.cast_le.mpr hlL))

end ThermalCrystals.Interacting
