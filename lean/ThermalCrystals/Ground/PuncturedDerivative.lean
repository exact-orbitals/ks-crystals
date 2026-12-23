module

public import ThermalCrystals.Ground.LocalJetRules
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Removing the zero set of a linear map from a weak derivative

Let `‖L z‖⁻¹` be locally square integrable; this is the case when the zero set of `L` has
codimension three. Then a weak derivative on the complement of `L z = 0` is a weak derivative on the
whole open set, for locally square-integrable functions. The test function is cut off at the
distance `ε` from the zero set; the derivative of the cutoff costs `‖L z‖⁻¹`, and dominated
convergence removes it.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

section Punctured
variable {n : ℕ} {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A weak derivative across the complement of the zero set extends across that set under the
inverse-distance integrability bound. -/
theorem HasWeakDerivative.of_punctured {U : Set (Euclid n)} (openU : IsOpen U)
    (L : Euclid n →L[ℝ] V) (nonzero : L ≠ 0) {i : Fin n} {f g : Euclid n → H}
    (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    (pole : ∀ φ : Cutoff n, MemLp (fun z => ‖L z‖⁻¹ • φ z) 2 volume)
    (weak : HasWeakDerivative (U ∩ {z | L z ≠ 0}) {i} f g) : HasWeakDerivative U {i} f g := by
  rw [hasWeakDerivative_single]
  intro φ hφ
  obtain ⟨θ, θsupp, -, W, -, sub, one⟩ := Cutoff.exists_plateau φ.hasCompactSupport openU hφ
  have θone : ∀ z ∈ tsupport (⇑φ), θ z = 1 := fun z hz => one z (sub hz)
  set e : Euclid n := EuclideanSpace.single i (1:ℝ) with he
  -- the cutoff near the zero set
  let κ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  have κsmooth : ContDiff ℝ ∞ (⇑κ) := κ.contDiff
  obtain ⟨M, hM⟩ := (κsmooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (κ.hasCompactSupport.fderiv ℝ)
  have M0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hε
  have ε_pos (m : ℕ) : 0 < ε m := Nat.one_div_pos_of_nat
  let q (m : ℕ) (z : Euclid n) : ℝ := 1 - κ ((ε m)⁻¹ • L z)
  have q_smooth (m : ℕ) : ContDiff ℝ ∞ (q m) :=
    contDiff_const.sub (κsmooth.comp (L.contDiff.const_smul _))
  have q_le (m : ℕ) (z : Euclid n) : ‖q m z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    change -1 ≤ 1 - κ ((ε m)⁻¹ • L z) ∧ 1 - κ ((ε m)⁻¹ • L z) ≤ 1
    constructor <;> linarith [κ.nonneg' ((ε m)⁻¹ • L z), κ.le_one (x := (ε m)⁻¹ • L z)]
  let ψ (m : ℕ) : Cutoff n := ⟨fun z => φ z * q m z, φ.contDiff.mul (q_smooth m),
    φ.hasCompactSupport.mul_right, fun _ _ => trivial⟩
  have ψ_supp (m : ℕ) : tsupport (⇑(ψ m)) ⊆ U ∩ {z | L z ≠ 0} := by
    have closed : tsupport (⇑(ψ m)) ⊆ tsupport (⇑φ) ∩ {z | ε m ≤ ‖L z‖} := by
      refine closure_minimal (fun z hz => ?_)
        ((isClosed_tsupport _).inter (isClosed_le continuous_const L.continuous.norm))
      have h1 : φ z ≠ 0 := left_ne_zero_of_mul hz
      have h2 : q m z ≠ 0 := right_ne_zero_of_mul hz
      refine ⟨subset_tsupport _ h1, ?_⟩
      by_contra small
      apply h2
      change 1 - κ ((ε m)⁻¹ • L z) = 0
      rw [κ.one_of_mem_closedBall, sub_self]
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (ε_pos m).le,
        inv_mul_le_iff₀ (ε_pos m)]
      change ‖L z‖ ≤ ε m * 1
      rw [mul_one]
      exact (not_le.mp small).le
    refine closed.trans fun z hz => ⟨hφ hz.1, fun zero => ?_⟩
    have := hz.2
    simp only [mem_ofPred_eq, zero, norm_zero] at this
    exact absurd this (not_le.mpr (ε_pos m))
  have D (m : ℕ) (z : Euclid n) : cutDeriv i (ψ m) z =
      cutDeriv i φ z * q m z - φ z * (fderiv ℝ κ ((ε m)⁻¹ • L z) ((ε m)⁻¹ • L e)) := by
    rw [cutDeriv_apply, cutDeriv_apply]
    have inner : HasFDerivAt (fun y : Euclid n => (ε m)⁻¹ • L y) ((ε m)⁻¹ • L) z :=
      L.hasFDerivAt.const_smul _
    have outer := (κsmooth.differentiable (by simp) ((ε m)⁻¹ • L z)).hasFDerivAt
    have hq : HasFDerivAt (q m) (-(fderiv ℝ κ ((ε m)⁻¹ • L z)).comp ((ε m)⁻¹ • L)) z :=
      (outer.comp z inner).const_sub 1
    have hφ' := (φ.contDiff.differentiable (by simp) z).hasFDerivAt
    change fderiv ℝ (fun y => φ y * q m y) z e = _
    have product : fderiv ℝ (fun y => φ y * q m y) z = _ := (hφ'.mul hq).fderiv
    rw [product]
    simp only [add_apply, smul_apply,
      neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  -- square-integrable representatives near the support of the test function
  set F : Euclid n → H := fun z => θ z • f z with hF
  set G : Euclid n → H := fun z => θ z • g z with hG
  have memF : MemLp F 2 volume := hf θ θsupp
  have memG : MemLp G 2 volume := hg θ θsupp
  have int (χ : Euclid n → ℝ) (cont : Continuous χ) (compact : HasCompactSupport χ)
      {h : Euclid n → H} (mem : MemLp h 2 volume) : Integrable (fun z => χ z • h z) volume :=
    (mem.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport cont compact
  have onF {χ : Euclid n → ℝ} (supp : ∀ z, χ z ≠ 0 → z ∈ tsupport (⇑φ)) (h : Euclid n → H)
      (z : Euclid n) :
      χ z • h z = χ z • (θ z • h z) := by
    by_cases zero : χ z = 0
    · simp [zero]
    · rw [θone z (supp z zero), one_smul]
  have suppφ (z : Euclid n) (hz : φ z ≠ 0) : z ∈ tsupport (⇑φ) := subset_tsupport _ hz
  have suppD (z : Euclid n) (hz : cutDeriv i φ z ≠ 0) : z ∈ tsupport (⇑φ) :=
    tsupport_cutDeriv i φ (subset_tsupport _ hz)
  have suppψ (m : ℕ) (z : Euclid n) (hz : ψ m z ≠ 0) : z ∈ tsupport (⇑φ) :=
    suppφ z (left_ne_zero_of_mul hz)
  have suppDψ (m : ℕ) (z : Euclid n) (hz : cutDeriv i (ψ m) z ≠ 0) : z ∈ tsupport (⇑φ) := by
    have inside : tsupport (⇑(ψ m)) ⊆ tsupport (⇑φ) :=
      closure_mono fun y hy => left_ne_zero_of_mul hy
    exact inside (tsupport_cutDeriv i (ψ m) (subset_tsupport _ hz))
  have approx (m : ℕ) : ∫ z, cutDeriv i (ψ m) z • F z = -∫ z, ψ m z • G z := by
    have w := hasWeakDerivative_single.mp weak (ψ m) (ψ_supp m)
    rw [integral_congr_ae (Eventually.of_forall (onF (suppDψ m) f)),
      integral_congr_ae (Eventually.of_forall (onF (suppψ m) g))] at w
    exact w
  -- away from the zero set, which is null
  have away : ∀ᵐ z ∂(volume : Measure (Euclid n)), L z ≠ 0 := by
    have proper : LinearMap.ker (L : Euclid n →ₗ[ℝ] V) ≠ ⊤ := fun top => nonzero <|
      ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp top)
    have null := Measure.addHaar_submodule (volume : Measure (Euclid n)) _ proper
    refine measure_mono_null (fun z hz => ?_) null
    simpa using hz
  have eventual (z : Euclid n) (hz : L z ≠ 0) :
      ∀ᶠ m in atTop, q m z = 1 ∧ fderiv ℝ κ ((ε m)⁻¹ • L z) = 0 := by
    have small : ∀ᶠ m in atTop, ε m < ‖L z‖ / 2 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos (norm_pos_iff.mpr hz))
    filter_upwards [small] with m hm
    have far : (ε m)⁻¹ • L z ∉ tsupport (⇑κ) := by
      rw [κ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg (ε_pos m).le, inv_mul_le_iff₀ (ε_pos m), not_le]
      change ε m * 2 < ‖L z‖
      linarith
    refine ⟨?_, fderiv_of_notMem_tsupport ℝ far⟩
    change 1 - κ ((ε m)⁻¹ • L z) = 1
    rw [image_eq_zero_of_notMem_tsupport far, sub_zero]
  -- the bound for the derivative of the cutoff
  have cost : ∃ R : Euclid n → ℝ, Integrable R volume ∧ ∀ m z,
      ‖(φ z * (fderiv ℝ κ ((ε m)⁻¹ • L z) ((ε m)⁻¹ • L e))) • F z‖ ≤ R z := by
    set P : Euclid n → ℝ := fun z => ‖L z‖⁻¹ • φ z with hP
    refine ⟨fun z => 2 * M * ‖L e‖ * (‖P z‖ * ‖F z‖),
      ((pole φ).norm.integrable_mul memF.norm).const_mul _, fun m z => ?_⟩
    have key : ‖fderiv ℝ κ ((ε m)⁻¹ • L z) ((ε m)⁻¹ • L e)‖ ≤ 2 * M * ‖L e‖ * ‖L z‖⁻¹ := by
      have nonneg : 0 ≤ 2 * M * ‖L e‖ * ‖L z‖⁻¹ := by positivity
      by_cases zero : fderiv ℝ κ ((ε m)⁻¹ • L z) = 0
      · simpa [zero] using nonneg
      have inside : (ε m)⁻¹ • L z ∈ tsupport (⇑κ) := by
        by_contra out
        exact zero (fderiv_of_notMem_tsupport ℝ out)
      have nz : L z ≠ 0 := by
        intro h
        apply zero
        rw [h, smul_zero]
        have near : (⇑κ) =ᶠ[𝓝 (0 : V)] fun _ => (1 : ℝ) :=
          κ.eventuallyEq_one
        rw [near.fderiv_eq, fderiv_const_apply]
      rw [κ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, norm_inv,
        Real.norm_of_nonneg (ε_pos m).le, inv_mul_le_iff₀ (ε_pos m)] at inside
      change ‖L z‖ ≤ ε m * 2 at inside
      have inv : (ε m)⁻¹ ≤ 2 * ‖L z‖⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr nz), inv_mul_le_iff₀ (ε_pos m)]
        exact inside
      calc ‖fderiv ℝ κ ((ε m)⁻¹ • L z) ((ε m)⁻¹ • L e)‖
          ≤ M * ‖(ε m)⁻¹ • L e‖ := (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
        _ = M * ((ε m)⁻¹ * ‖L e‖) := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg (ε_pos m).le]
        _ ≤ M * ((2 * ‖L z‖⁻¹) * ‖L e‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right inv (norm_nonneg _)) M0
        _ = 2 * M * ‖L e‖ * ‖L z‖⁻¹ := by ring
    simp only [hP]
    rw [norm_smul, norm_mul, norm_smul (‖L z‖⁻¹), norm_inv, norm_norm]
    calc ‖φ z‖ * ‖fderiv ℝ κ ((ε m)⁻¹ • L z) ((ε m)⁻¹ • L e)‖ * ‖F z‖
        ≤ ‖φ z‖ * (2 * M * ‖L e‖ * ‖L z‖⁻¹) * ‖F z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key (norm_nonneg _)) (norm_nonneg _)
      _ = 2 * M * ‖L e‖ * (‖L z‖⁻¹ * ‖φ z‖ * ‖F z‖) := by ring
  obtain ⟨R, Rint, Rle⟩ := cost
  have intD := int (cutDeriv i φ) (cutDeriv i φ).continuous (cutDeriv i φ).hasCompactSupport memF
  have left : Tendsto (fun m => ∫ z, cutDeriv i (ψ m) z • F z) atTop
      (𝓝 (∫ z, cutDeriv i φ z • F z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖cutDeriv i φ z • F z‖ + R z)
      (fun m => ((cutDeriv i (ψ m)).continuous.aestronglyMeasurable).smul
        memF.aestronglyMeasurable) (intD.norm.add Rint) (fun m => Eventually.of_forall fun z =>
            ?_) ?_
    · rw [D, sub_smul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (Rle m z))
      rw [mul_comm, mul_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (q_le m z)
    · filter_upwards [away] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventual z hz] with m hm
      rw [D, hm.1, hm.2]
      simp
  have right : Tendsto (fun m => ∫ z, ψ m z • G z) atTop (𝓝 (∫ z, φ z • G z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖φ z • G z‖)
      (fun m => ((ψ m).continuous.aestronglyMeasurable).smul memG.aestronglyMeasurable)
      (int φ φ.continuous φ.hasCompactSupport memG).norm (fun m => Eventually.of_forall fun z => ?_)
          ?_
    · change ‖(φ z * q m z) • G z‖ ≤ _
      rw [mul_comm, mul_smul, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (q_le m z)
    · filter_upwards [away] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventual z hz] with m hm
      change φ z • G z = (φ z * q m z) • G z
      rw [hm.1, mul_one]
  have limit : ∫ z, cutDeriv i φ z • F z = -∫ z, φ z • G z :=
    tendsto_nhds_unique left (right.neg.congr fun m => (approx m).symm)
  rw [integral_congr_ae (Eventually.of_forall (onF suppD f)),
    integral_congr_ae (Eventually.of_forall (onF suppφ g))]
  exact limit

/-- A local Sobolev jet extends across the zero set of a linear map when the inverse distance is
locally square integrable. -/
theorem LocalJet.of_punctured {U : Set (Euclid n)} (openU : IsOpen U)
    (L : Euclid n →L[ℝ] V) (nonzero : L ≠ 0) {S : Set (Multiset (Fin n))}
    {J : Multiset (Fin n) → Euclid n → H} (jet : LocalJet (U ∩ {z | L z ≠ 0}) S J)
    (mem : ∀ b ∈ S, LocallyL2 U (J b))
    (pole : ∀ φ : Cutoff n, MemLp (fun z => ‖L z‖⁻¹ • φ z) 2 volume) : LocalJet U S J :=
  .of_step jet.lower mem fun i b hb => HasWeakDerivative.of_punctured openU L nonzero
    (mem b (jet.lower (Multiset.le_cons_self b i) hb)) (mem _ hb) pole (jet.step hb)

end Punctured

end ThermalCrystals.Ground.LiftRegularity
