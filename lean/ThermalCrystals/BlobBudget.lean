import ThermalCrystals.BlobBudgetScales
import Common.Analysis.OneElectronH0
import Common.Analysis.TestFnOps

/-!
# Density and self-energy budgets for overlapping radial blobs

The Fisher energy uses the
canonical weak gradient in `H¹`, so the estimates include the zero set of the density.
-/

open MeasureTheory Set Finset Module RealAnalysis.C2WeakGradient RealAnalysis.H1
open scoped ContDiff ENNReal

noncomputable section

namespace ThermalCrystals
namespace BlobBudget

/-- The reference unit density is `u²`, where `u` is a nonnegative smooth test function. -/
structure UnitBlob (u : Phys → ℝ) : Prop where
  root_test : u ∈ CoulombSystems.testFns (Metric.ball 0 1)
  root_nonneg : ∀ x, 0 ≤ u x
  mass : (∫ x, u x ^ 2) = 1

/-- Radius of the tag at distance `‖y - x₀‖` from the gate center. -/
def tagRadius (x₀ : Phys) (R : ℝ) (y : Phys) : ℝ := (R - ‖y - x₀‖) / 2

/-- Square root of a single blob with center `y` and radius `a`. -/
def blobRoot (u : Phys → ℝ) (a : ℝ) (y x : Phys) : ℝ :=
  Real.sqrt ((a ^ 3)⁻¹) * u (a⁻¹ • (x - y))

/-- Total density of the blobs, with overlap allowed. -/
def density {n : ℕ} (u : Phys → ℝ) (a : Fin n → ℝ) (y : Fin n → Phys) (x : Phys) : ℝ :=
  ∑ i, (blobRoot u (a i) (y i) x) ^ 2

private theorem density_nonneg {n : ℕ} (u : Phys → ℝ) (a : Fin n → ℝ) (y : Fin n → Phys) (x : Phys) :
    0 ≤ density u a y x := sum_nonneg fun _ _ => sq_nonneg _

private theorem density_eq_sum {n : ℕ} (u : Phys → ℝ) (a : Fin n → ℝ) (y : Fin n → Phys) :
    density u a y = ∑ i, fun x => (blobRoot u (a i) (y i) x) ^ 2 := by
  funext x
  simp only [density, Finset.sum_apply]

private theorem root_test {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    blobRoot u a y ∈ CoulombSystems.testFns univ := by
  have ht := CoulombSystems.testFns_translate (CoulombSystems.testFns_dilate hu.root_test ha.ne') y
  exact ⟨contDiff_const.mul ht.1, ht.2.1.mul_left, subset_univ _⟩

private theorem root_sq (u : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y x : Phys) :
    (blobRoot u a y x) ^ 2 = (a ^ 3)⁻¹ * u (a⁻¹ • (x - y)) ^ 2 := by
  rw [blobRoot, mul_pow, Real.sq_sqrt (by positivity)]

private theorem scaled_integral (f : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ x, f (a⁻¹ • (x - y))) = a ^ 3 * (∫ x, f x) := by
  rw [integral_sub_right_eq_self (fun x => f (a⁻¹ • x)) y,
    Measure.integral_comp_inv_smul_of_nonneg volume f ha.le, finrank_euclideanSpace_fin, smul_eq_mul]

/-- The density of each scaled blob has mass one. -/
theorem blob_mass {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ x, (blobRoot u a y x) ^ 2) = 1 := by
  simp_rw [root_sq u ha]
  rw [integral_const_mul, scaled_integral (fun x => u x ^ 2) ha, hu.mass, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ ha.ne')]

private theorem root_gradient {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y x : Phys) :
    gradient (blobRoot u a y) x =
      (Real.sqrt ((a ^ 3)⁻¹) * a⁻¹) • gradient u (a⁻¹ • (x - y)) := by
  let w : Phys → ℝ := fun z => u (a⁻¹ • z)
  have hw := CoulombSystems.testFns_dilate hu.root_test ha.ne'
  have hw' := CoulombSystems.testFns_translate hw y
  have hdiff : DifferentiableAt ℝ (fun z => w (z - y)) x :=
    (hw'.1.differentiable (by simp)).differentiableAt
  have hmul : gradient (blobRoot u a y) x =
      Real.sqrt ((a ^ 3)⁻¹) • gradient (fun z => w (z - y)) x := by
    rw [show blobRoot u a y = (fun z => Real.sqrt ((a ^ 3)⁻¹) * w (z - y)) by rfl]
    unfold gradient
    rw [fderiv_const_mul hdiff, map_smul]
  rw [hmul, CoulombSystems.gradient_translate, show w = (fun z => u (a⁻¹ • z)) by rfl,
    CoulombSystems.gradient_dilate, smul_smul]

private theorem root_energy {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ x, ‖gradient (blobRoot u a y) x‖ ^ 2) =
      (∫ x, ‖gradient u x‖ ^ 2) * a ^ (-2 : ℝ) := by
  simp_rw [root_gradient hu ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [integral_const_mul, scaled_integral (fun x => ‖gradient u x‖ ^ 2) ha,
    mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg_ofNat, _root_.zpow_neg, zpow_ofNat]
  field_simp

private theorem root_isH1Gradient {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    IsH1Gradient (blobRoot u a y) (gradient (blobRoot u a y)) := by
  have ht := root_test hu ha y
  exact ⟨CoulombSystems.ProbeFree.test_memLp ht, CoulombSystems.ProbeFree.test_gradient_memLp ht,
    classical_hasWeakGradient ht.1⟩

private theorem root_sq_memLp {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    MemLp (fun x => (blobRoot u a y x) ^ 2) (ENNReal.ofReal (5 / 3)) volume := by
  have ht := root_test hu ha y
  have hs : HasCompactSupport (fun x => (blobRoot u a y x) ^ 2) :=
    ht.2.1.comp_left (g := fun s : ℝ => s ^ 2) (by norm_num)
  exact (ht.1.continuous.pow 2).memLp_of_hasCompactSupport hs

private theorem lpNorm_eq_power {f : Phys → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hm : AEStronglyMeasurable f volume) :
    lpNorm f (ENNReal.ofReal (5 / 3)) volume = (∫ x, (f x) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hm,
    ENNReal.toReal_ofReal (by norm_num), show (5 / 3 : ℝ)⁻¹ = 3 / 5 by norm_num]
  simp_rw [Real.norm_of_nonneg (hf _)]

private theorem root_sq_power_integral (u : Phys → ℝ) {a : ℝ} (ha : 0 < a) (y : Phys) :
    (∫ x, ((blobRoot u a y x) ^ 2) ^ (5 / 3 : ℝ)) =
      a ^ (-2 : ℝ) * (∫ x, (u x ^ 2) ^ (5 / 3 : ℝ)) := by
  simp_rw [root_sq u ha, Real.mul_rpow (by positivity : 0 ≤ (a ^ 3)⁻¹) (sq_nonneg (u _))]
  rw [integral_const_mul, scaled_integral (fun x => (u x ^ 2) ^ (5 / 3 : ℝ)) ha, ← mul_assoc]
  congr 1
  have hcoef : ((a ^ 3)⁻¹) ^ (5 / 3 : ℝ) = a ^ (-5 : ℝ) := by
    rw [← Real.rpow_neg_one (a ^ 3), ← Real.rpow_natCast_mul ha.le, ← Real.rpow_mul ha.le]
    norm_num
  rw [hcoef, ← Real.rpow_natCast a 3, ← Real.rpow_add ha]
  norm_num

private theorem root_sq_lpNorm {u : Phys → ℝ} (hu : UnitBlob u) {a : ℝ} (ha : 0 < a) (y : Phys) :
    lpNorm (fun x => (blobRoot u a y x) ^ 2) (ENNReal.ofReal (5 / 3)) volume =
      (∫ x, (u x ^ 2) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ) * a ^ (-(6 / 5) : ℝ) := by
  have hi : 0 ≤ ∫ x, (u x ^ 2) ^ (5 / 3 : ℝ) :=
    integral_nonneg fun x => Real.rpow_nonneg (sq_nonneg (u x)) _
  rw [lpNorm_eq_power (fun _ => sq_nonneg _) (root_sq_memLp hu ha y).aestronglyMeasurable,
    root_sq_power_integral u ha, Real.mul_rpow (Real.rpow_nonneg ha.le _) hi,
    ← Real.rpow_mul ha.le, show (-2 : ℝ) * (3 / 5) = -(6 / 5) by norm_num, mul_comm]

private theorem density_power_integrable {u : Phys → ℝ} (hu : UnitBlob u) {n : ℕ}
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys) :
    MemLp (density u a y) (ENNReal.ofReal (5 / 3)) volume ∧
      Integrable (fun x => (density u a y x) ^ (5 / 3 : ℝ)) volume := by
  have hm : MemLp (density u a y) (ENNReal.ofReal (5 / 3)) volume := by
    rw [density_eq_sum]
    exact memLp_finsetSum' (p := ENNReal.ofReal (5 / 3)) (μ := (volume : Measure Phys))
      (f := fun i x => (blobRoot u (a i) (y i) x) ^ 2) univ
      (fun i _ => root_sq_memLp hu (ha i) (y i))
  refine ⟨hm, ?_⟩
  have hi := hm.integrable_norm_rpow (by norm_num) (by simp)
  rw [ENNReal.toReal_ofReal (by norm_num)] at hi
  simpa only [Real.norm_of_nonneg (density_nonneg u a y _)] using hi

end BlobBudget

open BlobBudget

/-- The density-power and Fisher costs of an arbitrary finite list of
positive radii. Only the two stated inverse-power sums enter the estimate. -/
theorem blob_fisher_of_inverse_moments {u : Phys → ℝ} (hu : UnitBlob u) {n : ℕ}
    (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (y : Fin n → Phys) {S Q : ℝ}
    (mom : (∑ i, (a i) ^ (-(6/5):ℝ)) ≤ S) (quad : (∑ i, (a i) ^ (-(2:ℝ))) ≤ Q) :
    let L := (∫ x, (u x ^ 2) ^ (5/3:ℝ)) ^ (3/5:ℝ)
    let T := ∫ x, ‖gradient u x‖^2
    ∃ G : Phys → Phys, IsH1Gradient (fun x => Real.sqrt (density u a y x)) G ∧
      Integrable (fun x => (density u a y x) ^ (5/3:ℝ)) volume ∧
      (∫ x, (density u a y x) ^ (5/3:ℝ)) ≤ (L*S) ^ (5/3:ℝ) ∧
      (∫ x, ‖G x‖^2) ≤ T*Q := by
  intro L T
  have hL : 0 ≤ L := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hT : 0 ≤ T := integral_nonneg fun _ => by positivity
  obtain ⟨G, hG, _, hfish⟩ := CoulombSystems.OneElectronH0.finite_norm_contraction
    (fun i => root_isH1Gradient hu (ha i) (y i))
  obtain ⟨hρ, hρint⟩ := density_power_integrable hu a ha y
  refine ⟨G, hG, hρint, ?_, ?_⟩
  · have hnorm : lpNorm (density u a y) (ENNReal.ofReal (5/3)) volume ≤ L*S := calc
      _ ≤ ∑ i, lpNorm (fun x => (blobRoot u (a i) (y i) x)^2) (ENNReal.ofReal (5/3)) volume := by
        rw [density_eq_sum]
        exact lpNorm_sum_le (s := univ) (fun i _ => root_sq_memLp hu (ha i) (y i)) (by norm_num)
      _ = L * (∑ i, (a i) ^ (-(6/5):ℝ)) := by simp_rw [root_sq_lpNorm hu (ha _)]; rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left mom hL
    rw [lpNorm_eq_power (density_nonneg u a y) hρ.aestronglyMeasurable] at hnorm
    have hi : 0 ≤ ∫ x, (density u a y x) ^ (5/3:ℝ) :=
      integral_nonneg fun x => Real.rpow_nonneg (density_nonneg u a y x) _
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hi _) hnorm (by norm_num : 0 ≤ (5/3:ℝ))
    rwa [← Real.rpow_mul hi, show (3/5:ℝ)*(5/3) = 1 by norm_num, Real.rpow_one] at h
  · apply hfish.trans
    simp_rw [root_energy hu (ha _)]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left quad hT

/-- For arbitrary centers and radii satisfying the gate budgets, the sum of the `L^(5/3)` density integral and
Fisher energy is at most `C * K² / r²`, with `C` uniform in the tag list, `K`, and `r`. -/
theorem blob_fisher_budget_for_radii {u : Phys → ℝ} (hu : UnitBlob u) (B D c : ℝ) :
    ∃ C ≥ 0, ∀ {n : ℕ} (r K : ℝ) (a : Fin n → ℝ) (y : Fin n → Phys),
      GatedRadii a r K B D c →
      ∃ G : Phys → Phys, IsH1Gradient (fun x => Real.sqrt (density u a y x)) G ∧
        Integrable (fun x => (density u a y x) ^ (5 / 3 : ℝ)) volume ∧
        (∫ x, (density u a y x) ^ (5 / 3 : ℝ)) + (∫ x, ‖G x‖ ^ 2) ≤ C * K ^ 2 / r ^ 2 := by
  let L : ℝ := (∫ x, (u x ^ 2) ^ (5 / 3 : ℝ)) ^ (3 / 5 : ℝ)
  let T : ℝ := ∫ x, ‖gradient u x‖ ^ 2
  let M : ℝ → ℝ := fun p => B + D * c ^ (1 - p) / (1 - (2 : ℝ) ^ (1 - p))
  let C₀ := (L * M (6 / 5)) ^ (5 / 3 : ℝ) + T * M 2
  refine ⟨max 0 C₀, le_max_left _ _, ?_⟩
  intro n r K a y h
  have ha (i : Fin n) := h.pos i
  have hr := h.radius_pos
  have hk : 0 < K := by linarith [h.crowd_ge_four]
  have hscale : 0 < K / r := div_pos hk hr
  have hL : 0 ≤ L := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hM {p : ℝ} (hp : 1 < p) : 0 ≤ M p := by
    have hq : (2 : ℝ) ^ (1 - p) < 1 := by
      rw [← Real.rpow_zero 2]
      exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 (by linarith)
    exact add_nonneg h.cap_nonneg (div_nonneg
      (mul_nonneg h.shell_nonneg (Real.rpow_nonneg h.gap_factor_pos.le _)) (sub_nonneg.mpr hq.le))
  obtain ⟨G, hG, hρint, hpower, hkin⟩ := blob_fisher_of_inverse_moments hu a ha y
    (h.inverse_power_budget (p := 6 / 5) (by norm_num)) (h.inverse_power_budget (p := 2) (by norm_num))
  refine ⟨G, hG, hρint, ?_⟩
  change _ ≤ (L * (M (6/5) * (K/r)^(6/5:ℝ)))^(5/3:ℝ) at hpower
  rw [← mul_assoc, Real.mul_rpow (mul_nonneg hL (hM (by norm_num))) (Real.rpow_nonneg hscale.le _),
    ← Real.rpow_mul hscale.le, show (6/5:ℝ)*(5/3) = 2 by norm_num, Real.rpow_two] at hpower
  change _ ≤ T*(M 2*(K/r)^(2:ℝ)) at hkin
  rw [← mul_assoc, Real.rpow_two] at hkin
  calc
    (∫ x, (density u a y x) ^ (5 / 3 : ℝ)) + (∫ x, ‖G x‖ ^ 2) ≤ C₀ * (K / r) ^ 2 := by
      exact (add_le_add hpower hkin).trans_eq (by dsimp only [C₀]; rw [add_mul])
    _ ≤ max 0 C₀ * (K / r) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    _ = _ := by rw [div_pow, mul_div_assoc]

/-- For a fixed profile and gate constants, the sum of the `L^(5/3)` density integral and
Fisher energy is at most `C * K² / r²`, with `C` uniform in the tag list, `K`, and `r`. -/
theorem blob_fisher_budget {u : Phys → ℝ} (hu : UnitBlob u) (B D c : ℝ) :
    ∃ C ≥ 0, ∀ {n : ℕ} (x₀ : Phys) (R r K : ℝ) (y : Fin n → Phys),
      let a := fun i => tagRadius x₀ R (y i)
      GatedRadii a r K B D c →
      ∃ G : Phys → Phys, IsH1Gradient (fun x => Real.sqrt (density u a y x)) G ∧
        Integrable (fun x => (density u a y x) ^ (5 / 3 : ℝ)) volume ∧
        (∫ x, (density u a y x) ^ (5 / 3 : ℝ)) + (∫ x, ‖G x‖ ^ 2) ≤ C * K ^ 2 / r ^ 2 := by
  obtain ⟨C,hC,budget⟩ := blob_fisher_budget_for_radii hu B D c
  exact ⟨C,hC,fun x₀ R r K y => budget r K (fun i => tagRadius x₀ R (y i)) y⟩

/-- The sum of inverse radii is at most `C * K * (1 + log K) / r` with `C` uniform in
`K`, `r`, and the gated list. -/
theorem blob_self_budget (B D c : ℝ) :
    ∃ C ≥ 0, ∀ {n : ℕ} (x₀ : Phys) (R r K : ℝ) (y : Fin n → Phys),
      let a := fun i => tagRadius x₀ R (y i)
      GatedRadii a r K B D c → (∑ i, (a i)⁻¹) ≤ C * K * (1 + Real.log K) / r := by
  let C₀ := B + D * (1 - Real.log c / Real.log 2 + 1 / Real.log 2)
  refine ⟨max 0 C₀, le_max_left _ _, ?_⟩
  intro n x₀ R r K y a h
  have hk : 0 ≤ K := by linarith [h.crowd_ge_four]
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by linarith [h.crowd_ge_four])
  have hlogc : Real.log c ≤ 0 := Real.log_nonpos h.gap_factor_pos.le h.gap_factor_le_one
  have hb : 0 ≤ B + D * (1 - Real.log c / Real.log 2) := by
    exact add_nonneg h.cap_nonneg (mul_nonneg h.shell_nonneg
      (sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg hlogc (Real.log_nonneg (by norm_num))).trans zero_le_one)))
  have hd : 0 ≤ D / Real.log 2 := div_nonneg h.shell_nonneg (Real.log_nonneg (by norm_num))
  refine h.inverse_radius_budget.trans ?_
  rw [div_le_div_iff_of_pos_right h.radius_pos, mul_right_comm (max 0 C₀)]
  apply mul_le_mul_of_nonneg_right _ hk
  calc
    _ ≤ C₀ * (1 + Real.log K) := by
      let P := B + D * (1 - Real.log c / Real.log 2)
      let Q := D / Real.log 2
      change 0 ≤ P at hb
      change 0 ≤ Q at hd
      rw [show C₀ = P + Q by dsimp [C₀, P, Q]; ring]
      rw [show B + D * (1 + (Real.log K - Real.log c) / Real.log 2) =
        P + Q * Real.log K by dsimp [P, Q]; ring]
      nlinarith [mul_nonneg hb hlogK]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end ThermalCrystals
