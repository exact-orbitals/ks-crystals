import ThermalCrystals.Defs
import Common.Analysis.TwoCentreOneElectron

/-!
# Inverse-square Hardy for the scalar Coulomb bootstrap

The regularized vector field x/(2(|x|²+ε²)) proves the sharp three-dimensional
inverse-square estimate by integration by parts. This differs from the
inverse-distance form estimate in the hydrogen module.
-/

open MeasureTheory Filter Topology Set Real InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section
namespace ThermalCrystals.AdjointCoulomb
open CoulombSystems.ProbeHydrogen

/-- Half the regularized radial inverse-square field. -/
def hardyField (ε : ℝ) (i : Fin 3) (x : Phys) : ℝ :=
  (1 / 2) * x i / (‖x‖ ^ 2 + ε ^ 2)

theorem contDiff_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin 3) :
    ContDiff ℝ ∞ (hardyField ε i) := by
  unfold hardyField
  exact (contDiff_const.mul (EuclideanSpace.proj i : Phys →L[ℝ] ℝ).contDiff).div
    ((contDiff_norm_sq ℝ).add contDiff_const) (fun x => by positivity)

theorem fderiv_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (x : Phys) :
    fderiv ℝ (hardyField ε i) x (EuclideanSpace.single i 1) =
      (1 / 2) * (1 / (‖x‖ ^ 2 + ε ^ 2) - 2 * x i ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) := by
  have hp : HasFDerivAt (fun y : Phys => (1 / 2 : ℝ) * y i)
      ((1 / 2 : ℝ) • (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)) x :=
    ((EuclideanSpace.proj i : Phys →L[ℝ] ℝ).hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hd : HasFDerivAt (fun y : Phys => ‖y‖ ^ 2 + ε ^ 2) ((2 : ℕ) • innerSL ℝ x) x := by
    simpa using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hd
  have h := hp.mul hinv
  rw [show hardyField ε i = (fun y : Phys => (1 / 2 : ℝ) * y i) *
      ((fun t : ℝ => t⁻¹) ∘ fun y : Phys => ‖y‖ ^ 2 + ε ^ 2) from
    funext (fun y => by simp [hardyField, div_eq_mul_inv]), h.fderiv]
  simp [EuclideanSpace.inner_single_right]
  field_simp
  ring

/-- Inverse-square Coulomb weight is locally integrable in three dimensions. -/
theorem locallyIntegrable_inverseSquare :
    LocallyIntegrable (fun x : Phys => ‖x‖⁻¹ ^ 2) volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_
    (measurable_norm.inv.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖x‖⁻¹)), one_mul,
    Real.rpow_neg, Real.rpow_two, inv_pow]
  positivity

/-- The singular integral is honest for every compact continuous multiplier. -/
theorem integrable_sq_div_norm_sq {ζ : Phys → ℝ} (hζ : Continuous ζ)
    (hcs : HasCompactSupport ζ) :
    Integrable (fun x => ζ x ^ 2 / ‖x‖ ^ 2) volume := by
  have hcs2 : HasCompactSupport (fun x => ζ x ^ 2) :=
    hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hi := locallyIntegrable_inverseSquare.integrable_smul_left_of_hasCompactSupport
    (hζ.pow 2) hcs2
  simpa only [smul_eq_mul, div_eq_mul_inv, inv_pow, Pi.pow_apply] using hi


/-- Exact divergence of the regularized field. -/
theorem hardyField_divergence {ε : ℝ} (hε : 0 < ε) (x : Phys) :
    (∑ i, fderiv ℝ (hardyField ε i) x (EuclideanSpace.single i 1)) =
      (1 / 2) * (3 / (‖x‖ ^ 2 + ε ^ 2) - 2 * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2) := by
  simp only [fderiv_hardyField hε, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.sum_div, sum_sq_coord]
  simp [Finset.sum_const]

/-- Exact squared length of the field. -/
theorem hardyField_sq_sum (ε : ℝ) (x : Phys) :
    (∑ i, hardyField ε i x ^ 2) =
      (1 / 4) * ‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ^ 2 := by
  simp only [hardyField, div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum,
    sum_sq_coord]
  norm_num

/-- Integration by parts against the regularized radial field is legitimate
for every smooth compactly supported scalar test. -/
theorem ibp_hardyField {ε : ℝ} (hε : 0 < ε) (i : Fin 3) {ζ : Phys → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hcs : HasCompactSupport ζ) :
    (∫ x, hardyField ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (EuclideanSpace.single i 1)) =
      -(∫ x, fderiv ℝ (hardyField ε i) x (EuclideanSpace.single i 1) * ζ x ^ 2) := by
  have hF := contDiff_hardyField hε i
  have hζ2 : ContDiff ℝ ∞ (fun y => ζ y ^ 2) := hζ.pow 2
  have hcs2 : HasCompactSupport (fun y => ζ y ^ 2) :=
    hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact integrable_cont_mul_cs (continuous_fderiv_apply hF _) hζ2.continuous hcs2
  · exact integrable_cont_mul_cs hF.continuous (continuous_fderiv_apply hζ2 _)
      (hcs2.fderiv_apply ℝ _)
  · exact integrable_cont_mul_cs hF.continuous hζ2.continuous hcs2
  · exact fun x _ => (hF.differentiable (by simp)) x
  · exact fun x _ => (hζ2.differentiable (by simp)) x


/-- Three-dimensional inverse-square Hardy before removing the regularization.
Every integral in the estimate is an actual finite integral. -/
theorem regularized_hardy {ε : ℝ} (hε : 0 < ε) {ζ : Phys → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hcs : HasCompactSupport ζ) :
    Integrable (fun x => ζ x ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) volume ∧
      (∫ x, ζ x ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) ≤ 4 * (∫ x, ‖gradient ζ x‖ ^ 2) := by
  let P : Phys → ℝ := fun x => ‖x‖ ^ 2 + ε ^ 2
  let D : Phys → ℝ := fun x => (1 / 2) * (3 / P x - 2 * ‖x‖ ^ 2 / (P x) ^ 2)
  have hp : ∀ x, 0 < P x := fun x => by dsimp [P]; positivity
  have hpc : Continuous P := (continuous_norm.pow 2).add continuous_const
  have hcs2 : HasCompactSupport (fun x => ζ x ^ 2) :=
    hcs.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hW : Integrable (fun x => ζ x ^ 2 / P x) volume := by
    have hh := integrable_cont_mul_cs
      (continuous_const.div hpc (fun x => (hp x).ne')) (hζ.continuous.pow 2) hcs2
      (f := fun x => 1 / P x)
    exact hh.congr (ae_of_all _ (fun x => by simp [div_eq_mul_inv, mul_comm]))
  have hDc : Continuous D := by
    exact continuous_const.mul ((continuous_const.div hpc (fun x => (hp x).ne')).sub
      ((continuous_const.mul (continuous_norm.pow 2)).div (hpc.pow 2)
        (fun x => (pow_pos (hp x) 2).ne')))
  have hDint : Integrable (fun x => D x * ζ x ^ 2) volume :=
    integrable_cont_mul_cs hDc (hζ.continuous.pow 2) hcs2
  have hG := integrable_norm_gradient_sq hζ hcs
  have hCi : ∀ i, Integrable (fun x => hardyField ε i x *
      fderiv ℝ (fun y => ζ y ^ 2) x (EuclideanSpace.single i 1)) volume := fun i =>
    integrable_cont_mul_cs (contDiff_hardyField hε i).continuous
      (continuous_fderiv_apply (hζ.pow 2) _) (hcs2.fderiv_apply ℝ _)
  have hC : Integrable (fun x => ∑ i, hardyField ε i x *
      fderiv ℝ (fun y => ζ y ^ 2) x (EuclideanSpace.single i 1)) volume :=
    integrable_finsetSum _ (fun i _ => hCi i)
  have hIBP : (∫ x, ∑ i, hardyField ε i x *
      fderiv ℝ (fun y => ζ y ^ 2) x (EuclideanSpace.single i 1)) =
        -(∫ x, D x * ζ x ^ 2) := by
    rw [integral_finsetSum _ (fun i _ => hCi i)]
    simp only [ibp_hardyField hε _ hζ hcs, Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum (f := fun i x =>
      fderiv ℝ (hardyField ε i) x (EuclideanSpace.single i 1) * ζ x ^ 2) _
      (fun i _ => integrable_cont_mul_cs
        (continuous_fderiv_apply (contDiff_hardyField hε i) _) (hζ.continuous.pow 2) hcs2)]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (∑ i, fderiv ℝ (hardyField ε i) x (EuclideanSpace.single i 1) * ζ x ^ 2) =
        D x * ζ x ^ 2
      rw [← Finset.sum_mul, hardyField_divergence hε])
  have hlow (x : Phys) : (∑ i, hardyField ε i x ^ 2) + 1 / (4 * P x) ≤ D x := by
    have hpx := hp x
    rw [hardyField_sq_sum]
    change (1 / 4) * ‖x‖ ^ 2 / (P x) ^ 2 + 1 / (4 * P x) ≤ _
    have hl : (1 / 4) * ‖x‖ ^ 2 / (P x) ^ 2 + 1 / (4 * P x) =
        (‖x‖ ^ 2 + P x) / (4 * (P x) ^ 2) := by field_simp [hpx.ne']
    have hr : D x = (6 * P x - 4 * ‖x‖ ^ 2) / (4 * (P x) ^ 2) := by
      change (1 / 2) * (3 / P x - 2 * ‖x‖ ^ 2 / (P x) ^ 2) = _
      field_simp [hpx.ne'] <;> ring
    rw [hl, hr]
    apply (div_le_div_iff_of_pos_right (by positivity : 0 < 4 * (P x) ^ 2)).mpr
    dsimp [P]
    nlinarith [sq_nonneg ε]
  have hpoint (x : Phys) : (1 / 4) * (ζ x ^ 2 / P x) ≤
      ‖gradient ζ x‖ ^ 2 +
        (∑ i, hardyField ε i x * fderiv ℝ (fun y => ζ y ^ 2) x (EuclideanSpace.single i 1)) +
        D x * ζ x ^ 2 := by
    have hb := mul_le_mul_of_nonneg_right (hlow x) (sq_nonneg (ζ x))
    rw [norm_gradient_sq]
    simp only [Fin.sum_univ_three, fderiv_sq_apply hζ] at hb ⊢
    have he : (1 / 4) * (ζ x ^ 2 / P x) = (1 / (4 * P x)) * ζ x ^ 2 := by
      field_simp [(hp x).ne']
    rw [he]
    nlinarith [sq_nonneg (fderiv ℝ ζ x (EuclideanSpace.single 0 1) + ζ x * hardyField ε 0 x),
      sq_nonneg (fderiv ℝ ζ x (EuclideanSpace.single 1 1) + ζ x * hardyField ε 1 x),
      sq_nonneg (fderiv ℝ ζ x (EuclideanSpace.single 2 1) + ζ x * hardyField ε 2 x)]
  refine ⟨hW, ?_⟩
  have hh := integral_mono (hW.const_mul (1 / 4 : ℝ)) ((hG.add hC).add hDint) hpoint
  simp only [Pi.add_apply] at hh
  have hs1 := integral_add (hG.add hC) hDint
  have hs2 := integral_add hG hC
  simp only [Pi.add_apply] at hs1 hs2
  rw [integral_const_mul, hs1, hs2, hIBP] at hh
  linarith


/-- Sharp inverse-square Hardy on real compact smooth tests, including the
integrability assertion needed to use the singular multiplier. -/
theorem hardy_inverseSquare {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hcs : HasCompactSupport ζ) :
    Integrable (fun x => ζ x ^ 2 / ‖x‖ ^ 2) volume ∧
      (∫ x, ζ x ^ 2 / ‖x‖ ^ 2) ≤ 4 * (∫ x, ‖gradient ζ x‖ ^ 2) := by
  have hε : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hi := integrable_sq_div_norm_sq hζ.continuous hcs
  refine ⟨hi, ?_⟩
  have hlim : Tendsto (fun k : ℕ => ∫ x, ζ x ^ 2 / (‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2))
      atTop (𝓝 (∫ x, ζ x ^ 2 / ‖x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ζ x ^ 2 / ‖x‖ ^ 2) ?_ hi ?_ ?_
    · intro k
      have hd : Continuous (fun x : Phys => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2) :=
        (continuous_norm.pow 2).add continuous_const
      exact ((hζ.continuous.pow 2).div hd (fun x =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε k))).ne')).aestronglyMeasurable
    · intro k
      filter_upwards [measure_singleton (μ := (volume : Measure Phys)) (0 : Phys) |>
        compl_mem_ae_iff.mpr] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hp : 0 < ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hx0)
        (le_add_of_nonneg_right (sq_nonneg _))
    · filter_upwards [measure_singleton (μ := (volume : Measure Phys)) (0 : Phys) |>
        compl_mem_ae_iff.mpr] with x hx
      have hx0 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
      have ht : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hd : Tendsto (fun k : ℕ => ‖x‖ ^ 2 + (1 / ((k : ℝ) + 1)) ^ 2)
          atTop (𝓝 (‖x‖ ^ 2)) := by simpa using (ht.pow 2).const_add (‖x‖ ^ 2)
      exact tendsto_const_nhds.div hd hx0
  exact le_of_tendsto' hlim (fun k => (regularized_hardy (hε k) hζ hcs).2)


/-- The sharp estimate at an arbitrary fixed Coulomb centre. -/
theorem hardy_inverseSquare_test (R : Phys) {f : Phys → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2 / ‖x - R‖ ^ 2) volume ∧
      (∫ x, f x ^ 2 / ‖x - R‖ ^ 2) ≤ 4 * (∫ x, ‖gradient f x‖ ^ 2) := by
  obtain ⟨hi, hb⟩ := hardy_inverseSquare (hf.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight R))
  have he : (fun x => f (x + R) ^ 2 / ‖x‖ ^ 2) =
      (fun x => f x ^ 2 / ‖x - R‖ ^ 2) ∘ (fun x => x + R) := by
    funext x
    simp
  refine ⟨?_, ?_⟩
  · change Integrable (fun x => f (x + R) ^ 2 / ‖x‖ ^ 2) volume at hi
    rw [he] at hi
    exact (measurePreserving_add_right volume R).integrable_comp_emb
      (Homeomorph.addRight R).measurableEmbedding |>.mp hi
  · change (∫ x, f (x + R) ^ 2 / ‖x‖ ^ 2) ≤
      4 * (∫ x, ‖gradient (fun y => f (y + R)) x‖ ^ 2) at hb
    simp_rw [TwoCentre.OneElectron.gradient_add_right (hf.differentiable (by decide)) R] at hb
    have hleft : (∫ x, f (x + R) ^ 2 / ‖x‖ ^ 2) =
        ∫ x, f x ^ 2 / ‖x - R‖ ^ 2 := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x => f x ^ 2 / ‖x - R‖ ^ 2) R)
    rw [hleft, integral_add_right_eq_self (fun x => ‖gradient f x‖ ^ 2) R] at hb
    exact hb

/-- The inverse-square multiplier estimate on the existing genuine weak H¹
space. The smooth-to-H¹ transfer is the proved general nonnegative-weight
transfer from TwoCentre.OneElectron, not an additional classical input. -/
theorem hardy_inverseSquare_h1 (R : Phys) {f : Phys → ℝ} {g : Phys → Phys}
    (h : RealAnalysis.H1.IsH1Gradient f g) :
    Integrable (fun x => f x ^ 2 / ‖x - R‖ ^ 2) volume ∧
      (∫ x, f x ^ 2 / ‖x - R‖ ^ 2) ≤ 4 * (∫ x, ‖g x‖ ^ 2) := by
  let w : Phys → ℝ := fun x => ‖x - R‖⁻¹ ^ 2
  have hcore : ∀ ζ ∈ CoulombSystems.testFns Set.univ,
      Integrable (fun x => w x * ζ x ^ 2) volume ∧
        (∫ x, w x * ζ x ^ 2) ≤ 4 * (∫ x, ‖gradient ζ x‖ ^ 2) +
          0 * (∫ x, ζ x ^ 2) := by
    intro ζ hζ
    simpa only [w, div_eq_mul_inv, inv_pow, mul_comm, zero_mul, add_zero] using
      hardy_inverseSquare_test R hζ.1 hζ.2.1
  have hh := TwoCentre.OneElectron.form_bound_h1 (w := w) (A := 4) (B := 0)
    (fun x => sq_nonneg _) (by norm_num) (by norm_num) hcore h
  simpa only [w, div_eq_mul_inv, inv_pow, mul_comm, zero_mul, add_zero] using hh


/-- Compact smooth tests have actual square-integrable gradients. -/
theorem gradient_test_memLp {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) : MemLp (gradient φ) 2 volume := by
  have hc : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hφ.continuous_fderiv (by simp))
  have hs : HasCompactSupport (gradient φ) :=
    (hcs.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Phys).symm) (map_zero _)
  exact hc.memLp_of_hasCompactSupport hs

/-- Cauchy–Schwarz for the actual L² representatives used in test estimates. -/
theorem abs_integral_mul_le_l2 {f g : Phys → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) :
    |(∫ x, f x * g x)| ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have he : (∫ x, f x * g x) = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp [mul_comm]
  rw [he]
  exact abs_real_inner_le_norm _ _

/-- A Coulomb pole times an L² function acts boundedly on H¹ test functions.
The integral is finite and the factor 2 is the Hardy multiplier constant. -/
theorem pole_test_duality (R : Phys) {f φ : Phys → ℝ} (hf : MemLp f 2 volume)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    Integrable (fun x => f x * (φ x / ‖x - R‖)) volume ∧
      |(∫ x, f x * (φ x / ‖x - R‖))| ≤
        2 * ‖hf.toLp f‖ * ‖(gradient_test_memLp hφ hcs).toLp (gradient φ)‖ := by
  have hm : AEStronglyMeasurable (fun x => φ x / ‖x - R‖) volume :=
    (hφ.continuous.measurable.div (continuous_id.sub continuous_const).norm.measurable).aestronglyMeasurable
  have hb := hardy_inverseSquare_test R hφ hcs
  have hp : MemLp (fun x => φ x / ‖x - R‖) 2 volume :=
    (memLp_two_iff_integrable_sq hm).mpr (by simpa only [div_pow] using hb.1)
  have hg := gradient_test_memLp hφ hcs
  have he1 : (∫ x, φ x ^ 2 / ‖x - R‖ ^ 2) =
      ‖hp.toLp (fun x => φ x / ‖x - R‖)‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, div_pow] using
      CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp hp
  have he2 := CoulombSystems.ProbeFree.integral_norm_sq_eq_norm_toLp hg
  have hn : ‖hp.toLp (fun x => φ x / ‖x - R‖)‖ ≤ 2 * ‖hg.toLp (gradient φ)‖ := by
    have hh := hb.2
    rw [he1, he2] at hh
    nlinarith [norm_nonneg (hp.toLp (fun x => φ x / ‖x - R‖)), norm_nonneg (hg.toLp (gradient φ))]
  refine ⟨hf.integrable_mul hp, ?_⟩
  calc
    _ ≤ ‖hf.toLp f‖ * ‖hp.toLp (fun x => φ x / ‖x - R‖)‖ := abs_integral_mul_le_l2 hf hp
    _ ≤ ‖hf.toLp f‖ * (2 * ‖hg.toLp (gradient φ)‖) :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := by ring

end ThermalCrystals.AdjointCoulomb
