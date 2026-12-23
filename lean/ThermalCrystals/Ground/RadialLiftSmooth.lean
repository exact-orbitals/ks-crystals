module

public import ThermalCrystals.Ground.CartesianEnergy
public import ThermalCrystals.Ground.PolarTestFunctions
public import ThermalCrystals.Ground.ColumnHardy
public import ThermalCrystals.Ground.AngularPolynomial
public import ThermalCrystals.Ground.PartialWaveLift
public import ThermalCrystals.Ground.SolidHarmonicDerivatives
public import ThermalCrystals.EuclideanCalculus

/-! # Angular coefficients of a smooth function at the origin

For `g : ℝ³ → H` smooth with compact support, the angular coefficient `r ↦ [g]_{d,α}(r)` is smooth
on the whole line (`contDiff_angCoeff`), and its Taylor coefficients at `0` vanish below the degree
`d` and in the other parity (`iteratedDeriv_angCoeff_eq_zero`). A function of the radius that is
flat to high order at `0`, multiplied by a power of the radius, is a smooth function of `r²`
(`contDiff_powerProfile`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology MvPolynomial
open ThermalCrystals.Ground.ColumnRegularity
open scoped ContDiff ENNReal InnerProductSpace Pointwise

namespace ThermalCrystals.Ground.RadialLift

/-! ## Radial functions -/

section Radial

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {φ : ℝ → G}

theorem partialD_radial (hφ : ContDiff ℝ ∞ φ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (k : Fin n) : partialD k (fun y => φ ‖y‖) x = (x k / ‖x‖) • deriv φ ‖x‖ := by
  have h := ((hφ.differentiable (by simp) ‖x‖).hasDerivAt).hasFDerivAt.comp x
      (hasFDerivAt_euclidean_norm hx)
  unfold partialD
  rw [show (fun y : EuclideanSpace ℝ (Fin n) => φ ‖y‖) = φ ∘ fun y => ‖y‖ from rfl, h.fderiv]
  simp [EuclideanSpace.inner_single_right, div_eq_inv_mul]
  exact smul_smul _ _ _

theorem partialD_partialD_radial (hφ : ContDiff ℝ ∞ φ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (k : Fin n) : partialD k (partialD k (fun y => φ ‖y‖)) x =
      (x k / ‖x‖) ^ 2 • deriv (deriv φ) ‖x‖ +
        (‖x‖⁻¹ - x k ^ 2 / ‖x‖ ^ 3) • deriv φ ‖x‖ := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  have e : partialD k (fun y : EuclideanSpace ℝ (Fin n) => φ ‖y‖) =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin n) => (y k * ‖y‖⁻¹) • deriv φ ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [partialD_radial hφ hy, div_eq_mul_inv]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) x := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖⁻¹)
      ((-(‖x‖ ^ 2)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv hr).comp_hasFDerivAt x (hasFDerivAt_euclidean_norm hx)
  have h3 := ((hφ'.differentiable (by simp) ‖x‖).hasDerivAt).hasFDerivAt.comp x
    (hasFDerivAt_euclidean_norm hx)
  have h := (h1.mul h2).smul h3
  unfold partialD at e ⊢
  rw [e.fderiv_eq, show (fun y : EuclideanSpace ℝ (Fin n) => (y k * ‖y‖⁻¹) • deriv φ ‖y‖) =
    ((fun y : EuclideanSpace ℝ (Fin n) => y k) * fun y => ‖y‖⁻¹) •
      (deriv φ ∘ fun y : EuclideanSpace ℝ (Fin n) => ‖y‖) from rfl, h.fderiv]
  simp [EuclideanSpace.inner_single_right, smul_smul]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp
    ring

theorem sum_sq_coord (x : EuclideanSpace ℝ (Fin n)) : ∑ k, x k ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

/-- The Laplacian of a radial function off the origin. -/
theorem lap_radial (hφ : ContDiff ℝ ∞ φ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    lap (fun y => φ ‖y‖) x = deriv (deriv φ) ‖x‖ + (((n:ℝ) - 1) / ‖x‖) • deriv φ ‖x‖ := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  unfold lap
  rw [Finset.sum_congr rfl fun k _ => partialD_partialD_radial hφ hx k, Finset.sum_add_distrib,
    ← Finset.sum_smul, ← Finset.sum_smul]
  have a : ∑ k, (x k / ‖x‖) ^ 2 = 1 := by
    simp only [div_pow]
    rw [← Finset.sum_div, sum_sq_coord, div_self (pow_ne_zero 2 hr)]
  have b : ∑ k, (‖x‖⁻¹ - x k ^ 2 / ‖x‖ ^ 3) = ((n:ℝ) - 1) / ‖x‖ := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sum_sq_coord, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [a, b, one_smul]

/-- A smooth radial function is a smooth function of the radius. -/
theorem radial_profile {D : EuclideanSpace ℝ (Fin n) → G} (hD : ContDiff ℝ ∞ D)
    (rad : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ = ‖y‖ → D x = D y)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ ∞ (fun r : ℝ => D (r • e)) ∧ D = fun x => (fun r : ℝ => D (r • e)) ‖x‖ := by
  refine ⟨hD.comp (contDiff_id.smul contDiff_const), funext fun x => rad _ _ ?_⟩
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]

end Radial

/-! ## A flat function of the radius divided by a power -/

section Flat

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem flat_bound {ρ : ℝ → H} (hρ : ContDiff ℝ ∞ ρ) {N : ℕ}
    (flat : ∀ i ≤ N, iteratedDeriv i ρ 0 = 0) :
    ∀ j i : ℕ, i + j = N + 1 → ∃ C ≥ (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ‖iteratedDeriv i ρ s‖ ≤ C * s ^ j := by
  have cont (i : ℕ) : Continuous (iteratedDeriv i ρ) :=
    hρ.continuous_iteratedDeriv i (by exact_mod_cast le_top)
  have diff (i : ℕ) : Differentiable ℝ (iteratedDeriv i ρ) :=
    hρ.differentiable_iteratedDeriv i (by exact_mod_cast WithTop.coe_lt_top _)
  intro j
  induction j with
  | zero =>
    intro i _
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (cont i).continuousOn
      (s := Icc (0:ℝ) 1)
    refine ⟨max C 0, le_max_right _ _, fun s hs => ?_⟩
    rw [pow_zero, mul_one]
    exact (hC s hs).trans (le_max_left _ _)
  | succ j ih =>
    intro i hi
    obtain ⟨C, hC, bound⟩ := ih (i + 1) (by omega)
    refine ⟨C, hC, fun s hs => ?_⟩
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := iteratedDeriv i ρ)
      (f' := iteratedDeriv (i + 1) ρ) (a := 0) (b := s) (C := C * s ^ j)
      (fun t _ => by
        rw [iteratedDeriv_succ]
        exact (diff i t).hasDerivAt.hasDerivWithinAt)
      (fun t ht => (bound t ⟨ht.1, ht.2.le.trans hs.2⟩).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2.le j) hC))
      s (right_mem_Icc.2 hs.1)
    rw [flat i (by omega), sub_zero, sub_zero] at h
    rw [pow_succ, ← mul_assoc]
    exact h

/-- `t ^ β ρ⁽ⁱ⁾(√t)` for `t > 0`, and `0` otherwise. -/
def powerProfile (ρ : ℝ → H) (β : ℝ) (i : ℕ) (t : ℝ) : H :=
  if 0 < t then t ^ β • iteratedDeriv i ρ (Real.sqrt t) else 0

theorem powerProfile_bound {ρ : ℝ → H} (hρ : ContDiff ℝ ∞ ρ) {N i : ℕ} (hi : i ≤ N)
    (flat : ∀ i ≤ N, iteratedDeriv i ρ 0 = 0) (β : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ t : ℝ, |t| ≤ 1 →
      ‖powerProfile ρ β i t‖ ≤ C * |t| ^ (β + ((N:ℝ) + 1 - i) / 2) := by
  obtain ⟨C, hC, bound⟩ := flat_bound hρ flat (N + 1 - i) i (by omega)
  refine ⟨C, hC, fun t ht => ?_⟩
  unfold powerProfile
  split_ifs with h
  · rw [abs_of_pos h] at ht ⊢
    have hs : Real.sqrt t ∈ Icc (0:ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 ht⟩
    have e : Real.sqrt t ^ (N + 1 - i) = t ^ (((N:ℝ) + 1 - i) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h.le,
        Nat.cast_sub (by omega)]
      push_cast
      ring_nf
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h _), Real.rpow_add h]
    calc t ^ β * ‖iteratedDeriv i ρ (Real.sqrt t)‖
        ≤ t ^ β * (C * t ^ (((N:ℝ) + 1 - i) / 2)) :=
          mul_le_mul_of_nonneg_left (e ▸ bound _ hs) (Real.rpow_nonneg h.le _)
      _ = _ := by ring
  · rw [norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)

theorem powerProfile_zero (ρ : ℝ → H) (β : ℝ) (i : ℕ) : powerProfile ρ β i 0 = 0 := by
  simp [powerProfile]

theorem hasDerivAt_powerProfile_zero {ρ : ℝ → H} (hρ : ContDiff ℝ ∞ ρ) {N i : ℕ} (hi : i ≤ N)
    (flat : ∀ i ≤ N, iteratedDeriv i ρ 0 = 0) (β : ℝ)
    (e : 1 < β + ((N:ℝ) + 1 - i) / 2) : HasDerivAt (powerProfile ρ β i) 0 0 := by
  obtain ⟨C, hC, bound⟩ := powerProfile_bound hρ hi flat β
  set a := β + ((N:ℝ) + 1 - i) / 2 with ha
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, powerProfile_zero, sub_zero, smul_zero]
  have small : Tendsto (fun t : ℝ => C * |t| ^ (a - 1)) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => |t| ^ (a - 1)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => |t| ^ (a - 1) :=
        continuous_abs.rpow_const fun _ => Or.inr (by linarith)
      simpa [Real.zero_rpow (show a - 1 ≠ 0 by linarith)] using hc.tendsto 0
    simpa using h.const_mul C
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  filter_upwards [small.eventually_le_const hc, Metric.ball_mem_nhds (0:ℝ) one_pos] with t ht h1
  have t1 : |t| ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at h1
    exact h1.le
  refine (bound t t1).trans ?_
  have split : |t| ^ a = |t| ^ (a - 1) * |t| := by
    conv_lhs => rw [show a = (a - 1) + 1 by ring]
    rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
  rw [split, ← mul_assoc, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem hasDerivAt_powerProfile {ρ : ℝ → H} (hρ : ContDiff ℝ ∞ ρ) {N i : ℕ} (hi : i < N)
    (flat : ∀ i ≤ N, iteratedDeriv i ρ 0 = 0) (β : ℝ)
    (e : 1 < β + ((N:ℝ) + 1 - i) / 2) (t : ℝ) :
    HasDerivAt (powerProfile ρ β i)
      (β • powerProfile ρ (β - 1) i t + (1/2 : ℝ) • powerProfile ρ (β - 1/2) (i + 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have z : powerProfile ρ β i =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (0:ℝ) from ht)] with s hs
      exact ite_eq_right (not_lt.2 (le_of_lt (show s < 0 from hs)))
    have h0 (γ : ℝ) (k : ℕ) : powerProfile ρ γ k t = 0 := ite_eq_right (not_lt.2 ht.le)
    rw [h0, h0, smul_zero, smul_zero, add_zero]
    exact (hasDerivAt_const t (0:H)).congr_of_eventuallyEq z
  · rw [powerProfile_zero, powerProfile_zero, smul_zero, smul_zero, add_zero]
    exact hasDerivAt_powerProfile_zero hρ hi.le flat β e
  · have z : powerProfile ρ β i =ᶠ[𝓝 t] fun s => s ^ β • iteratedDeriv i ρ (Real.sqrt s) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0:ℝ) from ht)] with s hs
      exact ite_eq_left (show 0 < s from hs)
    have h1 := Real.hasDerivAt_rpow_const (x := t) (p := β) (Or.inl ht.ne')
    have h2 : HasDerivAt (iteratedDeriv i ρ) (iteratedDeriv (i + 1) ρ (Real.sqrt t))
        (Real.sqrt t) := by
      rw [iteratedDeriv_succ]
      exact (hρ.differentiable_iteratedDeriv i (by exact_mod_cast WithTop.coe_lt_top _)
        _).hasDerivAt
    have h3 := h1.smul (h2.scomp t (Real.hasDerivAt_sqrt ht.ne'))
    refine (h3.congr_of_eventuallyEq z).congr_deriv ?_
    have half : t ^ (β - 1/2) = t ^ β * (1 / Real.sqrt t) := by
      rw [Real.rpow_sub ht, ← Real.sqrt_eq_rpow, mul_one_div]
    simp only [powerProfile, ite_eq_left ht, smul_smul, Function.comp_def, half]
    rw [add_comm]
    congr 2
    ring

theorem contDiff_powerProfile {ρ : ℝ → H} (hρ : ContDiff ℝ ∞ ρ) {N : ℕ}
    (flat : ∀ i ≤ N, iteratedDeriv i ρ 0 = 0) :
    ∀ (k : ℕ) (β : ℝ) (i : ℕ), i + k ≤ N → (k:ℝ) < β + ((N:ℝ) + 1 - i) / 2 →
      ContDiff ℝ k (powerProfile ρ β i) := by
  intro k
  induction k with
  | zero =>
    intro β i hi e
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have z : powerProfile ρ β i =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (0:ℝ) from ht)] with s hs
        exact ite_eq_right (not_lt.2 (le_of_lt (show s < 0 from hs)))
      exact continuousAt_const.congr z.symm
    · obtain ⟨C, hC, bound⟩ := powerProfile_bound hρ (show i ≤ N by omega) flat β
      rw [Nat.cast_zero] at e
      rw [ContinuousAt, powerProfile_zero]
      have h : Tendsto (fun s : ℝ => C * |s| ^ (β + ((N:ℝ) + 1 - i) / 2)) (𝓝 0) (𝓝 0) := by
        have hc : Continuous fun s : ℝ => |s| ^ (β + ((N:ℝ) + 1 - i) / 2) :=
          continuous_abs.rpow_const fun _ => Or.inr e.le
        simpa [Real.zero_rpow e.ne'] using (hc.tendsto 0).const_mul C
      refine squeeze_zero_norm' ?_ h
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
      exact bound s hs.le
    · have z : powerProfile ρ β i =ᶠ[𝓝 t] fun s => s ^ β • iteratedDeriv i ρ (Real.sqrt s) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0:ℝ) from ht)] with s hs
        exact ite_eq_left (show 0 < s from hs)
      refine ContinuousAt.congr ?_ z.symm
      exact (Real.continuousAt_rpow_const _ _ (Or.inl ht.ne')).smul
        ((hρ.continuous_iteratedDeriv i (by exact_mod_cast le_top)).continuousAt.comp
          Real.continuous_sqrt.continuousAt)
  | succ k ih =>
    intro β i hi e
    push_cast at e
    have e1 : 1 < β + ((N:ℝ) + 1 - i) / 2 := by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have hd := hasDerivAt_powerProfile hρ (show i < N by omega) flat β e1
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by exact_mod_cast WithTop.coe_ne_top)
    · rw [funext fun t => (hd t).deriv]
      refine ((ih (β - 1) i (by omega) (by linarith)).const_smul β).add
        ((ih (β - 1/2) (i + 1) (by omega) ?_).const_smul (1/2 : ℝ))
      push_cast
      linarith

end Flat

/-! ## The angular coefficient of a test function -/

section Coefficient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] InnerProductSpace.complexToReal

theorem integrable_sphere {E : Type*} [NormedAddCommGroup E] {f : sphere (0 : Phys) 1 → E}
    (hf : Continuous f) : Integrable f sphMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompleteSpace H] in
theorem iteratedDeriv_line {g : Phys → H} (hg : ContDiff ℝ ∞ g) (v : Phys) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun s : ℝ => g (s • v)) t = iteratedFDeriv ℝ m g (t • v) (fun _ => v) := by
  let L : ℝ →L[ℝ] Phys := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h := L.iteratedFDeriv_comp_right hg t (i := m) (by exact_mod_cast le_top)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m (g ∘ L) t (fun _ => 1) = _
  rw [h]
  simp [L]

variable (k : SphIdx) {g : Phys → H}

/-- The `m`-th radial derivative of the angular coefficient. -/
def coeffDeriv (g : Phys → H) (m : ℕ) (r : ℝ) : H :=
  ∫ u : sphere (0 : Phys) 1, Yk k u • iteratedFDeriv ℝ m g (r • (u : Phys)) (fun _ => (u : Phys))
    ∂sphMeasure

omit [CompleteSpace H] in
theorem coeffDeriv_zero (g : Phys → H) : coeffDeriv k g 0 = angCoeff k g := by
  funext r
  simp [coeffDeriv, angCoeff]

omit [CompleteSpace H] in
theorem continuous_coeffIntegrand (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    Continuous fun p : ℝ × sphere (0 : Phys) 1 =>
      iteratedFDeriv ℝ m g (p.1 • (p.2 : Phys)) (fun _ => (p.2 : Phys)) := by
  have h1 : Continuous fun p : ℝ × sphere (0 : Phys) 1 =>
      iteratedFDeriv ℝ m g (p.1 • (p.2 : Phys)) :=
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
      (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
  exact continuous_eval.comp (h1.prodMk (continuous_pi fun _ =>
    continuous_subtype_val.comp continuous_snd))

omit [CompleteSpace H] in
theorem hasDerivAt_coeffDeriv (hg : Test g) (m : ℕ) (r : ℝ) :
    HasDerivAt (coeffDeriv k g m) (coeffDeriv k g (m + 1) r) r := by
  obtain ⟨C, hC⟩ := (hg.compact.iteratedFDeriv (𝕜 := ℝ) (m + 1)).exists_bound_of_continuous
    (hg.smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  obtain ⟨B, hB⟩ := exists_bound_Yk k
  have line (u : sphere (0 : Phys) 1) (s : ℝ) :
      HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ m g (t • (u : Phys)) (fun _ => (u : Phys)))
        (iteratedFDeriv ℝ (m + 1) g (s • (u : Phys)) (fun _ => (u : Phys))) s := by
    have smooth : ContDiff ℝ ∞ fun t : ℝ => g (t • (u : Phys)) :=
      hg.smooth.comp (contDiff_id.smul contDiff_const)
    have d := (smooth.differentiable_iteratedDeriv m
      (by exact_mod_cast WithTop.coe_lt_top _) s).hasDerivAt
    rw [← iteratedDeriv_succ, iteratedDeriv_line hg.smooth] at d
    exact d.congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (iteratedDeriv_line hg.smooth (u : Phys) m t).symm)
  have cont (j : ℕ) (s : ℝ) : Continuous fun u : sphere (0 : Phys) 1 =>
      Yk k u • iteratedFDeriv ℝ j g (s • (u : Phys)) (fun _ => (u : Phys)) :=
    (continuous_Yk_sphere k).smul
      ((continuous_coeffIntegrand hg.smooth j).comp (Continuous.prodMk_right s))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sphMeasure) (x₀ := r)
    (F := fun s u => Yk k u • iteratedFDeriv ℝ m g (s • (u : Phys)) (fun _ => (u : Phys)))
    (F' := fun s u => Yk k u • iteratedFDeriv ℝ (m + 1) g (s • (u : Phys)) (fun _ => (u : Phys)))
    (bound := fun _ => B * C) (s := univ) univ_mem
    (Eventually.of_forall fun s => (cont m s).aestronglyMeasurable)
    (integrable_sphere (cont m r)) (cont (m + 1) r).aestronglyMeasurable
    (ae_of_all _ fun u s _ => ?_) (integrable_sphere continuous_const)
    (ae_of_all _ fun u s _ => (line u s).const_smul (Yk k u))).2
  have op := (iteratedFDeriv ℝ (m + 1) g (s • (u : Phys))).le_opNorm (fun _ => (u : Phys))
  simp only [norm_eq_of_mem_sphere u, Finset.prod_const_one, mul_one] at op
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hB u) (op.trans (hC _)) (norm_nonneg _) ((abs_nonneg _).trans (hB u))

omit [CompleteSpace H] in
theorem iteratedDeriv_angCoeff (hg : Test g) (m : ℕ) :
    iteratedDeriv m (angCoeff k g) = coeffDeriv k g m := by
  induction m with
  | zero => rw [iteratedDeriv_zero, coeffDeriv_zero]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun r => (hasDerivAt_coeffDeriv k hg m r).deriv

omit [CompleteSpace H] in
theorem contDiff_angCoeff (hg : Test g) : ContDiff ℝ ∞ (angCoeff k g) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
  rw [iteratedDeriv_angCoeff k hg]
  exact fun r => (hasDerivAt_coeffDeriv k hg m r).differentiableAt

omit [CompleteSpace H] in
theorem angCoeff_eq_zero_of_far {R : ℝ} (far : ∀ x : Phys, R < ‖x‖ → g x = 0) {r : ℝ}
    (hr : R < |r|) : angCoeff k g r = 0 := by
  refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
  have : g (r • (u : Phys)) = 0 := far _ (by
    rwa [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_eq_abs])
  simp [this]

theorem measurePreserving_antipode :
    MeasurePreserving (fun u : sphere (0 : Phys) 1 => -u) sphMeasure sphMeasure := by
  refine ⟨continuous_neg.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply continuous_neg.measurable hs,
    Measure.toSphere_apply' _ (continuous_neg.measurable hs),
    Measure.toSphere_apply' _ hs]
  have e : Ioo (0:ℝ) 1 • (((↑) : sphere (0 : Phys) 1 → Phys) '' ((fun u => -u) ⁻¹' s)) =
      -(Ioo (0:ℝ) 1 • (((↑) : sphere (0 : Phys) 1 → Phys) '' s)) := by
    have i : ((↑) : sphere (0 : Phys) 1 → Phys) '' ((fun u => -u) ⁻¹' s) =
        -(((↑) : sphere (0 : Phys) 1 → Phys) '' s) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_neg]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨-u, hu, rfl⟩
      · rintro ⟨u, hu, h⟩
        refine ⟨-u, by simpa using hu, ?_⟩
        rw [coe_neg_sphere, h, neg_neg]
    rw [i, Set.smul_neg]
  rw [e, Measure.measure_neg]

omit [CompleteSpace H] in
theorem angCoeff_neg (g : Phys → H) (r : ℝ) :
    angCoeff k g (-r) = (-1:ℝ) ^ k.1 • angCoeff k g r := by
  have h := measurePreserving_antipode.integral_comp
    (Homeomorph.neg (sphere (0 : Phys) 1)).measurableEmbedding
    (fun u : sphere (0 : Phys) 1 => Yk k u • g ((-r) • (u : Phys)))
  unfold angCoeff
  rw [← h, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have y : Yk k (-(u : Phys)) = (-1:ℝ) ^ k.1 * Yk k (u : Phys) := by
    rw [← neg_one_smul ℝ (u : Phys)]
    exact sphHarm_smul _ _ _ _
  simp only [coe_neg_sphere, neg_smul_neg, y, smul_smul]

theorem Yk_degree_zero : ∃ c : ℝ, c ≠ 0 ∧ ∀ x : Phys, Yk ⟨0, 0⟩ x = c := by
  have const (x : Phys) : Yk ⟨0, 0⟩ x = Yk ⟨0, 0⟩ 0 := by
    have h := sphHarm_smul 0 0 0 x
    rw [zero_smul, pow_zero, one_mul] at h
    exact h.symm
  refine ⟨Yk ⟨0, 0⟩ 0, fun h => ?_, const⟩
  have i := integral_Yk_mul ⟨0, 0⟩ ⟨0, 0⟩
  simp [const, h] at i

/-- A spherical harmonic is orthogonal to the monomials of lower degree. -/
theorem integral_Yk_monomial {m : ℕ} (hm : m < k.1) (σ : Fin m → Fin 3) :
    ∫ u : sphere (0 : Phys) 1, Yk k u * ∏ j, (u : Phys) (σ j) ∂sphMeasure = 0 := by
  let P : Poly3 := ∏ j, X (σ j)
  have hP : P.totalDegree ≤ m := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simp [totalDegree_X]
  have h := integral_Yk_polynomial_Yk (p := m) (d := 0) P hP k 0 (by simpa using hm)
  obtain ⟨c, hc, const⟩ := Yk_degree_zero
  have e : (fun u : sphere (0 : Phys) 1 => Yk k u * peval P u * Yk ⟨0, 0⟩ u) =
      fun u : sphere (0 : Phys) 1 => (Yk k u * ∏ j, (u : Phys) (σ j)) * c := by
    funext u
    rw [const]
    congr 2
    simp [P, peval, map_prod]
  rw [e, integral_mul_const] at h
  exact (mul_eq_zero.1 h).resolve_right hc

theorem coeffDeriv_origin_low {m : ℕ} (hm : m < k.1) :
    coeffDeriv k g m 0 = 0 := by
  set T := iteratedFDeriv ℝ m g 0 with hT
  have expand (u : Phys) : T (fun _ => u) = ∑ σ : Fin m → Fin 3,
      (∏ j, u (σ j)) • T (fun j => EuclideanSpace.single (σ j) (1:ℝ)) := by
    have hu : u = ∑ i : Fin 3, u i • EuclideanSpace.single i (1:ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u]
      simp
    conv_lhs => rw [show (fun _ : Fin m => u) =
      fun _ => ∑ i : Fin 3, u i • EuclideanSpace.single i (1:ℝ) from funext fun _ => hu]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun σ _ => T.map_smul_univ _ _
  unfold coeffDeriv
  simp only [zero_smul, ← hT, expand, Finset.smul_sum, smul_smul]
  have c (σ : Fin m → Fin 3) : Continuous fun u : sphere (0 : Phys) 1 =>
      Yk k u * ∏ j, (u : Phys) (σ j) :=
    (continuous_Yk_sphere k).mul (continuous_finsetProd _ fun j _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (σ j)).continuous.comp continuous_subtype_val)
  rw [integral_finsetSum _ fun σ _ => integrable_sphere (by exact (c σ).smul continuous_const)]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [integral_smul_const, integral_Yk_monomial k hm, zero_smul]

/-- The Taylor coefficients of the angular coefficient vanish below the degree and in the other
parity. -/
theorem iteratedDeriv_angCoeff_eq_zero (hg : Test g) {m : ℕ}
    (hm : m < k.1 ∨ (-1:ℝ) ^ m ≠ (-1:ℝ) ^ k.1) : iteratedDeriv m (angCoeff k g) 0 = 0 := by
  rcases hm with hm | hm
  · rw [iteratedDeriv_angCoeff k hg]
    exact coeffDeriv_origin_low k hm
  · have h := iteratedDeriv_comp_neg m (angCoeff k g) 0
    have e : (fun x => angCoeff k g (-x)) = fun x => (-1:ℝ) ^ k.1 • angCoeff k g x :=
      funext fun x => angCoeff_neg k g x
    rw [e, neg_zero] at h
    have s := iteratedDeriv_const_smul_field (n := m) (x := (0:ℝ)) ((-1:ℝ) ^ k.1) (angCoeff k g)
    rw [show (((-1:ℝ) ^ k.1) • angCoeff k g) = fun x => (-1:ℝ) ^ k.1 • angCoeff k g x from rfl,
      h] at s
    have z : ((-1:ℝ) ^ m - (-1:ℝ) ^ k.1) • iteratedDeriv m (angCoeff k g) 0 = 0 := by
      rw [sub_smul, s, sub_self]
    exact (smul_eq_zero.1 z).resolve_left (sub_ne_zero.2 hm)

end Coefficient

end ThermalCrystals.Ground.RadialLift
