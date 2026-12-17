import ThermalCrystals.Ground.FrequencyDerivativeMoment
import ThermalCrystals.Ground.MomentumBalance
import ThermalCrystals.Ground.ReceiverDipole
import ThermalCrystals.Ground.FrequencyEnergy

/-!
# S1a.7d: the lower bound on the derivative of the Gaussian frequency

Throughout `S = Λ.supercell l hl`, `k_r = gaussKernel r`, `c` a physical centre, `x` the chart
coordinate, `z = greenProjection S (c + x)`, `n`, `T`, `S`, `τ_ij`, `g` the column density, tag
kinetic density, stress density, stress tensor and force density at `z`, `t = (a/24)⁻¹`,
`χ(x) = χ₀(t x)` with a chart cutoff `χ₀` of radius `1`, and `ω = k_r χ` the chart weight.

* §1 Calculus of the weights.
* §2 The split (`GroundCell.freqLower_split`). The moment part of `𝔉(r)`
  (`GroundCell.frequency_derivative_split`) is `∫ (|x|²/r² - 1) k_r (T/2 + S)`
  (`GroundCell.freqLower_moment`), and `R₂ = ∫ k_r ∑ x_i x_j τ_ij`. (MB) against the test field
  `φ = ω x` (`momentum_balance`) and a pointwise identity give
  `𝔉 = 2 ∫ ω S + ∫ ω x·g + (∫ ψ (T/2 + S) - ∫ ∑ w_ij τ_ij)` with
  `ψ = (u - 1) k_r (1 - χ) + k_r (x·∇χ)` (`freqLower_psi`) and
  `w_ij = x_i ((x_j/r²) k_r (1 - χ) + k_r ∂_jχ)` (`freqLower_w`), `u = |x|²/r²`. Both weights
  vanish on `B_{a/48}`.
* §3 The far part (`freqLower_far`): `freqTail_far_stress` for `ψ` and `freqTail_far` for the
  tensor term, at `ρ = a/48`, `m = k = 2`, give `|∫ ψ (T/2 + S)| + |∫ ∑ w τ| ≤
  C e^{-(a/48)²/(4r²)} (q + cellKinetic)` for `0 < r ≤ a`.
* §4 The near part (`GroundCell.freqLower_near`): (R′) pointwise and Prop X with `ρ = a/4`,
  `R = a/24` give `∫ ω S + ∫ ω x·g ≥ -K ∫ ω C`.
* §5 `frequency_derivative_lower`, S1a.7d (1) and (2), with the explicit rate
  `e^{-(a/48)²/(4r²)}`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

/-! ## 1. Calculus of the weights -/

/-- The radial weight `ψ = (|x|²/r² - 1) k_r (1 - χ) + k_r (x·∇χ)` of the far part, with
`χ(x) = χ₀(t x)`, `t = (a/24)⁻¹`; `x·∇χ(x) = Dχ₀(t x)(t x)`. -/
def freqLower_psi (χ₀ : Phys → ℝ) (a r : ℝ) (x : Phys) : ℝ :=
  (‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) +
    gaussKernel r x * fderiv ℝ χ₀ ((a / 24)⁻¹ • x) ((a / 24)⁻¹ • x)

/-- The tensor weight `w_ij = x_i ((x_j/r²) k_r (1 - χ) + k_r ∂_jχ)` of the far part, with
`χ(x) = χ₀(t x)`, `t = (a/24)⁻¹`. -/
def freqLower_w (χ₀ : Phys → ℝ) (a r : ℝ) (x : Phys) (i j : Fin 3) : ℝ :=
  x i * (x j / r ^ 2 * gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) +
    gaussKernel r x * ((a / 24)⁻¹ * fderiv ℝ χ₀ ((a / 24)⁻¹ • x) (EuclideanSpace.single j 1)))

/-- The derivative of a product, bounded from bounds of the factors and of their derivatives. -/
private theorem freqLower_abs_fderiv_mul_le {f g : Phys → ℝ} {x v : Phys}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) {F G F' G' : ℝ}
    (h1 : |f x| ≤ F) (h2 : |g x| ≤ G) (h3 : |fderiv ℝ f x v| ≤ F') (h4 : |fderiv ℝ g x v| ≤ G') :
    |fderiv ℝ (fun y => f y * g y) x v| ≤ F * G' + G * F' := by
  rw [fderiv_fun_mul hf hg, _root_.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2))

/-- The derivative of a sum, bounded from bounds of the derivatives of the summands. -/
private theorem freqLower_abs_fderiv_add_le {f g : Phys → ℝ} {x v : Phys}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) {F' G' : ℝ}
    (h3 : |fderiv ℝ f x v| ≤ F') (h4 : |fderiv ℝ g x v| ≤ G') :
    |fderiv ℝ (fun y => f y + g y) x v| ≤ F' + G' := by
  rw [fderiv_fun_add hf hg, _root_.add_apply]
  exact (abs_add_le _ _).trans (add_le_add h3 h4)

/-- `|⟪e_i, x⟫| ≤ ‖x‖` for the coordinate vectors. -/
private theorem freqLower_abs_inner_single_le (i : Fin 3) (x : Phys) :
    |⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ| ≤ ‖x‖ := by
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [PiLp.norm_single, norm_one, one_mul]

/-- `|x_i| ≤ ‖x‖`. -/
private theorem freqLower_abs_coord_le (i : Fin 3) (x : Phys) : |x i| ≤ ‖x‖ := by
  have h := freqLower_abs_inner_single_le i x
  rwa [EuclideanSpace.inner_single_left, map_one, one_mul] at h

/-- The coordinate derivatives of the Gaussian: `|∂_i k_r| ≤ (‖x‖/r²) k_r`. -/
private theorem freqLower_abs_fderiv_gauss_le {r : ℝ} (hr : 0 < r) (i : Fin 3) (x : Phys) :
    |fderiv ℝ (gaussKernel r) x (EuclideanSpace.single i 1)| ≤ ‖x‖ / r ^ 2 * gaussKernel r x := by
  have hk := gaussKernel_pos r x
  have hr2 : 0 < r ^ 2 := by positivity
  rw [freqTail_fderiv_gaussKernel, gaussGrad, abs_mul, abs_neg, abs_div, abs_of_pos hr2,
    abs_of_pos hk]
  gcongr
  exact freqLower_abs_inner_single_le i x

/-- The coordinate derivatives of `|x|²/r² - 1`: `|∂_i| ≤ 2 ‖x‖/r²`. -/
private theorem freqLower_abs_fderiv_quad_le (r : ℝ) (i : Fin 3) (x : Phys) :
    |fderiv ℝ (fun y : Phys => ‖y‖ ^ 2 / r ^ 2 - 1) x (EuclideanSpace.single i 1)| ≤
      2 * (‖x‖ / r ^ 2) := by
  have h : HasFDerivAt (fun y : Phys => ‖y‖ ^ 2 / r ^ 2 - 1)
      ((1 / r ^ 2) • (2 • innerSL ℝ x)) x := by
    have h1 := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / r ^ 2)).sub_const 1
    have hfun : (fun y : Phys => ‖y‖ ^ 2 / r ^ 2 - 1) = fun y => 1 / r ^ 2 * ‖y‖ ^ 2 - 1 :=
      funext fun y => by ring
    rw [hfun]
    exact h1
  rw [h.fderiv, _root_.smul_apply, _root_.smul_apply,
    innerSL_apply_apply, smul_eq_mul, two_smul, abs_mul]
  have h2 := freqLower_abs_inner_single_le i x
  rw [real_inner_comm] at h2
  have hr2 : 0 ≤ 1 / r ^ 2 := by positivity
  rw [abs_of_nonneg hr2]
  calc 1 / r ^ 2 * |⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ + ⟪x, EuclideanSpace.single i 1⟫_ℝ|
      ≤ 1 / r ^ 2 * (‖x‖ + ‖x‖) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h2 h2)
    _ = 2 * (‖x‖ / r ^ 2) := by ring

/-- The coordinate derivatives of a rescaled function: `|∂_i [f(t x)]| ≤ t B` when
`|Df(y)(e_i)| ≤ B` everywhere and `t ≥ 0`. -/
private theorem freqLower_abs_fderiv_scaled_le {f : Phys → ℝ} (hf : Differentiable ℝ f)
    {t B : ℝ} (ht : 0 ≤ t) (hB : ∀ y (i : Fin 3), |fderiv ℝ f y (EuclideanSpace.single i 1)| ≤ B)
    (i : Fin 3) (x : Phys) :
    |fderiv ℝ (fun y => f (t • y)) x (EuclideanSpace.single i 1)| ≤ t * B := by
  rw [freqTail_fderiv_scaled hf, abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hB _ i) ht

/-- Bounds of a chart cutoff of radius `1` and of its radial derivative `h₀(y) = Dχ₀(y)(y)`:
`|∂_iχ₀| ≤ B`, `|h₀| ≤ H`, `|∂_i h₀| ≤ H`; `h₀` is smooth; `Dχ₀ = 0` on the open ball
`B_{1/2}`. -/
theorem freqLower_cutoff_bounds {χ₀ : Phys → ℝ} (hχ₀ : ChartCutoff 1 χ₀) :
    ∃ B ≥ (0 : ℝ), ∃ H ≥ (0 : ℝ),
      (∀ y (i : Fin 3), |fderiv ℝ χ₀ y (EuclideanSpace.single i 1)| ≤ B) ∧
      ContDiff ℝ ∞ (fun y => fderiv ℝ χ₀ y y) ∧
      (∀ y, |fderiv ℝ χ₀ y y| ≤ H) ∧
      (∀ y (i : Fin 3), |fderiv ℝ (fun y => fderiv ℝ χ₀ y y) y (EuclideanSpace.single i 1)| ≤ H) ∧
      (∀ y, ‖y‖ < 1 / 2 → fderiv ℝ χ₀ y = 0) := by
  obtain ⟨B, hB0, hB⟩ := hχ₀.freqTail_exists_fderiv_bound
  have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ χ₀ y y) :=
    (hχ₀.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hc : HasCompactSupport (fun y => fderiv ℝ χ₀ y y) := by
    refine (hχ₀.freqTail_hasCompactSupport.fderiv ℝ).mono' fun y hy => subset_tsupport _ ?_
    intro h0
    apply hy
    change fderiv ℝ χ₀ y y = 0
    rw [show fderiv ℝ χ₀ y = 0 from h0, _root_.zero_apply]
  obtain ⟨H1, hH1⟩ := hs.continuous.bounded_above_of_compact_support hc
  obtain ⟨H2, hH2⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv ℝ)
  have hunit : ∀ (L : Phys →L[ℝ] ℝ) (i : Fin 3) (K : ℝ), ‖L‖ ≤ K →
      |L (EuclideanSpace.single i 1)| ≤ K := fun L i K hL => by
    rw [← Real.norm_eq_abs]
    refine (L.le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hL
  refine ⟨B, hB0, max (max H1 H2) 0, le_max_right _ _, fun y i => hunit _ i _ (hB y), hs,
    fun y => ?_, fun y i => hunit _ i _ ((hH2 y).trans ((le_max_right _ _).trans
      (le_max_left _ _))), fun y hy => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hH1 y).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact freqTail_fderiv_eq_zero_of_ball (ρ := 1 / 2) (b := 1)
      (fun z hz => hχ₀.one z (by linarith)) hy

/-- Polynomial factors against the far majorant `(1 + |x|²)² r⁻⁴ k_r`, for `0 < r ≤ a`. -/
private theorem freqLower_majorant {a r : ℝ} (hr : 0 < r) (hra : r ≤ a) (x : Phys) :
    gaussKernel r x ≤ a ^ 4 * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) ∧
    ‖x‖ / r ^ 2 * gaussKernel r x ≤ a ^ 2 * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) ∧
    ‖x‖ ^ 2 / r ^ 2 * gaussKernel r x ≤
      a ^ 2 * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) ∧
    ‖x‖ ^ 2 / r ^ 2 * (‖x‖ / r ^ 2 * gaussKernel r x) ≤
      (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x ∧
    ‖x‖ * gaussKernel r x ≤ a ^ 4 * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) := by
  have hk := (gaussKernel_pos r x).le
  set s := ‖x‖ with hs
  have hs0 : 0 ≤ s := norm_nonneg _
  set P := (1 + s ^ 2) ^ 2 with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith [sq_nonneg s]
  have hPs : s ≤ P := by rw [hP]; nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  have hPs2 : s ^ 2 ≤ P := by rw [hP]; nlinarith [sq_nonneg s]
  have hPs3 : s ^ 3 ≤ P := by rw [hP]; nlinarith [sq_nonneg (s ^ 2 - s), sq_nonneg s, sq_nonneg (s - 1)]
  have hr2 : 0 < r ^ 2 := by positivity
  have hra2 : r ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hr.le hra 2
  have h44 : r ^ (2 * 2) = r ^ 2 * r ^ 2 := by ring
  have hr4 : 0 < r ^ (2 * 2) := by positivity
  have hra4 : r ^ (2 * 2) ≤ a ^ 4 := by
    rw [h44, show a ^ 4 = a ^ 2 * a ^ 2 by ring]
    exact mul_le_mul hra2 hra2 hr2.le (by positivity)
  have key : ∀ {α β : ℝ}, α * r ^ (2 * 2) ≤ β * P → α * gaussKernel r x ≤
      β * (P / r ^ (2 * 2) * gaussKernel r x) := fun {α β} h => by
    have : α ≤ β * P / r ^ (2 * 2) := by rw [le_div_iff₀ hr4]; exact h
    calc α * gaussKernel r x ≤ β * P / r ^ (2 * 2) * gaussKernel r x :=
          mul_le_mul_of_nonneg_right this hk
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := key (α := 1) (β := a ^ 4) (by nlinarith)
    simpa using this
  · have := key (α := s / r ^ 2) (β := a ^ 2) (by
      rw [h44, div_mul_eq_mul_div, div_le_iff₀ hr2]
      nlinarith [mul_le_mul hPs hra2 hr2.le (by positivity : (0 : ℝ) ≤ P)])
    simpa [mul_assoc] using this
  · have := key (α := s ^ 2 / r ^ 2) (β := a ^ 2) (by
      rw [h44, div_mul_eq_mul_div, div_le_iff₀ hr2]
      nlinarith [mul_le_mul hPs2 hra2 hr2.le (by positivity : (0 : ℝ) ≤ P)])
    simpa [mul_assoc] using this
  · have := key (α := s ^ 2 / r ^ 2 * (s / r ^ 2)) (β := 1) (by
      rw [h44]
      have e : s ^ 2 / r ^ 2 * (s / r ^ 2) * (r ^ 2 * r ^ 2) = s ^ 3 := by
        field_simp
      rw [e]
      linarith)
    simpa [mul_assoc] using this
  · have := key (α := s) (β := a ^ 4) (by nlinarith [mul_le_mul hPs hra4 hr4.le (by positivity : (0 : ℝ) ≤ P)])
    simpa using this

/-! ## 2. The split of `𝔉` by (MB) -/

/-- The algebraic identity behind the split, in free variables: `k = k_r(x)`, `X = χ(x)`,
`n2 = |x|²`, `D_j = Dχ₀(t x)(e_j)`, `Dtt = Dχ₀(t x)(t x)`, `τ_ij` the stress tensor, `R` the
radial quadratic form `∑ x_i x_j τ_ij`, and `fd i j = ∂_j φ_i` for `φ = k χ x`. -/
private theorem freqLower_alg {r t k X n2 Tz Sz Dtt R : ℝ} {x D : Fin 3 → ℝ}
    {τ fd : Fin 3 → Fin 3 → ℝ} (hr : r ≠ 0) (hn : n2 = ∑ i, x i ^ 2) (hT : Tz = ∑ i, τ i i)
    (hD : Dtt = t * ∑ i, x i * D i) (hR : R = ∑ i, ∑ j, x i * x j * τ i j)
    (hfd : ∀ i j, fd i j = k * X * (if i = j then 1 else 0) +
      (k * (t * D j) - X * (x j / r ^ 2 * k)) * x i) :
    (n2 / r ^ 2 - 1) * k * (Tz / 2 + Sz) - k * R / r ^ 2 - 2 * (k * X * Sz) +
        (∑ i, fd i i) * (Tz / 2 + Sz) - ∑ i, ∑ j, fd i j * τ i j =
      ((n2 / r ^ 2 - 1) * k * (1 - X) + k * Dtt) * (Tz / 2 + Sz) -
        ∑ i, ∑ j, x i * (x j / r ^ 2 * k * (1 - X) + k * (t * D j)) * τ i j := by
  subst hn hT hD hR
  simp only [hfd, Fin.sum_univ_three, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  field_simp
  ring


/-- The derivative of the chart weight `ω = k_r χ₀(t ·)`. -/
private theorem freqLower_fderiv_weight {χ₀ : Phys → ℝ} (hχd : Differentiable ℝ χ₀) (t r : ℝ)
    (x v : Phys) :
    fderiv ℝ (fun y => gaussKernel r y * χ₀ (t • y)) x v =
      gaussKernel r x * (t * fderiv ℝ χ₀ (t • x) v) + χ₀ (t • x) * gaussGrad v r x := by
  have hk : DifferentiableAt ℝ (gaussKernel r) x :=
    (freqTail_contDiff_gaussKernel r).differentiable (by simp) x
  have hs : DifferentiableAt ℝ (fun y => χ₀ (t • y)) x :=
    (hχd.comp (differentiable_id.const_smul t)) x
  rw [fderiv_fun_mul hk hs, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul,
    smul_eq_mul, freqTail_fderiv_scaled hχd, freqTail_fderiv_gaussKernel]

/-- The coordinate derivatives of the test field `φ = ω x`, `ω = k_r χ₀(t ·)`:
`∂_j φ_i = ω δ_ij + (∂_j ω) x_i`, `∂_j ω = k_r t ∂_jχ₀(t x) - χ₀(t x) (x_j/r²) k_r`. -/
private theorem freqLower_fderiv_field {χ₀ : Phys → ℝ} (hχd : Differentiable ℝ χ₀) (t r : ℝ)
    (x : Phys) (i j : Fin 3) :
    fderiv ℝ (fun y => (gaussKernel r y * χ₀ (t • y)) • y) x (EuclideanSpace.single j 1) i =
      gaussKernel r x * χ₀ (t • x) * (if i = j then 1 else 0) +
        (gaussKernel r x * (t * fderiv ℝ χ₀ (t • x) (EuclideanSpace.single j 1)) -
          χ₀ (t • x) * (x j / r ^ 2 * gaussKernel r x)) * x i := by
  have hω : DifferentiableAt ℝ (fun y => gaussKernel r y * χ₀ (t • y)) x :=
    ((freqTail_contDiff_gaussKernel r).differentiable (by simp) x).mul
      ((hχd.comp (differentiable_id.const_smul t)) x)
  have h := hω.hasFDerivAt.smul (hasFDerivAt_id x)
  have hfun : (fun y => (gaussKernel r y * χ₀ (t • y)) • y) =
      (fun y => gaussKernel r y * χ₀ (t • y)) • (id : Phys → Phys) := rfl
  rw [hfun, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, id, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  rw [freqLower_fderiv_weight hχd, gaussGrad, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

/-- A linear form in coordinates: `L x = ∑ᵢ xᵢ L(eᵢ)`. -/
private theorem freqLower_clm_coord (L : Phys →L[ℝ] ℝ) (x : Phys) :
    L x = ∑ i, x i * L (EuclideanSpace.single i 1) := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
  conv_lhs => rw [← h]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The trace of the stress tensor is the tag kinetic density: `∑ᵢ τᵢᵢ = T`. -/
private theorem freqLower_trace_tensor {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (z : Cell) :
    E.rellichKinetic z = ∑ i, E.rellichTensor i i z := by
  unfold GroundCell.rellichKinetic GroundCell.rellichTensor
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The split of `𝔉` by (MB).** For `a > 0`, `r > 0`, the chart weight
`ω = k_r χ₀(x/(a/24))` and the far weights `ψ = freqLower_psi`, `w = freqLower_w` (whose
integrands are assumed integrable; `freqLower_far` proves it),
`(9 M - 8 μ₂/r² + μ₄/r⁴)/(4 r²) - R₂/r² = 2 ∫ ω S + ∫ ω x·g + (∫ ψ (T/2 + S) - ∫ ∑ w_ij τ_ij)`.
Proof: `GroundCell.freqLower_moment`, (MB) against `φ = ω x` (`momentum_balance`) and a pointwise
identity. -/
theorem freqLower_split (E : GroundCell M l hl) (c : Phys) {χ₀ : Phys → ℝ}
    (hχ₀ : ChartCutoff 1 χ₀) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hψ : Integrable (fun x => freqLower_psi χ₀ a r x *
      (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))))
    (hw : Integrable (fun x => ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
      E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)))) :
    (9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
        + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) - E.gaussRadialEnergy c r / r ^ 2 =
      2 * (∫ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) +
        (∫ x, E.forceDensity ((gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x)
          (greenProjection (Λ.supercell l hl) (c + x))) +
        ((∫ x, freqLower_psi χ₀ a r x *
            (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
              E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) -
          ∫ x, ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
            E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x))) := by
  have hχd : Differentiable ℝ χ₀ := hχ₀.smooth.differentiable (by simp)
  have ht0 : (a / 24)⁻¹ ≠ 0 := by positivity
  have hφs : ContDiff ℝ ∞ (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) :=
    ((freqTail_contDiff_gaussKernel r).mul (hχ₀.smooth.comp (contDiff_const_smul _))).smul
      contDiff_id
  have hωc : HasCompactSupport (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) :=
    (hχ₀.freqTail_hasCompactSupport.comp_smul ht0).mul_left
  have hφc : HasCompactSupport (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) :=
    hωc.smul_right (f' := id)
  have hMB := momentum_balance E c _ hφs hφc
  dsimp only at hMB
  obtain ⟨hWi, hW⟩ := E.freqLower_moment c hr
  have hRi := E.integrable_gaussRadialEnergy c hr
  have hDi := E.momentumBalance_integrable_divTest c hφs hφc
  have hτi := E.momentumBalance_integrable_tensorTest c hφs hφc
  have hSi : Integrable (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) := by
    have h := integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one
      (φ := fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x))
      ((freqTail_contDiff_gaussKernel r).continuous.mul
        (hχ₀.smooth.continuous.comp (continuous_const_smul _)))
      (fun x => by
        have h0 := hχ₀.freqTail_nonneg ((a / 24)⁻¹ • x)
        have h1 := hχ₀.freqTail_le_one zero_le_one ((a / 24)⁻¹ • x)
        have hk := gaussKernel_pos r x
        rw [abs_of_nonneg (mul_nonneg hk.le h0), one_mul]
        exact mul_le_of_le_one_right hk.le h1)
      E.momentumBalance_integrable_stress
    simp only [freqTail_lift_eq] at h
    exact h
  have key : ∀ x : Phys,
      (‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) -
        gaussKernel r x * ‖∑ i : Fin 3, ((x i : ℝ) : ℂ) •
          (Λ.supercell l hl).lift (E.columnGrad i) (c + x)‖ ^ 2 / r ^ 2 -
        2 * (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) +
        (∑ i, fderiv ℝ (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) x
            (EuclideanSpace.single i (1 : ℝ)) i) *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) -
        ∑ i, ∑ j, fderiv ℝ (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) x
            (EuclideanSpace.single j (1 : ℝ)) i *
          E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)) =
      freqLower_psi χ₀ a r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) -
        ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
          E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)) := by
    intro x
    have hR : ‖∑ i : Fin 3, ((x i : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad i) (c + x)‖ ^ 2 =
        ∑ i, ∑ j, x i * x j *
          E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)) := by
      rw [E.norm_sq_radial_columnGrad c x]
      simp only [freqTail_lift_eq]
      rfl
    rw [hR]
    unfold freqLower_psi freqLower_w
    exact freqLower_alg (r := r) (t := (a / 24)⁻¹) (k := gaussKernel r x)
      (X := χ₀ ((a / 24)⁻¹ • x)) (x := fun i => x i)
      (D := fun j => fderiv ℝ χ₀ ((a / 24)⁻¹ • x) (EuclideanSpace.single j 1))
      (τ := fun i j => E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)))
      (fd := fun i j => fderiv ℝ (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) x
        (EuclideanSpace.single j (1 : ℝ)) i)
      hr.ne' (EuclideanSpace.real_norm_sq_eq x) (freqLower_trace_tensor E _)
      (by rw [map_smul, smul_eq_mul, freqLower_clm_coord])
      rfl (fun i j => freqLower_fderiv_field hχd _ r x i j)
  have hI := integral_congr_ae (μ := (volume : Measure Phys)) (ae_of_all _ key)
  have hA := (hWi.sub' (hRi.div_const (r ^ 2))).sub' (hSi.const_mul 2)
  have i1 := integral_sub (hA.add hDi) hτi
  simp only [Pi.add_apply] at i1
  have i2 := integral_add hA hDi
  have i3 := integral_sub (hWi.sub' (hRi.div_const (r ^ 2))) (hSi.const_mul 2)
  rw [integral_const_mul] at i3
  have i4 := integral_sub hWi (hRi.div_const (r ^ 2))
  rw [integral_div] at i4
  have i7 := integral_sub hψ hw
  have hR2 : E.gaussRadialEnergy c r = ∫ x : Phys, gaussKernel r x *
      ‖∑ i : Fin 3, ((x i : ℝ) : ℂ) • (Λ.supercell l hl).lift (E.columnGrad i) (c + x)‖ ^ 2 := rfl
  rw [hR2, hMB]
  linarith

end GroundCell

/-! ## 3. The far part -/

/-- On the ball `‖x‖ < a/48` the cutoff is `1` at `t x` and its derivative vanishes there,
`t = (a/24)⁻¹`. -/
private theorem freqLower_cutoff_inner {χ₀ : Phys → ℝ} (hχ₀ : ChartCutoff 1 χ₀) {a : ℝ}
    (ha : 0 < a) {x : Phys} (hx : ‖x‖ < a / 48) :
    χ₀ ((a / 24)⁻¹ • x) = 1 ∧ fderiv ℝ χ₀ ((a / 24)⁻¹ • x) = 0 := by
  have hn : ‖(a / 24)⁻¹ • x‖ < 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_div, div_mul_eq_mul_div,
      div_lt_iff₀ ha]
    linarith
  exact ⟨hχ₀.one _ (by linarith), freqTail_fderiv_eq_zero_of_ball (ρ := 1 / 2) (b := 1)
    (fun z hz => hχ₀.one z (by linarith)) hn⟩

/-- Smoothness, vanishing on `B_{a/48}` and the value and coordinate-derivative majorants
`A (1 + |x|²)² r⁻⁴ k_r` of the far weight `ψ = freqLower_psi`, for `0 < r ≤ a`. -/
private theorem freqLower_psi_bounds {χ₀ : Phys → ℝ} (hχ₀ : ChartCutoff 1 χ₀) {B H : ℝ}
    (hB0 : 0 ≤ B) (hH0 : 0 ≤ H)
    (hB : ∀ y (i : Fin 3), |fderiv ℝ χ₀ y (EuclideanSpace.single i 1)| ≤ B)
    (hhs : ContDiff ℝ ∞ (fun y => fderiv ℝ χ₀ y y)) (hh : ∀ y, |fderiv ℝ χ₀ y y| ≤ H)
    (hdh : ∀ y (i : Fin 3),
      |fderiv ℝ (fun y => fderiv ℝ χ₀ y y) y (EuclideanSpace.single i 1)| ≤ H)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a) :
    ContDiff ℝ ∞ (freqLower_psi χ₀ a r) ∧
    (∀ x, ‖x‖ < a / 48 → freqLower_psi χ₀ a r x = 0) ∧
    (∀ x, |freqLower_psi χ₀ a r x| ≤
      (1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
        (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4) *
        (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) ∧
    (∀ (i : Fin 3) x, |fderiv ℝ (freqLower_psi χ₀ a r) x (EuclideanSpace.single i 1)| ≤
      (1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
        (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4) *
        (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) := by
  have ht : 0 < (a / 24)⁻¹ := by positivity
  have hχd : Differentiable ℝ χ₀ := hχ₀.smooth.differentiable (by simp)
  have hhd : Differentiable ℝ (fun y => fderiv ℝ χ₀ y y) := hhs.differentiable (by simp)
  have hps : ContDiff ℝ ∞ (fun y : Phys => ‖y‖ ^ 2 / r ^ 2 - 1) :=
    ((contDiff_norm_sq ℝ).div_const _).sub contDiff_const
  have hks := freqTail_contDiff_gaussKernel r
  have hη₁s : ContDiff ℝ ∞ (fun y : Phys => 1 - χ₀ ((a / 24)⁻¹ • y)) :=
    contDiff_const.sub (hχ₀.smooth.comp (contDiff_const_smul _))
  have hη₃s : ContDiff ℝ ∞ (fun y : Phys => fderiv ℝ χ₀ ((a / 24)⁻¹ • y) ((a / 24)⁻¹ • y)) :=
    hhs.comp (contDiff_const_smul _)
  have hfun : freqLower_psi χ₀ a r = fun y =>
      (‖y‖ ^ 2 / r ^ 2 - 1) * gaussKernel r y * (1 - χ₀ ((a / 24)⁻¹ • y)) +
        gaussKernel r y * fderiv ℝ χ₀ ((a / 24)⁻¹ • y) ((a / 24)⁻¹ • y) := rfl
  set A := 1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
    (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4 with hA
  have hmaj : ∀ x : Phys, A * (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x =
      A * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) := fun x => by ring
  -- value bounds of the factors
  have hp : ∀ x : Phys, |‖x‖ ^ 2 / r ^ 2 - 1| ≤ ‖x‖ ^ 2 / r ^ 2 + 1 := fun x => by
    have : 0 ≤ ‖x‖ ^ 2 / r ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hη₁ : ∀ x : Phys, |1 - χ₀ ((a / 24)⁻¹ • x)| ≤ 1 := fun x => by
    have h0 := hχ₀.freqTail_nonneg ((a / 24)⁻¹ • x)
    have h1 := hχ₀.freqTail_le_one zero_le_one ((a / 24)⁻¹ • x)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact ((hps.mul hks).mul hη₁s).add (hks.mul hη₃s)
  · intro x hx
    obtain ⟨h1, h2⟩ := freqLower_cutoff_inner hχ₀ ha hx
    rw [hfun]
    simp only [h1, h2, sub_self, mul_zero, _root_.zero_apply, add_zero]
  · intro x
    obtain ⟨F1, -, F3, -, -⟩ := freqLower_majorant hr hra x
    have hk := gaussKernel_pos r x
    have hq : 0 ≤ (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x := by positivity
    rw [hmaj, hfun]
    beta_reduce
    have hv : |(‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) +
        gaussKernel r x * fderiv ℝ χ₀ ((a / 24)⁻¹ • x) ((a / 24)⁻¹ • x)| ≤
        ‖x‖ ^ 2 / r ^ 2 * gaussKernel r x + gaussKernel r x + H * gaussKernel r x := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hk]
      have e1 := mul_le_mul (mul_le_mul_of_nonneg_right (hp x) hk.le) (hη₁ x) (abs_nonneg _)
        (by positivity)
      have e2 := mul_le_mul_of_nonneg_left (hh ((a / 24)⁻¹ • x)) hk.le
      nlinarith
    have p1 := mul_le_mul_of_nonneg_left F1 hH0
    have s1 : 0 ≤ (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x +
        (2 + H + (a / 24)⁻¹ * B) * a ^ 2 * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) +
        ((a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4 * ((1 + ‖x‖ ^ 2) ^ 2 /
          r ^ (2 * 2) * gaussKernel r x) := by positivity
    rw [hA]
    linarith
  · intro i x
    obtain ⟨F1, F2, F3, F4, -⟩ := freqLower_majorant hr hra x
    have hk := gaussKernel_pos r x
    have hq : 0 ≤ (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x := by positivity
    have dp : DifferentiableAt ℝ (fun y : Phys => ‖y‖ ^ 2 / r ^ 2 - 1) x :=
      hps.differentiable (by simp) x
    have dk : DifferentiableAt ℝ (gaussKernel r) x := hks.differentiable (by simp) x
    have dη₁ : DifferentiableAt ℝ (fun y : Phys => 1 - χ₀ ((a / 24)⁻¹ • y)) x :=
      hη₁s.differentiable (by simp) x
    have dη₃ : DifferentiableAt ℝ
        (fun y : Phys => fderiv ℝ χ₀ ((a / 24)⁻¹ • y) ((a / 24)⁻¹ • y)) x :=
      hη₃s.differentiable (by simp) x
    have dpk : DifferentiableAt ℝ (fun y : Phys => (‖y‖ ^ 2 / r ^ 2 - 1) * gaussKernel r y) x :=
      dp.mul dk
    -- derivative bounds of the factors
    have bk := freqLower_abs_fderiv_gauss_le hr i x
    have bp := freqLower_abs_fderiv_quad_le r i x
    have bη₁ : |fderiv ℝ (fun y : Phys => 1 - χ₀ ((a / 24)⁻¹ • y)) x
        (EuclideanSpace.single i 1)| ≤ (a / 24)⁻¹ * B := by
      rw [fderiv_const_sub, _root_.neg_apply, abs_neg]
      exact freqLower_abs_fderiv_scaled_le hχd ht.le hB i x
    have bη₃ : |fderiv ℝ (fun y : Phys => fderiv ℝ χ₀ ((a / 24)⁻¹ • y) ((a / 24)⁻¹ • y)) x
        (EuclideanSpace.single i 1)| ≤ (a / 24)⁻¹ * H :=
      freqLower_abs_fderiv_scaled_le (f := fun y => fderiv ℝ χ₀ y y) hhd ht.le hdh i x
    have vk : |gaussKernel r x| ≤ gaussKernel r x := (abs_of_pos hk).le
    have vpk : |(‖x‖ ^ 2 / r ^ 2 - 1) * gaussKernel r x| ≤
        (‖x‖ ^ 2 / r ^ 2 + 1) * gaussKernel r x := by
      rw [abs_mul, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_right (hp x) hk.le
    have bpk := freqLower_abs_fderiv_mul_le (v := EuclideanSpace.single i 1) dp dk (hp x) vk bp bk
    have b1 := freqLower_abs_fderiv_mul_le (v := EuclideanSpace.single i 1) dpk dη₁ vpk (hη₁ x)
      bpk bη₁
    have b3 := freqLower_abs_fderiv_mul_le (v := EuclideanSpace.single i 1) dk dη₃ vk
      (hh ((a / 24)⁻¹ • x)) bk bη₃
    have hsum := freqLower_abs_fderiv_add_le (v := EuclideanSpace.single i 1)
      (dpk.mul dη₁) (dk.mul dη₃) b1 b3
    rw [hmaj, hfun]
    refine hsum.trans ?_
    have hx0 : 0 ≤ ‖x‖ / r ^ 2 * gaussKernel r x := by positivity
    have p1 := mul_le_mul_of_nonneg_left F3 (by positivity : (0 : ℝ) ≤ (a / 24)⁻¹ * B)
    have p2 := mul_le_mul_of_nonneg_left F1 (by positivity : (0 : ℝ) ≤ (a / 24)⁻¹ * B)
    have p3 := mul_le_mul_of_nonneg_left F1 (by positivity : (0 : ℝ) ≤ (a / 24)⁻¹ * H)
    have p4 := mul_le_mul_of_nonneg_left F2 hH0
    have s1 : 0 ≤ (1 + H) * a ^ 4 * ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) := by
      positivity
    rw [hA]
    nlinarith

/-- The tensor weight is bounded by `‖x‖ (‖x‖/r²) k_r + t B ‖x‖ k_r` and vanishes on
`B_{a/48}`. -/
private theorem freqLower_w_bounds {χ₀ : Phys → ℝ} (hχ₀ : ChartCutoff 1 χ₀) {B : ℝ}
    (hB : ∀ y (i : Fin 3), |fderiv ℝ χ₀ y (EuclideanSpace.single i 1)| ≤ B) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (x : Phys) (i j : Fin 3) :
    |freqLower_w χ₀ a r x i j| ≤
      ‖x‖ ^ 2 / r ^ 2 * gaussKernel r x + (a / 24)⁻¹ * B * (‖x‖ * gaussKernel r x) ∧
    (‖x‖ < a / 48 → freqLower_w χ₀ a r x i j = 0) := by
  have ht : 0 < (a / 24)⁻¹ := by positivity
  have hk := gaussKernel_pos r x
  refine ⟨?_, fun hx => ?_⟩
  · have hη₁ : |1 - χ₀ ((a / 24)⁻¹ • x)| ≤ 1 := by
      have h0 := hχ₀.freqTail_nonneg ((a / 24)⁻¹ • x)
      have h1 := hχ₀.freqTail_le_one zero_le_one ((a / 24)⁻¹ • x)
      rw [abs_le]
      constructor <;> linarith
    have hxi := freqLower_abs_coord_le i x
    have hxj := freqLower_abs_coord_le j x
    have hr2 : 0 < r ^ 2 := by positivity
    unfold freqLower_w
    rw [abs_mul]
    have hin : |x j / r ^ 2 * gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) +
        gaussKernel r x * ((a / 24)⁻¹ * fderiv ℝ χ₀ ((a / 24)⁻¹ • x)
          (EuclideanSpace.single j 1))| ≤
        ‖x‖ / r ^ 2 * gaussKernel r x + gaussKernel r x * ((a / 24)⁻¹ * B) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_div, abs_of_pos hr2, abs_of_pos hk]
        have : |x j| / r ^ 2 ≤ ‖x‖ / r ^ 2 := div_le_div_of_nonneg_right hxj hr2.le
        calc |x j| / r ^ 2 * gaussKernel r x * |1 - χ₀ ((a / 24)⁻¹ • x)|
            ≤ ‖x‖ / r ^ 2 * gaussKernel r x * 1 := by gcongr
          _ = _ := mul_one _
      · rw [abs_mul, abs_mul, abs_of_pos hk, abs_of_pos ht]
        gcongr
        exact hB _ j
    calc |x i| * |x j / r ^ 2 * gaussKernel r x * (1 - χ₀ ((a / 24)⁻¹ • x)) +
          gaussKernel r x * ((a / 24)⁻¹ * fderiv ℝ χ₀ ((a / 24)⁻¹ • x)
            (EuclideanSpace.single j 1))|
        ≤ ‖x‖ * (‖x‖ / r ^ 2 * gaussKernel r x + gaussKernel r x * ((a / 24)⁻¹ * B)) :=
          mul_le_mul hxi hin (abs_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  · obtain ⟨h1, h2⟩ := freqLower_cutoff_inner hχ₀ ha hx
    unfold freqLower_w
    simp only [h1, h2, sub_self, mul_zero, _root_.zero_apply, add_zero]

/-- **The far part of S1a.7d.** For a chart cutoff `χ₀` of radius `1`, a lattice and `a > 0`
there is `C ≥ 0` such that for every ground cell, centre `c` and `0 < r ≤ a`, the far integrands
`ψ (T/2 + S)` and `∑ w_ij τ_ij` (`freqLower_psi`, `freqLower_w`) are integrable and
`|∫ ψ (T/2 + S)| + |∫ ∑ w_ij τ_ij| ≤ C e^{-(a/48)²/(4r²)} (q + cellKinetic)`. -/
theorem freqLower_far (χ₀ : Phys → ℝ) (hχ₀ : ChartCutoff 1 χ₀) (Λ : Lattice) {a : ℝ}
    (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys)
      (r : ℝ), 0 < r → r ≤ a →
      Integrable (fun x => freqLower_psi χ₀ a r x *
        (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) ∧
      Integrable (fun x => ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
        E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x))) ∧
      |∫ x, freqLower_psi χ₀ a r x *
          (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))| +
        |∫ x, ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
          E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x))| ≤
        C * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
  obtain ⟨B, hB0, H, hH0, hB, hhs, hh, hdh, -⟩ := freqLower_cutoff_bounds hχ₀
  obtain ⟨Cs, hCs, hfs⟩ := freqTail_far_stress Λ (ρ := a / 48) (R := a) (by positivity) ha 2 2
  obtain ⟨Cf, hCf, hff⟩ := freqTail_far Λ (ρ := a / 48) (R := a) (by positivity) ha 2 2
  have ht : 0 < (a / 24)⁻¹ := by positivity
  have hAψ : 0 ≤ 1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
      (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4 := by positivity
  have hAw : 0 ≤ 9 * (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) := by positivity
  refine ⟨(1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
      (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4) * Cs +
      9 * (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) * Cf, by positivity, ?_⟩
  intro l hl M E c r hr hra
  obtain ⟨hψs, hψ0, hψb, hdψb⟩ := freqLower_psi_bounds hχ₀ hB0 hH0 hB hhs hh hdh ha hr hra
  have hr4 : 0 < r ^ (2 * 2) := by positivity
  -- the integrand `ψ (T/2 + S)`
  have hψi : Integrable (fun x => freqLower_psi χ₀ a r x *
      (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))) := by
    have h := freqTail_integrable_mul_lift (Λ.supercell l hl) c 2 hr
      (A := (1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
        (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4) / r ^ (2 * 2))
      (by positivity) hψs.continuous (fun x => (hψb x).trans (le_of_eq (by ring)))
      (u := fun y => E.rellichKinetic y / 2 + E.rellichStress y)
      ((E.momentumBalance_integrable_kinetic.div_const 2).add
        E.momentumBalance_integrable_stress)
    simp only [freqTail_lift_eq] at h
    exact h
  have hst := hfs l hl E c r hr hra _ _ hAψ hψs hψ0 hψb hdψb
  dsimp only at hst
  -- the tensor integrand
  have hwc : ∀ i j : Fin 3, Continuous fun x => freqLower_w χ₀ a r x i j := by
    intro i j
    have h1 : Continuous fun x : Phys => fderiv ℝ χ₀ ((a / 24)⁻¹ • x)
        (EuclideanSpace.single j 1) :=
      ((hχ₀.smooth.continuous_fderiv (by simp)).comp (continuous_const_smul _)).clm_apply
        continuous_const
    unfold freqLower_w
    have hci : Continuous fun x : Phys => x i := PiLp.continuous_apply 2 _ i
    have hcj : Continuous fun x : Phys => x j := PiLp.continuous_apply 2 _ j
    have hk : Continuous fun x => gaussKernel r x := (freqTail_contDiff_gaussKernel r).continuous
    have hχc : Continuous fun x : Phys => χ₀ ((a / 24)⁻¹ • x) :=
      hχ₀.smooth.continuous.comp (continuous_const_smul _)
    exact hci.mul ((((hcj.div_const _).mul hk).mul (continuous_const.sub hχc)).add
      (hk.mul (continuous_const.mul h1)))
  have hwb : ∀ (i j : Fin 3) (x : Phys), |freqLower_w χ₀ a r x i j| ≤
      (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) *
        ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) := by
    intro i j x
    obtain ⟨-, -, F3, -, F5⟩ := freqLower_majorant hr hra x
    have h := (freqLower_w_bounds hχ₀ hB ha hr x i j).1
    have p := mul_le_mul_of_nonneg_left F5 (by positivity : (0 : ℝ) ≤ (a / 24)⁻¹ * B)
    nlinarith
  have hwi : ∀ i j : Fin 3, Integrable (fun x => freqLower_w χ₀ a r x i j *
      E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x))) := by
    intro i j
    have h := freqTail_integrable_mul_lift (Λ.supercell l hl) c 2 hr
      (A := (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) / r ^ (2 * 2)) (by positivity) (hwc i j)
      (fun x => (hwb i j x).trans (le_of_eq (by ring)))
      (E.momentumBalance_integrable_tensor i j)
    simp only [freqTail_lift_eq] at h
    exact h
  have hsi : Integrable (fun x => ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
      E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x))) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hwi i j
  have hz : ∀ x : Phys, ‖x‖ < a / 48 → ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
      E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)) = 0 := by
    intro x hx
    simp only [fun i j => (freqLower_w_bounds hχ₀ hB ha hr x i j).2 hx, zero_mul,
      Finset.sum_const_zero]
  have hsb : ∀ x : Phys, |∑ i, ∑ j, freqLower_w χ₀ a r x i j *
      E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x))| ≤
      9 * (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) * (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) *
        gaussKernel r x * (Λ.supercell l hl).lift
          (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) := by
    intro x
    rw [freqTail_lift_eq]
    set z := greenProjection (Λ.supercell l hl) (c + x)
    have hT : ∀ i j : Fin 3, |E.rellichTensor i j z| ≤ E.rellichDensity z + E.rellichKinetic z :=
      fun i j => (freqTail_abs_tensor_le E i j z).trans
        (le_add_of_nonneg_left (E.rellichDensity_nonneg z))
    have hk := gaussKernel_pos r x
    have hq : 0 ≤ (1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x := by positivity
    have hterm : ∀ i j : Fin 3, |freqLower_w χ₀ a r x i j * E.rellichTensor i j z| ≤
        (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) *
          ((1 + ‖x‖ ^ 2) ^ 2 / r ^ (2 * 2) * gaussKernel r x) *
          (E.rellichDensity z + E.rellichKinetic z) := fun i j => by
      rw [abs_mul]
      exact mul_le_mul (hwb i j x) (hT i j) (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans
      (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hfar := hff l hl E c r hr hra _ _ hAw hsi.aestronglyMeasurable hz hsb
  refine ⟨hψi, hsi, ?_⟩
  have e1 := hst.2.1
  have e2 := hfar.2
  calc _ ≤ (1 + (3 + H + (a / 24)⁻¹ * B) * a ^ 2 +
        (1 + H + (a / 24)⁻¹ * B + (a / 24)⁻¹ * H) * a ^ 4) * Cs *
          Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) +
        9 * (a ^ 2 + (a / 24)⁻¹ * B * a ^ 4) * Cf * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) *
          (M.q + E.cellKinetic) := add_le_add e1 e2
    _ = _ := by ring

/-! ## 4. The near part: (R′) and Prop X -/

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- **The near part of S1a.7d.** Let `a > 0` with `7a/12 ≤ greenInjectivityRadius S`, and let the
receiver dipole bound (R′) hold at almost every chart point of `B_{a/24}` with count coefficient
`K`: `𝒫(x) - K C(c + x) ≤ S + x·g`. Then the weighted count `ω C` is integrable and, with
Prop X (`pair_exchange_gauss_cutoff`, `ρ = a/4`, `R = a/24`),
`-K ∫ ω C ≤ ∫ ω S + ∫ ω x·g` for the chart weight `ω = k_r χ₀(x/(a/24))`. -/
theorem freqLower_near (E : GroundCell M l hl) (c : Phys) {χ₀ : Phys → ℝ}
    (hχ₀ : ChartCutoff 1 χ₀) {a r K : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hinj : 7 * a / 12 ≤ greenInjectivityRadius (Λ.supercell l hl))
    (hR : ∀ᵐ x : Phys, ‖x‖ < a / 24 →
      E.dipolePairDensity c (a / 4) x - K * E.chartCount c a (c + x) ≤
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
          E.forceDensity x (greenProjection (Λ.supercell l hl) (c + x))) :
    Integrable (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x)) ∧
    -(K * ∫ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x)) ≤
      (∫ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) +
        ∫ x, E.forceDensity ((gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x)
          (greenProjection (Λ.supercell l hl) (c + x)) := by
  have ht : 0 < (a / 24)⁻¹ := by positivity
  have hχc : Continuous fun x : Phys => χ₀ ((a / 24)⁻¹ • x) :=
    hχ₀.smooth.continuous.comp (continuous_const_smul _)
  have h01 : ∀ x : Phys, 0 ≤ χ₀ ((a / 24)⁻¹ • x) ∧ χ₀ ((a / 24)⁻¹ • x) ≤ 1 := fun x =>
    ⟨hχ₀.freqTail_nonneg _, hχ₀.freqTail_le_one zero_le_one _⟩
  obtain ⟨hPi, hP0⟩ := pair_exchange_gauss_cutoff E c (ρ := a / 4) (by positivity) ha
    (by linarith) r hχ₀.antitone hχ₀.zero
  have hCi : Integrable (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.chartCount c a (c + x)) := by
    have h := (E.freqEnergy_integrable_chartCount c a hr).bdd_mul (c := 1)
      hχc.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h01 x).1]
        exact (h01 x).2)
    exact h.congr (ae_of_all _ fun x => by ring)
  have hSi : Integrable (fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) := by
    have h := integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one
      (φ := fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x))
      ((freqTail_contDiff_gaussKernel r).continuous.mul hχc)
      (fun x => by
        have hk := gaussKernel_pos r x
        rw [abs_of_nonneg (mul_nonneg hk.le (h01 x).1), one_mul]
        exact mul_le_of_le_one_right hk.le (h01 x).2)
      E.momentumBalance_integrable_stress
    simp only [freqTail_lift_eq] at h
    exact h
  have ht0 : (a / 24)⁻¹ ≠ 0 := ht.ne'
  have hφs : ContDiff ℝ ∞ (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) :=
    ((freqTail_contDiff_gaussKernel r).mul (hχ₀.smooth.comp (contDiff_const_smul _))).smul
      contDiff_id
  have hφc : HasCompactSupport (fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x) :=
    (hχ₀.freqTail_hasCompactSupport.comp_smul ht0).mul_left.smul_right (f' := id)
  have hgi := E.momentumBalance_integrable_forceTest c hφs hφc
  have hpt : ∀ᵐ x : Phys,
      gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.dipolePairDensity c (a / 4) x -
          K * (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x)) ≤
        gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
          E.forceDensity ((gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x)
            (greenProjection (Λ.supercell l hl) (c + x)) := by
    filter_upwards [hR] with x hx
    rw [E.forceDensity_smul]
    by_cases hxa : ‖x‖ < a / 24
    · have hw0 : 0 ≤ gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) :=
        mul_nonneg (gaussKernel_pos r x).le (h01 x).1
      have h := mul_le_mul_of_nonneg_left (hx hxa) hw0
      linarith
    · have hz : χ₀ ((a / 24)⁻¹ • x) = 0 := by
        apply hχ₀.zero
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, inv_div, div_mul_eq_mul_div,
          le_div_iff₀ ha]
        linarith
      simp only [hz, mul_zero, zero_mul, sub_zero, zero_add, le_refl]
  have hmono : ∫ x, (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.dipolePairDensity c (a / 4) x -
        K * (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x))) ≤
      ∫ x, (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        E.forceDensity ((gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) • x)
          (greenProjection (Λ.supercell l hl) (c + x))) :=
    integral_mono_ae (hPi.sub' (hCi.const_mul K)) (hSi.add hgi) hpt
  rw [integral_sub hPi (hCi.const_mul K), integral_add hSi hgi, integral_const_mul] at hmono
  exact ⟨hCi, by linarith⟩

end GroundCell

/-! ## 5. Assembly -/

/-- **S1a.7d (assembly).** With the explicit tail rate
`e^{-(a/48)²/(4r²)}`. Fix a chart cutoff `χ₀` of radius `1`; the chart weight is
`ω = k_r χ₀(·/R)`, `R = a/24`. There is `C ≥ 0` and, for every lattice and `a > 0`, `C₁ ≥ 0`
and a size threshold `L₀` such that for every ground cell of size `l ≥ L₀`, every centre `c`
separated at scale `a` and every `0 < r ≤ a`,

  `N'(r) ≥ (2r/M) [∫ ω S - C (1 + a)/a² ∫ ω C - ε_r]`,   `|∫ (k_r - ω) S| ≤ ε_r`,

with `ε_r = C₁ e^{-(a/48)²/(4r²)} (q + cellKinetic)`, for every derivative value `N'(r)`.
Proof: (CS) (`GroundCell.frequency_derivative_ge`), the split by (MB)
(`GroundCell.freqLower_split`), the far part (`freqLower_far`), the near part
(`GroundCell.freqLower_near`, from (R′) `receiver_dipole_lower` and Prop X), and
`frequency_stress_tail` for the second conjunct. -/
theorem frequency_derivative_lower :
    ∀ χ₀ : Phys → ℝ, ChartCutoff 1 χ₀ →
    ∃ C ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ C₁ ≥ (0 : ℝ), ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
      ChartSeparated M c a → ∀ r : ℝ, 0 < r → r ≤ a →
        let S := Λ.supercell l hl
        let m := (E.gaussMass c r).toReal
        let wt : Phys → ℝ := fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)
        let ε := C₁ * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)
        (∀ D : ℝ, HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r →
          2 * r / m * ((∫ x, wt x * E.rellichStress (greenProjection S (c + x)))
            - C * (1 + a) / a ^ 2 * (∫ x, wt x * E.chartCount c a (c + x)) - ε) ≤ D) ∧
        |∫ x, (gaussKernel r x - wt x) * E.rellichStress (greenProjection S (c + x))| ≤ ε := by
  intro χ₀ hχ₀
  obtain ⟨C, hC, hRD⟩ := receiver_dipole_lower
  refine ⟨C, hC, fun {Λ a} ha => ?_⟩
  obtain ⟨L₁, hL₁⟩ := hRD (Λ := Λ) ha
  obtain ⟨D₀, -, hFB⟩ := GroundCell.emptyShell_form_lower_form
  obtain ⟨L₂, hL₂⟩ := hFB (Λ := Λ) ha
  obtain ⟨C₂, hC₂, L₃, hst⟩ := frequency_stress_tail χ₀ hχ₀ (Λ := Λ) ha
  obtain ⟨C₃, hC₃, hfar⟩ := freqLower_far χ₀ hχ₀ Λ ha
  refine ⟨max C₂ C₃, le_max_of_le_left hC₂, max L₁ (max L₂ L₃), ?_⟩
  intro l hl hle M E c hsep r hr hra
  have hle₁ : L₁ ≤ l := le_trans (le_max_left _ _) hle
  have hle₂ : L₂ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
  have hle₃ : L₃ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  have hinj : 7 * a / 12 ≤ greenInjectivityRadius (Λ.supercell l hl) := by
    have := (hL₂ l hl hle₂).1
    linarith
  have he : 0 ≤ Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) :=
    mul_nonneg (Real.exp_pos _).le (add_nonneg (Nat.cast_nonneg _) E.cellKinetic_nonneg)
  have hCe : ∀ C' : ℝ, C' ≤ max C₂ C₃ →
      C' * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) ≤
        max C₂ C₃ * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
    intro C' hC'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hC' he
  dsimp only
  refine ⟨fun D hD => ?_, ?_⟩
  · -- (R′) in chart coordinates about `c`
    have hR : ∀ᵐ x : Phys, ‖x‖ < a / 24 →
        E.dipolePairDensity c (a / 4) x - C * (1 + a) / a ^ 2 * E.chartCount c a (c + x) ≤
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
            E.forceDensity x (greenProjection (Λ.supercell l hl) (c + x)) := by
      have h1 := hL₁ l hl hle₁ E
      have h2 := (measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
        h1
      filter_upwards [h2] with x hx hxa
      have h3 := hx c hsep (by rwa [add_sub_cancel_left])
      dsimp only at h3
      have h4 := h3.2.2
      rwa [add_sub_cancel_left] at h4
    obtain ⟨hψi, hwi, hfb⟩ := hfar l hl E c r hr hra
    have hsplit := E.freqLower_split c hχ₀ ha hr hψi hwi
    obtain ⟨-, hnear⟩ := E.freqLower_near c hχ₀ ha hr hinj hR
    have hge := E.frequency_derivative_ge c hr hD
    have hpos : 0 < (E.gaussMass c r).toReal :=
      ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
    have hfb' := hfb.trans (hCe C₃ (le_max_right _ _))
    have a1 := neg_abs_le (∫ x, freqLower_psi χ₀ a r x *
      (E.rellichKinetic (greenProjection (Λ.supercell l hl) (c + x)) / 2 +
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))))
    have a2 := le_abs_self (∫ x, ∑ i, ∑ j, freqLower_w χ₀ a r x i j *
      E.rellichTensor i j (greenProjection (Λ.supercell l hl) (c + x)))
    have hlow : (∫ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) -
        C * (1 + a) / a ^ 2 *
          (∫ x, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x)) -
        max C₂ C₃ * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) ≤
        (9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
          + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) - E.gaussRadialEnergy c r / r ^ 2 := by
      linarith
    have h2r : 0 ≤ 2 * r / (E.gaussMass c r).toReal := by positivity
    refine (mul_le_mul_of_nonneg_left hlow h2r).trans ?_
    have e : 2 * r ^ 2 / (E.gaussMass c r).toReal *
        ((9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
          + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) - E.gaussRadialEnergy c r / r ^ 2) =
        r * (2 * r / (E.gaussMass c r).toReal *
          ((9 * (E.gaussMass c r).toReal - 8 * E.gaussMoment c 2 r / r ^ 2
            + E.gaussMoment c 4 r / r ^ 4) / (4 * r ^ 2) - E.gaussRadialEnergy c r / r ^ 2)) := by
      ring
    rw [e] at hge
    exact le_of_mul_le_mul_left hge hr
  · have h := hst l hl hle₃ E c hsep r hr hra
    dsimp only at h
    exact h.trans (hCe C₂ (le_max_left _ _))

end ThermalCrystals.Ground
