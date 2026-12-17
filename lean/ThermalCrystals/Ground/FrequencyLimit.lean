import ThermalCrystals.Ground.FrequencyCountBound
import ThermalCrystals.Ground.GaussianFrequencyDerivative

/-!
# The limiting Gaussian frequency (F2)

Let `G` be a ground sequence whose
densities converge uniformly to `n` on the primitive cell, and write

  `M(r) = densityGaussMass Λ n c r = ∫ k_r(x) n(c + x) dx`,   `N(r) = frequency M r`

for the Gaussian mass and the Gaussian frequency of the limit about the physical centre `c`.
Proved here, from two explicit bounds along the sequence:

* (F1-conclusion) a frequency ceiling `N_j(r) ≤ N*` and a polynomial lower bound
  `m r^{3 + 2N*} ≤ M_j(r)` for `r ∈ (0, r₀]`, eventually in `j`;
* (D) the derivative bound `N_j'(t) ≥ -C - C t (1 + |log t|)^{8/5}` for `t ∈ (0, r₁]`,
  eventually in `j` (what (F3) gives at the constant of Prop N, where the stress integral is
  nonnegative);

the limit `ℓ = lim_{r → 0⁺} N(r)` exists, `0 ≤ ℓ ≤ N*`, and `M(b r)/M(r) → b^{3 + 2ℓ}` for every
`b > 0` (`freqLimit_of_bounds`, and `limit_frequency_of_bounds` with the hypotheses of
`limit_frequency_statement`).

Route.
* `M` is differentiable at every `r > 0` with `M'(r) = ∫ (|x|²/r³) k_r(x) n(c + x) dx`
  (`freqLimit_hasDerivAt_densityGaussMass`, differentiation under the integral sign with the
  Gaussian domination of `GaussianMassCalculus.lean`).
* At each fixed `r > 0` the masses `M_j(r)` and their derivatives converge to `M(r)`, `M'(r)`
  (uniform convergence against an integrable weight), hence `N_j(r) → N(r)` where `M(r) > 0`.
* For `t ≤ 1`, `t (1 + |log t|)^{8/5} ≤ 2`, so (D) gives `N_j' ≥ -3C` on `(0, δ]`; hence
  `N_j(t) + 3C t` is nondecreasing there, and so is its pointwise limit `N(t) + 3C t`. It is
  bounded below by `-3/2`, so it has a limit at `0⁺`, which is the limit `ℓ` of `N`.
* `∂_r log(M(r)/r³) = 2N(r)/r`. If `N ≤ p` (resp. `N ≥ p`) on `(0, δ]`, then
  `log(M/r³)` changes by at most (resp. at least) `2p` times the change of `log r`. With the
  density ceiling `M(r) ≤ B (2π)^{3/2} r³` (`GroundSequence.countBound_mass_le_cube`) this
  forces `ℓ ≥ 0`; with `|N - ℓ| ≤ η` near `0` it gives the mass ratio.

No integer value of `ℓ` is asserted.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

/-! ## Real-variable lemmas -/

/-- `t (1 + |log t|)^{8/5} ≤ 2` for `0 < t ≤ 1`. -/
private theorem freqLimit_logWeight_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ 2 := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht.le ht1
  have hu0 : 0 ≤ |Real.log t| := abs_nonneg _
  have hexp : Real.exp |Real.log t| = t⁻¹ := by
    rw [abs_of_nonpos hlog, Real.exp_neg, Real.exp_log ht]
  have h1 : (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ (1 + |Real.log t|) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h2 : (1 + |Real.log t|) ^ (2 : ℝ) ≤ 2 * t⁻¹ := by
    rw [Real.rpow_two, ← hexp]
    nlinarith [Real.quadratic_le_exp_of_nonneg hu0]
  calc t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ t * (2 * t⁻¹) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) ht.le
    _ = 2 := by field_simp

/-- A function whose derivative is at least `-K` on `(0, δ]` satisfies
`f r + K r ≤ f s + K s` for `0 < r ≤ s ≤ δ`. -/
private theorem freqLimit_le_of_deriv {f : ℝ → ℝ} {δ K : ℝ}
    (hf : ∀ t, 0 < t → t ≤ δ → ∃ D, HasDerivAt f D t ∧ -K ≤ D) {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (hs : s ≤ δ) : f r + K * r ≤ f s + K * s := by
  have hg : ∀ t ∈ Icc r s, HasDerivAt (fun t => f t + K * t)
      (deriv (fun t => f t + K * t) t) t ∧ 0 ≤ deriv (fun t => f t + K * t) t := by
    intro t ht
    obtain ⟨D, hD, hDK⟩ := hf t (hr.trans_le ht.1) (ht.2.trans hs)
    have h : HasDerivAt (fun t => f t + K * t) (D + K * 1) t :=
      hD.add ((hasDerivAt_id' t).const_mul K)
    refine ⟨h.differentiableAt.hasDerivAt, ?_⟩
    rw [h.deriv]
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc r s) (f := fun t => f t + K * t)
    (fun t ht => (hg t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).1.differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t (interior_subset ht)).2)
  exact hmono ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩ hrs

/-- `∂_t log(m(t)/t³) = 2 N(t)/t` for a mass `m` differentiable and positive at `t > 0`. -/
theorem freqLimit_hasDerivAt_log {m : ℝ → ℝ} {t : ℝ} (hm : DifferentiableAt ℝ m t)
    (hpos : 0 < m t) (ht : 0 < t) :
    HasDerivAt (fun s => Real.log (m s / s ^ 3)) (2 * frequency m t / t) t := by
  have hd : DifferentiableAt ℝ (fun s => Real.log (m s / s ^ 3)) t :=
    (hm.div (differentiableAt_pow 3) (pow_ne_zero 3 ht.ne')).log
      (div_pos hpos (pow_pos ht 3)).ne'
  convert hd.hasDerivAt using 1
  rw [frequency]
  field_simp

/-- **Upper comparison.** If `N ≤ p` on `(0, δ]`, then for `0 < r ≤ s ≤ δ`,
`log(m(s)/s³) - log(m(r)/r³) ≤ 2p (log s - log r)`. -/
private theorem freqLimit_log_sub_le {m : ℝ → ℝ} {δ p : ℝ}
    (hd : ∀ t, 0 < t → t ≤ δ → DifferentiableAt ℝ m t) (hpos : ∀ t, 0 < t → t ≤ δ → 0 < m t)
    (hN : ∀ t, 0 < t → t ≤ δ → frequency m t ≤ p) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ δ) :
    Real.log (m s / s ^ 3) - Real.log (m r / r ^ 3) ≤ 2 * p * (Real.log s - Real.log r) := by
  have hderiv : ∀ t, 0 < t → t ≤ δ → ∃ D,
      HasDerivAt (fun t => 2 * p * Real.log t - Real.log (m t / t ^ 3)) D t ∧ -0 ≤ D := by
    intro t ht htδ
    refine ⟨_, ((Real.hasDerivAt_log ht.ne').const_mul (2 * p)).sub
      (freqLimit_hasDerivAt_log (hd t ht htδ) (hpos t ht htδ) ht), ?_⟩
    have h : 2 * p * t⁻¹ - 2 * frequency m t / t = 2 * ((p - frequency m t) / t) := by ring
    rw [h, neg_zero]
    exact mul_nonneg zero_le_two (div_nonneg (by linarith [hN t ht htδ]) ht.le)
  have h := freqLimit_le_of_deriv hderiv hr hrs hs
  linarith

/-- **Lower comparison.** If `p ≤ N` on `(0, δ]`, then for `0 < r ≤ s ≤ δ`,
`2p (log s - log r) ≤ log(m(s)/s³) - log(m(r)/r³)`. -/
private theorem freqLimit_le_log_sub {m : ℝ → ℝ} {δ p : ℝ}
    (hd : ∀ t, 0 < t → t ≤ δ → DifferentiableAt ℝ m t) (hpos : ∀ t, 0 < t → t ≤ δ → 0 < m t)
    (hN : ∀ t, 0 < t → t ≤ δ → p ≤ frequency m t) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ δ) :
    2 * p * (Real.log s - Real.log r) ≤ Real.log (m s / s ^ 3) - Real.log (m r / r ^ 3) := by
  have hderiv : ∀ t, 0 < t → t ≤ δ → ∃ D,
      HasDerivAt (fun t => Real.log (m t / t ^ 3) - 2 * p * Real.log t) D t ∧ -0 ≤ D := by
    intro t ht htδ
    refine ⟨_, (freqLimit_hasDerivAt_log (hd t ht htδ) (hpos t ht htδ) ht).sub
      ((Real.hasDerivAt_log ht.ne').const_mul (2 * p)), ?_⟩
    have h : 2 * frequency m t / t - 2 * p * t⁻¹ = 2 * ((frequency m t - p) / t) := by ring
    rw [h, neg_zero]
    exact mul_nonneg zero_le_two (div_nonneg (by linarith [hN t ht htδ]) ht.le)
  have h := freqLimit_le_of_deriv hderiv hr hrs hs
  linarith

/-- **Two-sided comparison.** If `|N - ℓ| ≤ η` on `(0, δ]`, then for `r, s ∈ (0, δ]`,
`|log(m(s)/s³) - log(m(r)/r³) - 2ℓ (log s - log r)| ≤ 2η |log s - log r|`. -/
private theorem freqLimit_abs_log_sub_le {m : ℝ → ℝ} {δ ℓ η : ℝ}
    (hd : ∀ t, 0 < t → t ≤ δ → DifferentiableAt ℝ m t) (hpos : ∀ t, 0 < t → t ≤ δ → 0 < m t)
    (hN : ∀ t, 0 < t → t ≤ δ → |frequency m t - ℓ| ≤ η) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrδ : r ≤ δ) (hsδ : s ≤ δ) :
    |Real.log (m s / s ^ 3) - Real.log (m r / r ^ 3) - 2 * ℓ * (Real.log s - Real.log r)| ≤
      2 * η * |Real.log s - Real.log r| := by
  have hup : ∀ t, 0 < t → t ≤ δ → frequency m t ≤ ℓ + η := fun t ht htδ => by
    linarith [(abs_le.1 (hN t ht htδ)).2]
  have hlo : ∀ t, 0 < t → t ≤ δ → ℓ - η ≤ frequency m t := fun t ht htδ => by
    linarith [(abs_le.1 (hN t ht htδ)).1]
  rcases le_total r s with h | h
  · have h1 := freqLimit_log_sub_le hd hpos hup hr h hsδ
    have h2 := freqLimit_le_log_sub hd hpos hlo hr h hsδ
    have hl : 0 ≤ Real.log s - Real.log r := sub_nonneg.2 (Real.log_le_log hr h)
    rw [abs_of_nonneg hl, abs_le]
    constructor <;> nlinarith
  · have h1 := freqLimit_log_sub_le hd hpos hup hs h hrδ
    have h2 := freqLimit_le_log_sub hd hpos hlo hs h hrδ
    have hl : Real.log s - Real.log r ≤ 0 := sub_nonpos.2 (Real.log_le_log hs h)
    rw [abs_of_nonpos hl, abs_le]
    constructor <;> nlinarith

/-! ## The Gaussian mass of a continuous density -/

/-- The weight `(|x|²/r³) k_r(x)` of the radial derivative of the Gaussian mass is integrable. -/
private theorem freqLimit_integrable_weight {r : ℝ} (hr : 0 < r) :
    Integrable fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x := by
  refine ((integrable_gaussKernel (show 0 < 4 * r by linarith)).const_mul (8 / r)).mono' ?_ ?_
  · exact (show Continuous fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x by
      unfold gaussKernel; fun_prop).aestronglyMeasurable
  · exact ae_of_all _ fun x => norm_gaussKernel_deriv_le hr ⟨by linarith, by linarith⟩ x

/-- **Derivative of the Gaussian mass of a continuous density.** For a continuous density `u`
on the primitive cell and `r > 0`,
`∂_r densityGaussMass Λ u c r = ∫ (|x|²/r³) k_r(x) u(c + x) dx`. -/
theorem freqLimit_hasDerivAt_densityGaussMass {Λ : Lattice} {u : Cell → ℝ} (hu : Continuous u)
    (c : Phys) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (densityGaussMass Λ u c)
      (∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * u (greenProjection Λ (c + x))) r := by
  have hUm : Measurable fun x : Phys => u (greenProjection Λ (c + x)) :=
    hu.measurable.comp ((measurable_liftId Λ).comp (measurable_const_add c))
  have hUb : ∀ x : Phys, ‖u (greenProjection Λ (c + x))‖ ≤ ‖(⟨u, hu⟩ : C(Cell, ℝ))‖ :=
    fun x => ContinuousMap.norm_coe_le_norm (⟨u, hu⟩ : C(Cell, ℝ)) _
  have hk (t : ℝ) : Measurable fun x : Phys => gaussKernel t x := by
    unfold gaussKernel; fun_prop
  have hk' : Measurable fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x := by
    unfold gaussKernel; fun_prop
  have hD := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t : ℝ) (x : Phys) => gaussKernel t x * u (greenProjection Λ (c + x)))
    (F' := fun (t : ℝ) (x : Phys) =>
      ‖x‖ ^ 2 / t ^ 3 * gaussKernel t x * u (greenProjection Λ (c + x)))
    (x₀ := r) (s := Ioo (r / 2) (2 * r))
    (bound := fun x : Phys => 8 / r * gaussKernel (4 * r) x * ‖(⟨u, hu⟩ : C(Cell, ℝ))‖)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun t => ((hk t).mul hUm).aestronglyMeasurable)
    (integrable_gaussKernel_mul_density hu c hr) (hk'.mul hUm).aestronglyMeasurable
    (ae_of_all _ fun x s hs => by
      rw [norm_mul]
      exact mul_le_mul (norm_gaussKernel_deriv_le hr hs x) (hUb x) (norm_nonneg _)
        (mul_nonneg (by positivity) (gaussKernel_pos _ _).le))
    (((integrable_gaussKernel (show 0 < 4 * r by linarith)).const_mul (8 / r)).mul_const _)
    (ae_of_all _ fun x s hs => (hasDerivAt_gaussKernel x (by linarith [hs.1])).mul_const _)
  exact hD.2

/-- Integrals of an integrable weight against uniformly convergent continuous densities
converge. -/
private theorem freqLimit_tendsto_integral {Λ : Lattice} {F : ℕ → Cell → ℝ} {u : Cell → ℝ}
    (hF : ∀ j, Continuous (F j)) (hu : Continuous u) (hFu : TendstoUniformly F u atTop)
    (c : Phys) {w : Phys → ℝ} (hw : Integrable w) :
    Tendsto (fun j => ∫ x, w x * F j (greenProjection Λ (c + x))) atTop
      (𝓝 (∫ x, w x * u (greenProjection Λ (c + x)))) := by
  have hint : ∀ v : Cell → ℝ, Continuous v →
      Integrable fun x : Phys => w x * v (greenProjection Λ (c + x)) := fun v hv =>
    hw.mul_bdd
      (hv.measurable.comp ((measurable_liftId Λ).comp (measurable_const_add c))).aestronglyMeasurable
      (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨v, hv⟩ : C(Cell, ℝ)) _)
  have hI0 : 0 ≤ ∫ x, ‖w x‖ := integral_nonneg fun x => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / ((∫ x, ‖w x‖) + 1) := div_pos hε (by linarith)
  filter_upwards [Metric.tendstoUniformly_iff.1 hFu _ hη] with j hj
  rw [dist_eq_norm, ← integral_sub (hint _ (hF j)) (hint _ hu)]
  calc ‖∫ x, (w x * F j (greenProjection Λ (c + x)) - w x * u (greenProjection Λ (c + x)))‖
      ≤ ∫ x, ε / ((∫ x, ‖w x‖) + 1) * ‖w x‖ := by
        refine norm_integral_le_of_norm_le (hw.norm.const_mul _) (ae_of_all _ fun x => ?_)
        have h := (hj (greenProjection Λ (c + x))).le
        rw [dist_comm, dist_eq_norm] at h
        rw [← mul_sub, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ε / ((∫ x, ‖w x‖) + 1) * ∫ x, ‖w x‖ := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith

/-! ## Limits at `0⁺` of a frequency function -/

/-- A function with `N ≥ L` on `(0, δ]` and `N(t) + K t` nondecreasing there has a limit at
`0⁺`. -/
private theorem freqLimit_exists_tendsto {N : ℝ → ℝ} {δ K L : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K)
    (hlow : ∀ t, 0 < t → t ≤ δ → L ≤ N t)
    (hmono : ∀ r s, 0 < r → r ≤ s → s ≤ δ → N r + K * r ≤ N s + K * s) :
    ∃ ℓ, Tendsto N (𝓝[>] 0) (𝓝 ℓ) := by
  have hfmono : MonotoneOn (fun t => N t + K * t) (Ioo 0 δ) :=
    fun r hr s hs hrs => hmono r s hr.1 hrs hs.2.le
  have hfbdd : BddBelow ((fun t => N t + K * t) '' Ioo 0 δ) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 := hlow t ht.1 ht.2.le
    have h2 : 0 ≤ K * t := mul_nonneg hK ht.1.le
    show L ≤ N t + K * t
    linarith
  have hflim := hfmono.tendsto_nhdsWithin_Ioo_right ⟨δ / 2, by linarith, by linarith⟩ hfbdd
  have hlin : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => K * t) (𝓝 0) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h := hflim.sub hlin
  rw [sub_zero] at h
  exact ⟨_, h.congr fun t => add_sub_cancel_right (N t) (K * t)⟩

/-- Near `0⁺` a convergent function stays within `η` of its limit on a whole interval
`(0, ρ]`, `ρ ≤ δ`. -/
private theorem freqLimit_near {N : ℝ → ℝ} {ℓ δ η : ℝ} (hN : Tendsto N (𝓝[>] 0) (𝓝 ℓ))
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ρ ≤ δ ∧ ∀ t, 0 < t → t ≤ ρ → |N t - ℓ| ≤ η := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), N t ∈ Ioo (ℓ - η) (ℓ + η) :=
    hN (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hu0 : 0 < u := hu
  refine ⟨min (u / 2) δ, lt_min (by linarith) hδ, min_le_right _ _, fun t ht htρ => ?_⟩
  have htu : t < u := by linarith [htρ.trans (min_le_left _ _)]
  have h : N t ∈ Ioo (ℓ - η) (ℓ + η) := hsub ⟨ht, htu⟩
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- **The density ceiling forces `ℓ ≥ 0`.** If `m` is differentiable and positive on `(0, δ]`,
`m(t) ≤ K t³` there, and the frequency of `m` tends to `ℓ` at `0⁺`, then `ℓ ≥ 0`. -/
private theorem freqLimit_nonneg {m : ℝ → ℝ} {δ K ℓ : ℝ} (hδ : 0 < δ)
    (hd : ∀ t, 0 < t → t ≤ δ → DifferentiableAt ℝ m t) (hpos : ∀ t, 0 < t → t ≤ δ → 0 < m t)
    (hceil : ∀ t, 0 < t → t ≤ δ → m t ≤ K * t ^ 3)
    (hlim : Tendsto (frequency m) (𝓝[>] 0) (𝓝 ℓ)) : 0 ≤ ℓ := by
  by_contra hneg
  have hℓ : ℓ < 0 := lt_of_not_ge hneg
  obtain ⟨ρ, hρ, hρδ, hρN⟩ := freqLimit_near hlim hδ (show 0 < -ℓ / 2 by linarith)
  have hNρ : ∀ t, 0 < t → t ≤ ρ → frequency m t ≤ ℓ / 2 := fun t ht htρ => by
    linarith [(abs_le.1 (hρN t ht htρ)).2]
  set A := Real.log (m ρ / ρ ^ 3) - Real.log K - ℓ * Real.log ρ with hA
  set r := min ρ (Real.exp (A / (-ℓ) - 1)) with hr_def
  have hr : 0 < r := lt_min hρ (Real.exp_pos _)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hlogr : Real.log r ≤ A / (-ℓ) - 1 := by
    rw [← Real.log_exp (A / (-ℓ) - 1)]
    exact Real.log_le_log hr (min_le_right _ _)
  have hcmp := freqLimit_log_sub_le (fun t ht htρ => hd t ht (htρ.trans hρδ))
    (fun t ht htρ => hpos t ht (htρ.trans hρδ)) hNρ hr hrρ le_rfl
  have hMr := hpos r hr (hrρ.trans hρδ)
  have hratio : m r / r ^ 3 ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    exact hceil r hr (hrρ.trans hρδ)
  have hlogK : Real.log (m r / r ^ 3) ≤ Real.log K := Real.log_le_log (by positivity) hratio
  have hdivA : -ℓ * (A / (-ℓ) - 1) = A + ℓ := by
    have hne : -ℓ ≠ 0 := by linarith
    rw [mul_sub, mul_div_cancel₀ A hne]
    ring
  have hkey : -ℓ * Real.log r ≤ A + ℓ := by
    rw [← hdivA]
    exact mul_le_mul_of_nonneg_left hlogr (by linarith)
  nlinarith

/-- **Mass ratio.** If `m` is differentiable and positive on `(0, δ]` and its frequency tends
to `ℓ` at `0⁺`, then `m(b r)/m(r) → b^{3 + 2ℓ}` for every `b > 0`. -/
private theorem freqLimit_ratio {m : ℝ → ℝ} {δ ℓ b : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hd : ∀ t, 0 < t → t ≤ δ → DifferentiableAt ℝ m t) (hpos : ∀ t, 0 < t → t ≤ δ → 0 < m t)
    (hlim : Tendsto (frequency m) (𝓝[>] 0) (𝓝 ℓ)) :
    Tendsto (fun r => m (b * r) / m r) (𝓝[>] 0) (𝓝 (b ^ (3 + 2 * ℓ))) := by
  have hb1 : 0 < b + 1 := by linarith
  have hL : Tendsto (fun r => Real.log (m (b * r) / (b * r) ^ 3) - Real.log (m r / r ^ 3))
      (𝓝[>] 0) (𝓝 (2 * ℓ * Real.log b)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hη : 0 < ε / (2 * (|Real.log b| + 1)) := by positivity
    obtain ⟨ρ, hρ, hρδ, hρN⟩ := freqLimit_near hlim hδ hη
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / (b + 1) by positivity)] with r hr
    have hr0 : 0 < r := hr.1
    have hrlt : r * (b + 1) < ρ := (lt_div_iff₀ hb1).1 hr.2
    have hrρ : r ≤ ρ := by nlinarith
    have hbrρ : b * r ≤ ρ := by nlinarith
    have h := freqLimit_abs_log_sub_le (fun t ht htρ => hd t ht (htρ.trans hρδ))
      (fun t ht htρ => hpos t ht (htρ.trans hρδ)) hρN hr0 (mul_pos hb hr0) hrρ hbrρ
    rw [Real.log_mul hb.ne' hr0.ne', add_sub_cancel_right] at h
    rw [Real.dist_eq]
    have hfrac : |Real.log b| / (|Real.log b| + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have heq : 2 * (ε / (2 * (|Real.log b| + 1))) * |Real.log b| =
        ε * (|Real.log b| / (|Real.log b| + 1)) := by
      field_simp
    calc _ ≤ 2 * (ε / (2 * (|Real.log b| + 1))) * |Real.log b| := h
      _ = ε * (|Real.log b| / (|Real.log b| + 1)) := heq
      _ < ε := mul_lt_of_lt_one_right hε hfrac
  have hval : b ^ 3 * Real.exp (2 * ℓ * Real.log b) = b ^ (3 + 2 * ℓ) := by
    rw [Real.rpow_add hb, Real.rpow_def_of_pos hb (2 * ℓ), Real.rpow_ofNat,
      mul_comm (Real.log b)]
  rw [← hval]
  refine Tendsto.congr' ?_ (hL.rexp.const_mul (b ^ 3))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / (b + 1) by positivity)] with r hr
  have hr0 : 0 < r := hr.1
  have hrlt : r * (b + 1) < δ := (lt_div_iff₀ hb1).1 hr.2
  have hMr := hpos r hr0 (by nlinarith)
  have hMbr := hpos (b * r) (mul_pos hb hr0) (by nlinarith)
  rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  field_simp

/-! ## Passage to the limit along the sequence -/

section Sequence

variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- The frequency along a ground sequence is differentiable at every positive radius. -/
private theorem freqLimit_freq_hasDerivAt (G : GroundSequence M) (c : Phys) (j : ℕ) {t : ℝ}
    (ht : 0 < t) : ∃ D, HasDerivAt (G.freq c j) D t := by
  obtain ⟨D, hD, -⟩ := (G.ensemble j).hasDerivAt_frequency_gaussMass c ht
  exact ⟨D, hD⟩

/-- The Gaussian masses along the sequence converge to the Gaussian mass of the uniform
limit. -/
private theorem freqLimit_tendsto_mass (G : GroundSequence M) (c : Phys) {n : Cell → ℝ}
    (hcont : Continuous n) (hn : TendstoUniformly G.density n atTop) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => G.mass c j r) atTop (𝓝 (densityGaussMass Λ n c r)) := by
  refine (freqLimit_tendsto_integral (fun j => (G.isDensity j).1) hcont hn c
    (integrable_gaussKernel hr)).congr fun j => ?_
  rw [G.mass_eq_density c j hr]
  rfl

/-- The frequencies along the sequence converge to the frequency of the uniform limit at every
radius where the limit mass is positive. -/
private theorem freqLimit_tendsto_freq (G : GroundSequence M) (c : Phys) {n : Cell → ℝ}
    (hcont : Continuous n) (hn : TendstoUniformly G.density n atTop) {r : ℝ} (hr : 0 < r)
    (hpos : 0 < densityGaussMass Λ n c r) :
    Tendsto (fun j => G.freq c j r) atTop (𝓝 (frequency (densityGaussMass Λ n c) r)) := by
  rw [frequency_eq (freqLimit_hasDerivAt_densityGaussMass hcont c hr) hpos hr]
  have hmass' := freqLimit_tendsto_integral (Λ := Λ) (fun j => (G.isDensity j).1) hcont hn c
    (freqLimit_integrable_weight hr)
  refine (((hmass'.const_mul r).div ((freqLimit_tendsto_mass G c hcont hn hr).const_mul 2)
    (by linarith)).sub_const (3 / 2)).congr fun j => ?_
  have hj := G.mass_eq_density c j hr
  simp only [Pi.div_apply]
  rw [G.freq_eq_density c j hr, frequency_eq
    (freqLimit_hasDerivAt_densityGaussMass (G.isDensity j).1 c hr)
    (by rw [← hj]; exact G.mass_pos c j hr) hr, hj]

/-- `N_j(t) + 3C t` is nondecreasing on `(0, δ]` for `δ ≤ min r₁ 1`, under (D). -/
private theorem freqLimit_freq_mono (G : GroundSequence M) (c : Phys) (j : ℕ) {C r₁ δ : ℝ}
    (hC : 0 ≤ C) (hδr₁ : δ ≤ r₁) (hδ1 : δ ≤ 1)
    (hD : ∀ t, 0 < t → t ≤ r₁ → ∀ D : ℝ, HasDerivAt (G.freq c j) D t →
      -C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ δ) :
    G.freq c j r + 3 * C * r ≤ G.freq c j s + 3 * C * s := by
  refine freqLimit_le_of_deriv (f := G.freq c j) (δ := δ) (K := 3 * C)
    (fun t ht htδ => ?_) hr hrs hs
  obtain ⟨D, hDt⟩ := freqLimit_freq_hasDerivAt G c j ht
  refine ⟨D, hDt, ?_⟩
  have h1 := hD t ht (htδ.trans hδr₁) D hDt
  have h2 := freqLimit_logWeight_le ht (htδ.trans hδ1)
  have h3 : C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ C * 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hC
  linarith

end Sequence

/-! ## The limiting frequency -/

/-- **(F2) from the two bounds, with explicit constants.** Let `G` be a ground sequence under
the uniform `H²` bound whose densities converge uniformly to `n`. Suppose that eventually in
`j`, for `r ∈ (0, r₀]`, `N_j(r) ≤ N*` and `m r^{3 + 2N*} ≤ M_j(r)` (`m > 0`), and that
eventually in `j`, for `t ∈ (0, r₁]`, every derivative `D` of `N_j` at `t` satisfies
`-C - C t (1 + |log t|)^{8/5} ≤ D` (`C ≥ 0`). Then the frequency of the limit density has a
limit `ℓ ∈ [0, N*]` at `0⁺`, and `M(b r)/M(r) → b^{3 + 2ℓ}` for every `b > 0`. -/
theorem freqLimit_of_bounds {Λ : Lattice} {M : NeutralMotif Λ} (hH : GroundUniformH2 M)
    (G : GroundSequence M) (c : Phys) (n : Cell → ℝ) (hn : TendstoUniformly G.density n atTop)
    {Nstar r₀ m : ℝ} (hr₀ : 0 < r₀) (hm : 0 < m)
    (hF1 : ∀ᶠ j in atTop, (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r))
    {C r₁ : ℝ} (hC : 0 ≤ C) (hr₁ : 0 < r₁)
    (hD : ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₁ → ∀ D : ℝ, HasDerivAt (G.freq c j) D t →
      -C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D) :
    ∃ ℓ ≥ (0 : ℝ), ℓ ≤ Nstar ∧
      Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ) ∧
      ∀ b > (0 : ℝ), Tendsto (fun r => densityGaussMass Λ n c (b * r) / densityGaussMass Λ n c r)
        (𝓝[>] 0) (𝓝 (b ^ (3 + 2 * ℓ))) := by
  obtain ⟨B, -, hceilev⟩ := G.countBound_mass_le_cube hH
  have hcont : Continuous n := hn.continuous (Frequently.of_forall fun j => (G.isDensity j).1)
  have hn0 : ∀ x, 0 ≤ n x := fun x =>
    ge_of_tendsto' (hn.tendsto_at x) fun j => (G.isDensity j).2.1 x
  -- bounds of the limit mass and frequency on `(0, r₀]`
  have hpos : ∀ r, 0 < r → r ≤ r₀ → 0 < densityGaussMass Λ n c r := fun r hr hrr =>
    (mul_pos hm (Real.rpow_pos_of_pos hr _)).trans_le
      (ge_of_tendsto (freqLimit_tendsto_mass G c hcont hn hr) (hF1.mono fun j hj => hj.2 r hr hrr))
  have hceil : ∀ r, 0 < r → densityGaussMass Λ n c r ≤ B * (2 * Real.pi) ^ (3 / 2 : ℝ) * r ^ 3 :=
    fun r hr => le_of_tendsto (freqLimit_tendsto_mass G c hcont hn hr)
      (hceilev.mono fun j hj => hj c r hr)
  have hNle : ∀ r, 0 < r → r ≤ r₀ → frequency (densityGaussMass Λ n c) r ≤ Nstar :=
    fun r hr hrr => le_of_tendsto (freqLimit_tendsto_freq G c hcont hn hr (hpos r hr hrr))
      (hF1.mono fun j hj => hj.1 r hr hrr)
  -- a common small radius
  set δ := min (min r₀ r₁) 1 with hδdef
  have hδ : 0 < δ := lt_min (lt_min hr₀ hr₁) one_pos
  have hδr₀ : δ ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδr₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hdiff : ∀ t, 0 < t → t ≤ δ → DifferentiableAt ℝ (densityGaussMass Λ n c) t :=
    fun t ht _ => (freqLimit_hasDerivAt_densityGaussMass hcont c ht).differentiableAt
  have hposδ : ∀ t, 0 < t → t ≤ δ → 0 < densityGaussMass Λ n c t :=
    fun t ht htδ => hpos t ht (htδ.trans hδr₀)
  have hNge : ∀ t, 0 < t → t ≤ δ → -(3 / 2) ≤ frequency (densityGaussMass Λ n c) t :=
    fun t ht htδ => frequency_ge_neg_three_halves (freqLimit_hasDerivAt_densityGaussMass hcont c ht)
      (integral_nonneg fun x =>
        mul_nonneg (mul_nonneg (by positivity) (gaussKernel_pos t x).le) (hn0 _))
      (hposδ t ht htδ) ht
  -- `N(t) + 3 C t` is nondecreasing on `(0, δ]`
  have hmono : ∀ r s, 0 < r → r ≤ s → s ≤ δ →
      frequency (densityGaussMass Λ n c) r + 3 * C * r ≤
        frequency (densityGaussMass Λ n c) s + 3 * C * s := fun r s hr hrs hs =>
    le_of_tendsto_of_tendsto
      ((freqLimit_tendsto_freq G c hcont hn hr (hposδ r hr (hrs.trans hs))).add_const _)
      ((freqLimit_tendsto_freq G c hcont hn (hr.trans_le hrs) (hposδ s (hr.trans_le hrs) hs)).add_const
        _)
      (hD.mono fun j hj => freqLimit_freq_mono G c j hC hδr₁ hδ1 hj hr hrs hs)
  obtain ⟨ℓ, hlim⟩ := freqLimit_exists_tendsto hδ (by positivity) hNge hmono
  refine ⟨ℓ, freqLimit_nonneg hδ hdiff hposδ (fun t ht _ => hceil t ht) hlim, ?_, hlim,
    fun b hb => freqLimit_ratio hδ hb hdiff hposδ hlim⟩
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact hNle t ht.1 (ht.2.le.trans hδr₀)

/-- **(F2), from (F1) and (D).** Under the hypotheses of `limit_frequency_statement`,
with the conclusion of `frequency_ceiling_statement` (F1) and the derivative bound (D)
`N_j'(t) ≥ -C - C t (1 + |log t|)^{8/5}` as explicit hypotheses, the limiting frequency exists,
is nonnegative, and the Gaussian mass ratios of the limit density converge. -/
theorem limit_frequency_of_bounds {Λ : Lattice} (M : NeutralMotif Λ)
    (_hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (_hT : GroundUniformTagKinetic M)
    (c : Phys) (a : ℝ) (_ha : 0 < a) (_hsep : ChartSeparated M c a) (G : GroundSequence M)
    (_hanc : G.Anchored c (a / 96)) (n : Cell → ℝ) (hn : TendstoUniformly G.density n atTop)
    (hF1 : ∃ Nstar ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ →
        G.mass c j (s * r) ≤ s ^ (3 + 2 * Nstar) * G.mass c j r) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r))
    (hD : ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ → ∀ D : ℝ,
      HasDerivAt (G.freq c j) D t → -C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D) :
    ∃ ℓ ≥ (0 : ℝ), Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ) ∧
      ∀ b > (0 : ℝ), Tendsto (fun r => densityGaussMass Λ n c (b * r) / densityGaussMass Λ n c r)
        (𝓝[>] 0) (𝓝 (b ^ (3 + 2 * ℓ))) := by
  obtain ⟨Nstar, -, r₀, hr₀, m, hm, hev⟩ := hF1
  obtain ⟨C, hC, r₁, hr₁, hDev⟩ := hD
  obtain ⟨ℓ, hℓ, -, hlim, hratio⟩ := freqLimit_of_bounds hH G c n hn hr₀ hm
    (hev.mono fun j hj => ⟨hj.1, hj.2.2⟩) hC hr₁ hDev
  exact ⟨ℓ, hℓ, hlim, hratio⟩

end ThermalCrystals.Ground
