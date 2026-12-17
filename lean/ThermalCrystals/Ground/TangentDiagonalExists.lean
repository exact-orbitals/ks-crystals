import ThermalCrystals.Ground.SlotHarmonicBase
import ThermalCrystals.Ground.FrequencyBounds

/-!
# Existence of tangent diagonals (D1 and D2)

Let `G` be a ground sequence whose densities `n_j` converge uniformly to `n` on the primitive cell,
and write `M_u(r) = densityGaussMass Λ u c r = ∫ k_r(x) u(c + x) dx` and
`N_u(r) = frequency M_u r`, so that `G.freq c j = N_{n_j}` at positive radii
(`GroundSequence.freq_eq_density`).

* `freq_tendsto` (D1): `G.freq c j → N_n` locally uniformly on `(0, ∞)`.
* `exists_tangentDiagonal` (D2): with `ℓ` the limiting frequency of (F2) (`limit_frequency`),
  every radius sequence `r_i → 0⁺` has an index sequence `j_i → ∞` with
  `G.freq c (j i) (s * r i) → ℓ` for every `s > 0`, that is, a tangent diagonal.

Route for D1. On `[a, b] ⊂ (0, ∞)` the weights of the mass and of its radial derivative are
dominated by the integrable functions `k_b` and `(8/a) k_{4b}`
(`norm_gaussKernel_deriv_le`), so `|M_{n_j}(r) - M_n(r)|` and `|M'_{n_j}(r) - M'_n(r)|` are at
most `sup |n_j - n|` times a constant. The limit mass is at least `M_n(a) > 0` on `[a, b]` (the
limit density is continuous, nonnegative and positive somewhere, since its cell integral is
`M.q / Λ.vol`). With `N = r M'/(2M) - 3/2` (`frequency_eq`) this gives uniform convergence on
`[a, b]`, hence local uniform convergence on `(0, ∞)`.

Route for D2. For each `i` choose `j_i ≥ i` such that `|N_{j_i}(t) - N_n(t)| < 1/(i+1)` for
`t ∈ [r_i/(i+1), (i+1) r_i]` (D1 on this compact set). For fixed `s > 0`, eventually
`s r_i` lies in that interval, and `N_n(s r_i) → ℓ` because `s r_i → 0⁺`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology

namespace ThermalCrystals.Ground

open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative

variable {Λ : Lattice}

/-! ## Gaussian integrals of continuous cell functions -/

/-- A continuous cell function read from `c` against an integrable weight is integrable. -/
private theorem tangentDiag_integrable_mul {u : Cell → ℝ} (hu : Continuous u) (c : Phys)
    {w : Phys → ℝ} (hw : Integrable w) :
    Integrable fun x : Phys => w x * u (greenProjection Λ (c + x)) :=
  hw.mul_bdd
    (hu.measurable.comp ((measurable_liftId Λ).comp (measurable_const_add c))).aestronglyMeasurable
    (ae_of_all _ fun _ => ContinuousMap.norm_coe_le_norm (⟨u, hu⟩ : C(Cell, ℝ)) _)

/-- Two continuous cell functions at uniform distance at most `η`, integrated against a
nonnegative integrable weight, differ by at most `η ∫ w`. -/
private theorem tangentDiag_integral_sub_le {u v : Cell → ℝ} (hu : Continuous u)
    (hv : Continuous v) (c : Phys) {w : Phys → ℝ} (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    {η : ℝ} (huv : ∀ z, |u z - v z| ≤ η) :
    |(∫ x, w x * u (greenProjection Λ (c + x))) - ∫ x, w x * v (greenProjection Λ (c + x))| ≤
      η * ∫ x, w x := by
  rw [← integral_sub (tangentDiag_integrable_mul hu c hw) (tangentDiag_integrable_mul hv c hw),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.const_mul η) (ae_of_all _ fun x => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hw0 x), Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (huv _) (hw0 x)

/-- A continuous cell function bounded by `B`, integrated against a nonnegative integrable
weight, is at most `B ∫ w` in absolute value. -/
private theorem tangentDiag_abs_integral_le {u : Cell → ℝ} (hu : Continuous u) (c : Phys)
    {w : Phys → ℝ} (hw : Integrable w) (hw0 : ∀ x, 0 ≤ w x) {B : ℝ} (hB : ∀ z, |u z| ≤ B) :
    |∫ x, w x * u (greenProjection Λ (c + x))| ≤ B * ∫ x, w x := by
  have h := tangentDiag_integral_sub_le (Λ := Λ) hu continuous_const c hw hw0
    (v := fun _ => (0 : ℝ)) (η := B) fun z => by rw [sub_zero]; exact hB z
  simpa only [mul_zero, integral_zero, sub_zero] using h

/-- The Gaussian mass of a continuous nonnegative cell function that is positive at one point
is positive at every positive radius. -/
private theorem tangentDiag_mass_pos {u : Cell → ℝ} (hu : Continuous u) (hu0 : ∀ z, 0 ≤ u z)
    {z : Cell} (hz : 0 < u z) (c : Phys) {r : ℝ} (hr : 0 < r) :
    0 < densityGaussMass Λ u c r := by
  have hk : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
  have hf : Continuous fun x : Phys => gaussKernel r x * u (greenProjection Λ (c + x)) :=
    hk.mul (hu.comp ((greenProjection_openQuotient Λ).continuous.comp
      (continuous_const.add continuous_id)))
  obtain ⟨y, hy⟩ := (greenProjection_openQuotient Λ).surjective z
  rw [densityGaussMass, integral_pos_iff_support_of_nonneg
    (fun x => mul_nonneg (gaussKernel_pos r x).le (hu0 _))
    (integrable_gaussKernel_mul_density hu c hr)]
  refine hf.isOpen_support.measure_pos _ ⟨y - c, ?_⟩
  rw [Function.mem_support, add_sub_cancel, hy]
  exact (mul_pos (gaussKernel_pos r _) hz).ne'

/-- The frequency of the Gaussian mass of a continuous cell function at a radius where the mass
is positive: `N(r) = r M'(r) / (2 M(r)) - 3/2`. -/
private theorem tangentDiag_frequency_eq {u : Cell → ℝ} (hu : Continuous u) (c : Phys) {r : ℝ}
    (hr : 0 < r) (hpos : 0 < densityGaussMass Λ u c r) :
    frequency (densityGaussMass Λ u c) r =
      r * (∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * u (greenProjection Λ (c + x))) /
        (2 * densityGaussMass Λ u c r) - 3 / 2 :=
  frequency_eq (freqLimit_hasDerivAt_densityGaussMass hu c hr) hpos hr

/-- The weight of the radial derivative at `r ∈ [a, b]` is dominated by `(8/a) k_{4b}`. -/
private theorem tangentDiag_weight_le {a b r : ℝ} (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b)
    (x : Phys) : ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x ≤ 8 / a * gaussKernel (4 * b) x := by
  have hr : 0 < r := ha.trans_le har
  have h1 := norm_gaussKernel_deriv_le hr (s := r) ⟨by linarith, by linarith⟩ x
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussKernel_pos r x).le)] at h1
  refine h1.trans (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha har)
    (gaussKernel_mono (by positivity) (by linarith) x) (gaussKernel_pos _ _).le (by positivity))

/-- The weight of the radial derivative of the Gaussian mass is integrable. -/
private theorem tangentDiag_integrable_weight {r : ℝ} (hr : 0 < r) :
    Integrable fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x := by
  refine ((integrable_gaussKernel (show 0 < 4 * r by linarith)).const_mul (8 / r)).mono' ?_ ?_
  · exact (show Continuous fun x : Phys => ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x by
      unfold gaussKernel; fun_prop).aestronglyMeasurable
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (gaussKernel_pos r x).le)]
    exact tangentDiag_weight_le hr le_rfl le_rfl x

/-! ## The quotient estimate -/

/-- The difference of two frequencies `r D/(2M) - 3/2` from perturbed masses and derivatives. -/
private theorem tangentDiag_quot_le {r b Mj M Dj D μ η I₀ I₁ B : ℝ} (hr : 0 ≤ r) (hrb : r ≤ b)
    (hμ : 0 < μ) (hM : μ ≤ M) (hMj : μ / 2 ≤ Mj) (hη : 0 ≤ η) (hI₀ : 0 ≤ I₀) (hI₁ : 0 ≤ I₁)
    (hB : 0 ≤ B) (hdM : |Mj - M| ≤ η * I₀) (hdD : |Dj - D| ≤ η * I₁) (hD : |D| ≤ B * I₁) :
    |(r * D / (2 * M) - 3 / 2) - (r * Dj / (2 * Mj) - 3 / 2)| ≤
      η * (b * I₁ * (1 / μ + B * I₀ / μ ^ 2)) := by
  have hM0 : 0 < M := hμ.trans_le hM
  have hMj0 : 0 < Mj := by linarith
  have hid : (r * D / (2 * M) - 3 / 2) - (r * Dj / (2 * Mj) - 3 / 2) =
      r * (D * (Mj - M) - (Dj - D) * M) / (2 * M * Mj) := by
    field_simp
    ring
  have hnum : |D * (Mj - M) - (Dj - D) * M| ≤ B * I₁ * (η * I₀) + η * I₁ * M := by
    calc |D * (Mj - M) - (Dj - D) * M| ≤ |D * (Mj - M)| + |(Dj - D) * M| := abs_sub _ _
      _ = |D| * |Mj - M| + |Dj - D| * M := by rw [abs_mul, abs_mul, abs_of_pos hM0]
      _ ≤ B * I₁ * (η * I₀) + η * I₁ * M := by
        gcongr
  have hb : 0 ≤ b := hr.trans hrb
  have h1 : M ≤ 2 * M * Mj / μ := by
    rw [le_div_iff₀ hμ]
    nlinarith
  have h2 : 1 ≤ 2 * M * Mj / μ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hP : 0 ≤ η * b * I₁ := by positivity
  rw [hid, abs_div, abs_mul, abs_of_nonneg hr, abs_of_pos (by positivity : 0 < 2 * M * Mj),
    div_le_iff₀ (by positivity)]
  calc r * |D * (Mj - M) - (Dj - D) * M| ≤ b * (B * I₁ * (η * I₀) + η * I₁ * M) :=
        mul_le_mul hrb hnum (abs_nonneg _) hb
    _ = η * b * I₁ * (M + B * I₀) := by ring
    _ ≤ η * b * I₁ * (2 * M * Mj / μ + B * I₀ * (2 * M * Mj / μ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h1 ?_) hP
        have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hB hI₀)
        rwa [mul_one] at h3
    _ = η * (b * I₁ * (1 / μ + B * I₀ / μ ^ 2)) * (2 * M * Mj) := by
        field_simp

/-! ## D1: locally uniform convergence of the frequencies -/

section Sequence

variable {M : NeutralMotif Λ}

/-- The uniform limit of the densities of a ground sequence is positive somewhere: its cell
integral is `M.q / Λ.vol > 0`. -/
private theorem tangentDiag_exists_pos {G : GroundSequence M} {n : Cell → ℝ}
    (hn : TendstoUniformly G.density n atTop) : ∃ z, 0 < n z := by
  by_contra hcon
  push Not at hcon
  have h0 : ∫ x, n x ∂μcell ≤ 0 := integral_nonpos hcon
  have hq : (0 : ℝ) < M.q / Λ.vol := div_pos (by exact_mod_cast M.q_pos) (vol_pos Λ)
  rw [freqAnchor_limit_integral hn] at h0
  linarith

/-- **Uniform convergence of the frequencies on `[a, b]`**, `0 < a`: under uniform convergence
of the densities, `G.freq c j → frequency (densityGaussMass Λ n c)` uniformly on `[a, b]`. -/
theorem tangentDiag_freq_tendstoUniformlyOn (G : GroundSequence M) (n : Cell → ℝ)
    (hn : TendstoUniformly G.density n atTop) (c : Phys) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    TendstoUniformlyOn (fun j => G.freq c j) (frequency (densityGaussMass Λ n c)) atTop
      (Icc a b) := by
  have hcont := freqAnchor_limit_continuous hn
  have hn0 := freqAnchor_limit_nonneg hn
  obtain ⟨z, hz⟩ := tangentDiag_exists_pos hn
  have hb : 0 < b := ha.trans_le hab
  set I₀ : ℝ := ∫ x : Phys, gaussKernel b x
  set I₁ : ℝ := ∫ x : Phys, 8 / a * gaussKernel (4 * b) x
  set B : ℝ := ‖(⟨n, hcont⟩ : C(Cell, ℝ))‖
  set μ : ℝ := densityGaussMass Λ n c a
  have hμ : 0 < μ := tangentDiag_mass_pos hcont hn0 hz c ha
  have hI₀ : 0 ≤ I₀ := integral_nonneg fun x => (gaussKernel_pos _ _).le
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun x => mul_nonneg (by positivity) (gaussKernel_pos _ _).le
  have hB : 0 ≤ B := norm_nonneg _
  have hnB : ∀ y, |n y| ≤ B := fun y => by
    rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm (⟨n, hcont⟩ : C(Cell, ℝ)) y
  set K : ℝ := b * I₁ * (1 / μ + B * I₀ / μ ^ 2)
  have hK : 0 ≤ K := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η : ℝ := min (μ / (2 * I₀ + 1)) (ε / (K + 1))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hημ : η * (2 * I₀ + 1) ≤ μ := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hηε : η * (K + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [Metric.tendstoUniformly_iff.1 hn η hη] with j hj
  intro r hr
  have hr0 : 0 < r := ha.trans_le hr.1
  have hdiff : ∀ y, |G.density j y - n y| ≤ η := fun y => by
    have h := (hj y).le
    rwa [dist_comm, Real.dist_eq] at h
  have hcj := (G.isDensity j).1
  -- the masses
  have hk_le : ∫ x : Phys, gaussKernel r x ≤ I₀ :=
    integral_mono (integrable_gaussKernel hr0) (integrable_gaussKernel hb)
      fun x => gaussKernel_mono hr0 hr.2 x
  have hdM : |densityGaussMass Λ (G.density j) c r - densityGaussMass Λ n c r| ≤ η * I₀ :=
    (tangentDiag_integral_sub_le hcj hcont c (integrable_gaussKernel hr0)
      (fun x => (gaussKernel_pos r x).le) hdiff).trans
      (mul_le_mul_of_nonneg_left hk_le hη.le)
  have hMr : μ ≤ densityGaussMass Λ n c r := densityGaussMass_mono_radius hcont hn0 c ha hr.1
  have hMj : μ / 2 ≤ densityGaussMass Λ (G.density j) c r := by
    have := (abs_le.1 hdM).1
    nlinarith
  -- the radial derivatives
  have hw_le : ∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x ≤ I₁ :=
    integral_mono (tangentDiag_integrable_weight hr0)
      ((integrable_gaussKernel (by positivity)).const_mul _)
      fun x => tangentDiag_weight_le ha hr.1 hr.2 x
  have hw0 : ∀ x : Phys, 0 ≤ ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x := fun x =>
    mul_nonneg (by positivity) (gaussKernel_pos r x).le
  have hdD : |(∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x *
        G.density j (greenProjection Λ (c + x))) -
      ∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * n (greenProjection Λ (c + x))| ≤
      η * I₁ :=
    (tangentDiag_integral_sub_le hcj hcont c (tangentDiag_integrable_weight hr0) hw0
      hdiff).trans (mul_le_mul_of_nonneg_left hw_le hη.le)
  have hD : |∫ x : Phys, ‖x‖ ^ 2 / r ^ 3 * gaussKernel r x * n (greenProjection Λ (c + x))| ≤
      B * I₁ :=
    (tangentDiag_abs_integral_le hcont c (tangentDiag_integrable_weight hr0) hw0 hnB).trans
      (mul_le_mul_of_nonneg_left hw_le hB)
  -- the frequencies
  have hMjpos : 0 < densityGaussMass Λ (G.density j) c r := by linarith
  rw [G.freq_eq_density c j hr0, tangentDiag_frequency_eq hcj c hr0 hMjpos,
    tangentDiag_frequency_eq hcont c hr0 (hμ.trans_le hMr), Real.dist_eq]
  calc _ ≤ η * K := tangentDiag_quot_le hr0.le hr.2 hμ hMr hMj hη.le hI₀ hI₁ hB hdM hdD hD
    _ < ε := by nlinarith

/-- **D1, `freq_tendsto_statement`.** If the densities of a ground sequence converge uniformly
to `n`, the frequencies `G.freq c j` converge to the frequency of the Gaussian mass of `n`
locally uniformly on `(0, ∞)`. -/
theorem freq_tendsto (G : GroundSequence M) (n : Cell → ℝ)
    (hn : TendstoUniformly G.density n atTop) (c : Phys) :
    TendstoLocallyUniformlyOn (fun j => G.freq c j)
      (frequency (densityGaussMass Λ n c)) atTop (Ioi 0) := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_
  have hx0 : 0 < x := hx
  exact ⟨Icc (x / 2) (2 * x),
    mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)),
    tangentDiag_freq_tendstoUniformlyOn G n hn c (half_pos hx0) (by linarith)⟩

/-! ## D2: diagonal selection -/

/-- **Diagonal selection.** If the frequency of the Gaussian mass of the uniform limit `n` tends
to `ℓ` at `0⁺`, every radius sequence `r_i → 0⁺` carries a tangent diagonal with limit `ℓ`. -/
theorem tangentDiag_exists_of_limit (G : GroundSequence M) (n : Cell → ℝ)
    (hn : TendstoUniformly G.density n atTop) (c : Phys) {ℓ : ℝ}
    (hℓ : Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ)) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, G.TangentDiagonal c ℓ r j := by
  set N := frequency (densityGaussMass Λ n c)
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).1 (freq_tendsto G n hn c)
  have hev : ∀ i : ℕ, ∀ᶠ k in atTop, i ≤ k ∧
      ∀ t ∈ Icc (r i / ((i : ℝ) + 1)) (((i : ℝ) + 1) * r i),
        dist (N t) (G.freq c k t) < 1 / ((i : ℝ) + 1) := by
    intro i
    have hK : Icc (r i / ((i : ℝ) + 1)) (((i : ℝ) + 1) * r i) ⊆ Ioi 0 := fun t ht =>
      lt_of_lt_of_le (div_pos (hr i) (by positivity)) ht.1
    exact (eventually_ge_atTop i).and
      (Metric.tendstoUniformlyOn_iff.1 (hU _ hK isCompact_Icc) _ (by positivity))
  choose j hj using fun i => (hev i).exists
  refine ⟨j, tendsto_atTop_mono (fun i => (hj i).1) tendsto_id, hr, hr0, fun s hs => ?_⟩
  have hsr : Tendsto (fun i => s * r i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i => mul_pos hs (hr i)⟩
    simpa using hr0.const_mul s
  have hN : Tendsto (fun i => N (s * r i)) atTop (𝓝 ℓ) := hℓ.comp hsr
  obtain ⟨i₀, hi₀⟩ := exists_nat_gt (max s s⁻¹)
  have hsmall : ∀ᶠ i in atTop,
      ‖G.freq c (j i) (s * r i) - N (s * r i)‖ ≤ 1 / ((i : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop i₀] with i hi
    have hi' : (i₀ : ℝ) ≤ i := by exact_mod_cast hi
    have hs1 : s < (i : ℝ) + 1 := by linarith [le_max_left s s⁻¹]
    have hs2 : s⁻¹ < (i : ℝ) + 1 := by linarith [le_max_right s s⁻¹]
    have hs3 : 1 < s * ((i : ℝ) + 1) := by
      have h := mul_lt_mul_of_pos_left hs2 hs
      rwa [mul_inv_cancel₀ hs.ne'] at h
    have hri := hr i
    have hmem : s * r i ∈ Icc (r i / ((i : ℝ) + 1)) (((i : ℝ) + 1) * r i) := by
      constructor
      · rw [div_le_iff₀ (by positivity)]
        nlinarith
      · nlinarith
    have h := ((hj i).2 _ hmem).le
    rwa [dist_comm, dist_eq_norm] at h
  have hd : Tendsto (fun i => G.freq c (j i) (s * r i) - N (s * r i)) atTop (𝓝 0) :=
    squeeze_zero_norm' hsmall tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hN.add hd
  rw [add_zero] at h
  exact h.congr fun i => by ring

end Sequence

/-- **D2, `exists_tangentDiagonal_statement`.** Under the hypotheses of (F2), with `ℓ` the
limiting frequency of the uniform limit `n` (`limit_frequency`), every radius sequence
`r_i → 0⁺` carries a tangent diagonal: indices `j_i → ∞` with `G.freq c (j i) (s * r i) → ℓ`
for every `s > 0`. -/
theorem exists_tangentDiagonal {Λ : Lattice} (M : NeutralMotif Λ)
    (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M)
    (c : Phys) (a : ℝ) (ha : 0 < a) (hsep : ChartSeparated M c a) (G : GroundSequence M)
    (hanc : G.Anchored c (a / 96)) (n : Cell → ℝ) (hn : TendstoUniformly G.density n atTop) :
    ∃ ℓ ≥ (0 : ℝ), Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ) ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Tendsto r atTop (𝓝 0) →
        ∃ j : ℕ → ℕ, G.TangentDiagonal c ℓ r j := by
  obtain ⟨ℓ, hℓ0, hℓ, -⟩ := limit_frequency M hmom hH hT c a ha hsep G hanc n hn
  exact ⟨ℓ, hℓ0, hℓ, fun r hr hr0 => tangentDiag_exists_of_limit G n hn c hℓ hr hr0⟩

end ThermalCrystals.Ground
