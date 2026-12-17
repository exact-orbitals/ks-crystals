import ThermalCrystals.Ground.TheoremJPairCusp

/-!
# Theorem J, row 6: the u-term

Proof of `theoremJ_row6_statement`. Write `P = −c r² e^{−κr}` and
`D(y) = (1 − ζs/2) α·y − (1 − ζs) u·y`. Then
`Π₁(P·G) − forcing = P·(Π₁G − D) + (P·D − forcing)` with
* `Π₁G − D = o(T²)`: the pure `y` part is `O(s^{5/2})` by `theoremJ_pw1_pair_cusp` and the dipole
  cusps; the `ρ` parts are `o(r^{3/2}s^{1/2}) + o(r^{3/2})·O(s)` by the centred gain;
* `P·D − forcing = −c r²(e^{−κr} − 1 + κr)(α−u)·y + cζ r² s (e^{−κr} − 1)(α/2−u)·y = O(T⁵)`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology Asymptotics
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-! ## Transfer from `y` to the chart -/

theorem theoremJ_snd_isBigO {f : Phys → ℂ} {p : ℝ} (hp : 0 ≤ p)
    (h : f =O[𝓝 0] fun y => ‖y‖ ^ p) :
    (fun z : Chart d => f z.2) =O[𝓝 0] fun z => radius z ^ p := by
  have ht : Tendsto (fun z : Chart d => z.2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_snd.tendsto (0 : Chart d))
  refine (h.comp_tendsto ht).trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_))
  simp only [Function.comp, one_mul]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (theoremJ_snd_le_radius z) hp

theorem theoremJ_radius_rpow_mono {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) :
    (fun z : Chart d => radius z ^ p) =O[𝓝 0] fun z => radius z ^ q := by
  rcases eq_or_lt_of_le hqp with h | h
  · subst h; exact Asymptotics.isBigO_refl _ _
  · exact (theoremJ_radius_rpow_isLittleO hq h).isBigO

/-! ## `Π₁` of one pair-field component -/

theorem theoremJ_pairField_sub_isBigO {E : Fin 3 → Phys → ℝ} {E₀ : Fin 3 → ℝ}
    {H : Fin 3 → Fin 3 → ℝ} {Q : Fin 3 → Phys → ℝ} (hE : PairFieldExpansion E E₀ H Q) (i : Fin 3) :
    (fun y => ((E i y - E₀ i : ℝ) : ℂ)) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (1 : ℝ) := by
  obtain ⟨CQ, hCQ⟩ := hE.quad_bound
  have hlin : (fun y : Phys => ((-∑ j : Fin 3, H i j * y j : ℝ) : ℂ)) =O[𝓝 0]
      fun y => ‖y‖ ^ (1 : ℝ) := by
    have : ∀ y : Phys, ((-∑ j : Fin 3, H i j * y j : ℝ) : ℂ) =
        cornerParent_dipole (fun j => -(H i j : ℂ)) y := fun y => by
      rw [cornerParent_dipole_apply]; push_cast
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]; exact theoremJ_dipole_isBigO _
  have hQ : (fun y => ((Q i y : ℝ) : ℂ)) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (1 : ℝ) := by
    refine (Asymptotics.IsBigO.of_bound CQ (Eventually.of_forall fun y => ?_)).trans
      (theoremJ_ynorm_rpow_mono (p := 2) (by norm_num) (by norm_num))
    rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hCQ i y
  have hr : (fun y => ((E i y - (E₀ i - ∑ j : Fin 3, H i j * y j + Q i y) : ℝ) : ℂ))
      =O[𝓝 0] fun y : Phys => ‖y‖ ^ (1 : ℝ) := by
    refine (Asymptotics.IsBigO.of_norm_left ?_).trans
      (theoremJ_ynorm_rpow_mono (p := 3) (by norm_num) (by norm_num))
    exact (hE.remainder i).norm_left.congr_left fun y => (Complex.norm_real _).symm
  refine ((hlin.add hQ).add hr).congr_left fun y => ?_
  push_cast; ring

theorem theoremJ_pw1_pairField_isBigO {E : Fin 3 → Phys → ℝ} {E₀ : Fin 3 → ℝ}
    {H : Fin 3 → Fin 3 → ℝ} {Q : Fin 3 → Phys → ℝ} (hE : PairFieldExpansion E E₀ H Q) (i : Fin 3) :
    partialWave 1 (fun y => (E i y : ℂ)) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (1 : ℝ) := by
  have hpt : ∀ y, partialWave 1 (fun y => (E i y : ℂ)) y =
      partialWave 1 (fun y => ((E i y - E₀ i : ℝ) : ℂ)) y := fun y => by
    have heq : (fun y => (E i y : ℂ)) = fun y => (E₀ i : ℂ) + ((E i y - E₀ i : ℝ) : ℂ) := by
      funext y; push_cast; ring
    rw [heq, partialWave_add_of_integrable 1 (theoremJ_continuous_slice continuous_const ‖y‖)
      (theoremJ_continuous_slice (by have := hE.cont i; fun_prop) ‖y‖),
      partialWave_one_eq_zero_of_even _ (fun _ => rfl), zero_add]
  exact (partialWave_one_isBigO (theoremJ_pairField_sub_isBigO hE i)).congr_left
    fun y => (hpt y).symm

/-! ## The `ρ` parts -/

theorem theoremJ_centred_zero_isLittleO {f : Chart d → ℂ} (hf : CentredGain f) :
    (fun z : Chart d => f (z.1, 0)) =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) := by
  have ht : Tendsto (fun z : Chart d => ((z.1, 0) : Chart d)) (𝓝 0) (𝓝 0) := by
    have := (continuous_fst.prodMk continuous_const : Continuous fun z : Chart d =>
      ((z.1, (0 : Dim 1)) : Chart d)).tendsto 0
    exact this
  exact (hf.small.comp_tendsto ht).congr_right fun z => by simp

theorem theoremJ_mixed_isLittleO_two {f : Chart d → ℂ}
    (h : f =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ)) :
    f =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := h.trans_isBigO theoremJ_mixed_isBigO_two

/-- `Π₁ ρ = o(T²)` for a scalar with the centred gain. -/
theorem theoremJ_pi1_centred {L : ℝ} (hL : 0 < L) {ρ : Chart d → ℂ}
    (hc : ContinuousOn ρ (ball 0 L)) (hρ : CentredGain ρ) :
    chartPi1 ρ =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  set Fe : Chart d → ℂ := fun z => ρ (z.1, 0)
  have hFe : ContinuousOn Fe (ball 0 L) :=
    hc.comp (by fun_prop) fun z hz => theoremJ_fst_zero_mem_ball hz
  have hev : ∀ z ∈ ball (0 : Chart d) L, chartPi1 ρ z = chartPi1 (ρ - Fe) z := fun z hz =>
    chartPi1_eq_of_even_part (theoremJ_slice_integrable_of_continuousOn (hc.sub hFe) hz)
      (theoremJ_slice_integrable_of_continuousOn hFe hz) (fun y => rfl)
  refine theoremJ_isLittleO_congr_ball hL hev (theoremJ_mixed_isLittleO_two ?_)
  exact chartPi1_isLittleO (ySpherical_mixed _ _) hρ.holder

/-- `Π₁ [E_i(y) ρ] = o(T²)`. -/
theorem theoremJ_pi1_pair_centred {L : ℝ} (hL : 0 < L) {E : Fin 3 → Phys → ℝ} {E₀ : Fin 3 → ℝ}
    {H : Fin 3 → Fin 3 → ℝ} {Q : Fin 3 → Phys → ℝ} (hE : PairFieldExpansion E E₀ H Q) (i : Fin 3)
    {ρ : Chart d → ℂ} (hc : ContinuousOn ρ (ball 0 L)) (hρ : CentredGain ρ) :
    chartPi1 (fun z => (E i z.2 : ℂ) * ρ z) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  set A : Chart d → ℂ := fun z => (E i z.2 : ℂ) * (ρ z - ρ (z.1, 0))
  set B : Chart d → ℂ := fun z => ρ (z.1, 0) * (E i z.2 : ℂ)
  have hEc : Continuous fun z : Chart d => (E i z.2 : ℂ) := by have := hE.cont i; fun_prop
  have h0 : ContinuousOn (fun z : Chart d => ρ (z.1, 0)) (ball 0 L) :=
    hc.comp (by fun_prop) fun z hz => theoremJ_fst_zero_mem_ball hz
  have hAc : ContinuousOn A (ball 0 L) := hEc.continuousOn.mul (hc.sub h0)
  have hBc : ContinuousOn B (ball 0 L) := h0.mul hEc.continuousOn
  have hsplit : ∀ z ∈ ball (0 : Chart d) L,
      chartPi1 (fun z => (E i z.2 : ℂ) * ρ z) z = chartPi1 A z + chartPi1 B z := fun z hz => by
    have : (fun z : Chart d => (E i z.2 : ℂ) * ρ z) = fun z => A z + B z := by
      funext z; simp only [A, B]; ring
    rw [this, chartPi1_add_at (theoremJ_slice_integrable_of_continuousOn hAc hz)
      (theoremJ_slice_integrable_of_continuousOn hBc hz)]
  refine theoremJ_isLittleO_congr_ball hL hsplit (Asymptotics.IsLittleO.add ?_ ?_)
  · refine theoremJ_mixed_isLittleO_two (chartPi1_isLittleO (ySpherical_mixed _ _) ?_)
    have hb : (fun z : Chart d => (E i z.2 : ℂ)) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (hEc.tendsto 0).isBigO_one ℝ
    exact (hb.mul_isLittleO hρ.holder).congr_right fun z => one_mul _
  · have hB : chartPi1 B = fun z => ρ (z.1, 0) * chartPi1 (fun z : Chart d => (E i z.2 : ℂ)) z :=
      chartPi1_mul_left (fun X => ρ (X, 0)) _
    rw [hB]
    have h1 : chartPi1 (fun z : Chart d => (E i z.2 : ℂ)) =O[𝓝 0] fun z => radius z ^ (1 : ℝ) :=
      theoremJ_snd_isBigO (f := partialWave 1 (fun y => (E i y : ℂ))) (by norm_num)
        (theoremJ_pw1_pairField_isBigO hE i)
    have h2 : (fun z : Chart d => ρ (z.1, 0)) =o[𝓝 0] fun z => radius z ^ (3/2 : ℝ) := by
      refine (theoremJ_centred_zero_isLittleO hρ).trans_isBigO
        (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_))
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (theoremJ_fst_le_radius z) (by norm_num)
    have := (theoremJ_isLittleO_rpow_mul (p := 1) (q := 3/2) (by norm_num) h1 h2)
    refine ((this.congr_left fun z => mul_comm _ _).trans_isBigO
      (theoremJ_radius_rpow_mono (by norm_num) (by norm_num)))

/-! ## The exponential factor -/

theorem theoremJ_small_kappa_r (κ : ℝ) : ∀ᶠ z in 𝓝 (0 : Chart d), |κ * ‖z.1‖| ≤ 1 := by
  have hδ : 0 < 1 / (|κ| + 1) := by positivity
  filter_upwards [ball_mem_nhds (0 : Chart d) hδ] with z hz
  have hr : ‖z.1‖ < 1 / (|κ| + 1) := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp hz)
  rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  calc |κ| * ‖z.1‖ ≤ (|κ| + 1) * ‖z.1‖ := by nlinarith [norm_nonneg z.1]
    _ ≤ (|κ| + 1) * (1 / (|κ| + 1)) := by
        exact mul_le_mul_of_nonneg_left hr.le (by positivity)
    _ = 1 := by field_simp

theorem theoremJ_radius_pow_four (z : Chart d) : radius z ^ (4 : ℝ) = radius z ^ (4 : ℕ) := by
  norm_cast

theorem theoremJ_exp_rem_isBigO (κ : ℝ) :
    (fun z : Chart d => ((‖z.1‖ ^ 2 * (Real.exp (-κ * ‖z.1‖) - 1 + κ * ‖z.1‖) : ℝ) : ℂ))
      =O[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (κ ^ 2) ?_
  filter_upwards [theoremJ_small_kappa_r (d := d) κ] with z hz
  have hx : |(-κ * ‖z.1‖)| ≤ 1 := by rw [neg_mul, abs_neg]; exact hz
  have he := Real.abs_exp_sub_one_sub_id_le hx
  have hr := theoremJ_fst_le_radius z
  rw [Complex.norm_real, Real.norm_eq_abs, theoremJ_radius_pow_four,
    Real.norm_of_nonneg (by have := radius_nonneg z; positivity), abs_mul,
    abs_of_nonneg (by positivity)]
  have h1 : |Real.exp (-κ * ‖z.1‖) - 1 + κ * ‖z.1‖| ≤ κ ^ 2 * ‖z.1‖ ^ 2 := by
    have : Real.exp (-κ * ‖z.1‖) - 1 + κ * ‖z.1‖ = Real.exp (-κ * ‖z.1‖) - 1 - (-κ * ‖z.1‖) := by
      ring
    rw [this]; nlinarith [he]
  have hr4 : ‖z.1‖ ^ 4 ≤ radius z ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hr 4
  calc ‖z.1‖ ^ 2 * |Real.exp (-κ * ‖z.1‖) - 1 + κ * ‖z.1‖|
      ≤ ‖z.1‖ ^ 2 * (κ ^ 2 * ‖z.1‖ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = κ ^ 2 * ‖z.1‖ ^ 4 := by ring
    _ ≤ κ ^ 2 * radius z ^ 4 := mul_le_mul_of_nonneg_left hr4 (by positivity)

theorem theoremJ_exp_lin_isBigO (κ : ℝ) :
    (fun z : Chart d => ((‖z.1‖ ^ 2 * ‖z.2‖ * (Real.exp (-κ * ‖z.1‖) - 1) : ℝ) : ℂ))
      =O[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (2 * |κ|) ?_
  filter_upwards [theoremJ_small_kappa_r (d := d) κ] with z hz
  have hx : |(-κ * ‖z.1‖)| ≤ 1 := by rw [neg_mul, abs_neg]; exact hz
  have he := Real.abs_exp_sub_one_le hx
  have h1 : |Real.exp (-κ * ‖z.1‖) - 1| ≤ 2 * (|κ| * ‖z.1‖) := by
    calc |Real.exp (-κ * ‖z.1‖) - 1| ≤ 2 * |(-κ * ‖z.1‖)| := he
      _ = 2 * (|κ| * ‖z.1‖) := by rw [abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)]
  have hr := theoremJ_fst_le_radius z
  have hs := theoremJ_snd_le_radius z
  have hT := radius_nonneg z
  rw [Complex.norm_real, Real.norm_eq_abs, theoremJ_radius_pow_four,
    Real.norm_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
  calc ‖z.1‖ ^ 2 * ‖z.2‖ * |Real.exp (-κ * ‖z.1‖) - 1|
      ≤ ‖z.1‖ ^ 2 * ‖z.2‖ * (2 * (|κ| * ‖z.1‖)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * |κ| * (‖z.1‖ ^ 3 * ‖z.2‖) := by ring
    _ ≤ 2 * |κ| * (radius z ^ 3 * radius z) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr 3) hs (norm_nonneg _) (by positivity)
    _ = 2 * |κ| * radius z ^ 4 := by ring

theorem theoremJ_prefactor_isBigO (c κ : ℝ) :
    (fun z : Chart d => ((-c * ‖z.1‖ ^ 2 * Real.exp (-κ * ‖z.1‖) : ℝ) : ℂ))
      =O[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound (|c| * Real.exp 1) ?_
  filter_upwards [theoremJ_small_kappa_r (d := d) κ] with z hz
  have hr := theoremJ_fst_le_radius z
  have hT := radius_nonneg z
  have hexp : Real.exp (-κ * ‖z.1‖) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    have := neg_abs_le (κ * ‖z.1‖)
    nlinarith [abs_le.mp hz]
  rw [Complex.norm_real, Real.norm_eq_abs, show radius z ^ (2 : ℝ) = radius z ^ (2 : ℕ) by norm_cast,
    Real.norm_of_nonneg (by positivity), abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖z.1‖ ^ 2), abs_of_pos (Real.exp_pos _)]
  calc |c| * ‖z.1‖ ^ 2 * Real.exp (-κ * ‖z.1‖) ≤ |c| * radius z ^ 2 * Real.exp 1 := by
        gcongr
    _ = |c| * Real.exp 1 * radius z ^ 2 := by ring

/-! ## The algebra of the u-term -/

theorem theoremJ_row6_algebra (E₀ : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (hH : ∀ i j, H i j = H j i) (ψ : Fin 3 → Phys → ℂ) (βψ βφ : Fin 3 → Fin 3 → ℂ)
    (t₁ t₂ : ℝ) (y : Phys) :
    (∑ i : Fin 3, ((E₀ i : ℂ) * (t₁ • cornerParent_dipole (βψ i) y) -
        ((∑ j : Fin 3, H i j * y j : ℝ) : ℂ) * (t₂ • ψ i 0))) +
      ∑ a : Fin 3, t₁ • cornerParent_dipole (βφ a) y =
    t₁ • cornerParent_dipole (theoremJ_alpha E₀ βψ βφ) y -
      t₂ • cornerParent_dipole (theoremJ_u H ψ) y := by
  simp only [cornerParent_dipole_apply, theoremJ_alpha, theoremJ_u, Complex.real_smul,
    Fin.sum_univ_three]
  push_cast
  rw [hH 1 0, hH 2 0, hH 2 1]
  ring

theorem theoremJ_forcing_algebra (k : ℕ) (Z ζ : ℝ) (α u : Fin 3 → ℂ) (c κ : ℝ)
    (hc : c = (2*(k:ℝ)+3)⁻¹) (hκ : κ = Z/((k:ℝ)+2)) (z : Chart k) :
    ((-c * ‖z.1‖ ^ 2 * Real.exp (-κ * ‖z.1‖) : ℝ) : ℂ) *
        ((1 - ζ / 2 * ‖z.2‖ : ℝ) • cornerParent_dipole α z.2 -
          (1 - ζ * ‖z.2‖ : ℝ) • cornerParent_dipole u z.2) -
      cornerParent_forcing k Z ζ α u z =
    (-c : ℂ) * ((‖z.1‖ ^ 2 * (Real.exp (-κ * ‖z.1‖) - 1 + κ * ‖z.1‖) : ℝ) : ℂ) *
        cornerParent_dipole (α - u) z.2 +
      ((c * ζ : ℝ) : ℂ) * ((‖z.1‖ ^ 2 * ‖z.2‖ * (Real.exp (-κ * ‖z.1‖) - 1) : ℝ) : ℂ) *
        cornerParent_dipole ((1/2 : ℂ) • α - u) z.2 := by
  subst hc hκ
  simp only [cornerParent_forcing, cornerParent_dipole_apply, Complex.real_smul,
    Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-! ## Row 6 -/

theorem theoremJ_row6 : theoremJ_row6_statement := by
  intro k Z ζ L E E₀ H Q ψ φ βψ βφ ρψ ρφ hL hE hψ hφ hρψc hρψ hρφc hρφ c κ
  set α := theoremJ_alpha E₀ βψ βφ with hα
  set u := theoremJ_u H ψ with hu
  have hmul := chartPi1_mul_left (d := k)
    (fun X => ((-c * ‖X‖ ^ 2 * Real.exp (-κ * ‖X‖) : ℝ) : ℂ))
    (fun z => (∑ i : Fin 3, (E i z.2 : ℂ) * (ψ i z.2 + ρψ i z)) + ∑ a : Fin 3, (φ a z.2 + ρφ a z))
  beta_reduce at hmul
  rw [hmul]
  beta_reduce
  set G : Chart k → ℂ := fun z =>
    (∑ i : Fin 3, (E i z.2 : ℂ) * (ψ i z.2 + ρψ i z)) + ∑ a : Fin 3, (φ a z.2 + ρφ a z) with hG
  set P : Chart k → ℂ := fun z => ((-c * ‖z.1‖ ^ 2 * Real.exp (-κ * ‖z.1‖) : ℝ) : ℂ) with hP
  set Dy : Phys → ℂ := fun y => (1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole α y -
    (1 - ζ * ‖y‖ : ℝ) • cornerParent_dipole u y with hDy
  -- continuity of the pieces
  have hEc : ∀ i, Continuous fun z : Chart k => (E i z.2 : ℂ) := fun i => by
    have := hE.cont i; fun_prop
  have hψc : ∀ i, Continuous fun z : Chart k => ψ i z.2 := fun i => (hψ i).cont.comp continuous_snd
  have hφc : ∀ a, Continuous fun z : Chart k => φ a z.2 := fun a => (hφ a).cont.comp continuous_snd
  set A : Fin 3 → Chart k → ℂ := fun i z => (E i z.2 : ℂ) * ψ i z.2
  set B : Fin 3 → Chart k → ℂ := fun i z => (E i z.2 : ℂ) * ρψ i z
  set C : Fin 3 → Chart k → ℂ := fun a z => φ a z.2
  have hAc : ∀ i, ContinuousOn (A i) (ball 0 L) := fun i => ((hEc i).mul (hψc i)).continuousOn
  have hBc : ∀ i, ContinuousOn (B i) (ball 0 L) := fun i => (hEc i).continuousOn.mul (hρψc i)
  have hCc : ∀ a, ContinuousOn (C a) (ball 0 L) := fun a => (hφc a).continuousOn
  have si : ∀ {F : Chart k → ℂ}, ContinuousOn F (ball 0 L) → ∀ z ∈ ball (0 : Chart k) L,
      Integrable (fun ω : sphere (0 : Phys) 1 => F (z.1, ‖z.2‖ • (ω : Phys))) sphMeasure :=
    fun hF z hz => theoremJ_slice_integrable_of_continuousOn hF hz
  -- Π₁ G splits on the ball
  have hGsplit : ∀ z ∈ ball (0 : Chart k) L, chartPi1 G z =
      ((∑ i, partialWave 1 (fun y => (E i y : ℂ) * ψ i y) z.2) +
        ∑ a, partialWave 1 (φ a) z.2) +
      ((∑ i, chartPi1 (B i) z) + ∑ a, chartPi1 (ρφ a) z) := by
    intro z hz
    have hGeq : G = fun z => ((∑ i, A i z) + ∑ a, C a z) + ((∑ i, B i z) + ∑ a, ρφ a z) := by
      funext z
      simp only [hG, A, B, C, mul_add, Finset.sum_add_distrib]
      ring
    have iA := integrable_finsetSum Finset.univ fun i _ => si (hAc i) z hz
    have iB := integrable_finsetSum Finset.univ fun i _ => si (hBc i) z hz
    have iC := integrable_finsetSum Finset.univ fun a _ => si (hCc a) z hz
    have iD := integrable_finsetSum Finset.univ fun a _ => si (hρφc a) z hz
    rw [hGeq]
    rw [chartPi1_add_at (f := fun z => (∑ i, A i z) + ∑ a, C a z)
      (g := fun z => (∑ i, B i z) + ∑ a, ρφ a z) (iA.add iC) (iB.add iD)]
    rw [chartPi1_add_at (f := fun z => ∑ i, A i z) (g := fun z => ∑ a, C a z) iA iC,
      chartPi1_add_at (f := fun z => ∑ i, B i z) (g := fun z => ∑ a, ρφ a z) iB iD,
      chartPi1_finsetSum_at Finset.univ fun i _ => si (hAc i) z hz,
      chartPi1_finsetSum_at Finset.univ fun i _ => si (hBc i) z hz,
      chartPi1_finsetSum_at Finset.univ fun a _ => si (hCc a) z hz,
      chartPi1_finsetSum_at Finset.univ fun a _ => si (hρφc a) z hz]
    rfl
  -- the pure `y` part
  obtain ⟨CQ, hCQ⟩ := hE.quad_bound
  have hpure : (fun y => ((∑ i, partialWave 1 (fun y => (E i y : ℂ) * ψ i y) y) +
      ∑ a, partialWave 1 (φ a) y) - Dy y) =O[𝓝 0] fun y : Phys => ‖y‖ ^ (5/2 : ℝ) := by
    have hi : ∀ i, (fun y => partialWave 1 (fun x => (E i x : ℂ) * ψ i x) y -
        ((E₀ i : ℂ) * ((1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole (βψ i) y) -
          ((∑ j : Fin 3, H i j * y j : ℝ) : ℂ) * ((1 - ζ * ‖y‖ : ℝ) • ψ i 0)))
        =O[𝓝 0] fun y => ‖y‖ ^ (5/2 : ℝ) := fun i =>
      theoremJ_pw1_pair_cusp (hψ i) (hE.cont i) (hE.quad_even i) (fun y => hCQ i y)
        (hE.remainder i)
    have ha : ∀ a, (fun y => partialWave 1 (φ a) y -
        (1 - ζ / 2 * ‖y‖ : ℝ) • cornerParent_dipole (βφ a) y)
        =O[𝓝 0] fun y => ‖y‖ ^ (5/2 : ℝ) := fun a => (hφ a).dipole
    refine ((Asymptotics.IsBigO.fun_sum (s := Finset.univ) fun i _ => hi i).add
      (Asymptotics.IsBigO.fun_sum (s := Finset.univ) fun a _ => ha a)).congr_left fun y => ?_
    have halg := theoremJ_row6_algebra E₀ H hE.symm ψ βψ βφ (1 - ζ / 2 * ‖y‖) (1 - ζ * ‖y‖) y
    simp only [hDy]
    rw [← halg]
    simp only [Finset.sum_sub_distrib]
    ring
  -- Π₁G − D = o(T²)
  have hE1 : (fun z => chartPi1 G z - Dy z.2) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) := by
    have h1 : (fun z : Chart k => ((∑ i, partialWave 1 (fun y => (E i y : ℂ) * ψ i y) z.2) +
        ∑ a, partialWave 1 (φ a) z.2) - Dy z.2) =o[𝓝 0] fun z => radius z ^ (2 : ℝ) :=
      (theoremJ_snd_isBigO (by norm_num) hpure).trans_isLittleO
        (theoremJ_radius_rpow_isLittleO (by norm_num) (by norm_num))
    have h2 : (fun z => (∑ i, chartPi1 (B i) z) + ∑ a, chartPi1 (ρφ a) z)
        =o[𝓝 0] fun z => radius z ^ (2 : ℝ) :=
      (Asymptotics.IsLittleO.fun_sum fun i _ =>
        theoremJ_pi1_pair_centred hL hE i (hρψc i) (hρψ i)).add
      (Asymptotics.IsLittleO.fun_sum fun a _ => theoremJ_pi1_centred hL (hρφc a) (hρφ a))
    refine theoremJ_isLittleO_congr_ball hL (fun z hz => ?_) (h1.add h2)
    rw [hGsplit z hz]; ring
  -- P·(Π₁G − D) = o(T⁴)
  have hPE : (fun z => P z * (chartPi1 G z - Dy z.2)) =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    have := theoremJ_isLittleO_rpow_mul (by norm_num) (theoremJ_prefactor_isBigO (d := k) c κ) hE1
    convert this using 3; norm_num
  -- P·D − forcing = o(T⁴)
  have hPD : (fun z => P z * Dy z.2 - cornerParent_forcing k Z ζ α u z)
      =o[𝓝 0] fun z => radius z ^ (4 : ℝ) := by
    have hd1 := theoremJ_snd_isBigO (d := k) (by norm_num) (theoremJ_dipole_isBigO (α - u))
    have hd2 := theoremJ_snd_isBigO (d := k) (by norm_num)
      (theoremJ_dipole_isBigO ((1/2 : ℂ) • α - u))
    have t1 := theoremJ_isBigO_rpow_mul (by norm_num)
      ((theoremJ_exp_rem_isBigO (d := k) κ).const_mul_left (-c : ℂ)) hd1
    have t2 := theoremJ_isBigO_rpow_mul (by norm_num)
      ((theoremJ_exp_lin_isBigO (d := k) κ).const_mul_left ((c * ζ : ℝ) : ℂ)) hd2
    refine theoremJ_isLittleO_four_of_isBigO (p := 4 + 1) (by norm_num) ((t1.add t2).congr_left
      fun z => ?_)
    rw [theoremJ_forcing_algebra k Z ζ α u c κ rfl rfl z]
  refine theoremJ_isLittleO_congr_ball hL (fun z _ => ?_) (hPE.add hPD)
  simp only [hP]
  ring

end ThermalCrystals.Ground
