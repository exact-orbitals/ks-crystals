import ThermalCrystals.Ground.FrequencyEnergy
import ThermalCrystals.Ground.FrequencyCeiling
import ThermalCrystals.Ground.FrequencyLimit
import ThermalCrystals.Ground.FrequencyAnchor
import ThermalCrystals.Ground.FrequencyTails

/-!
# Assembly of the frequency ceiling (F1)–(F5) and the anchor, modulo `frequency_derivative_lower` (1)

The one hypothesis is `FrequencyDerivativeLowerInput`: the first conjunct of `frequency_derivative_lower` (the chart
weighted derivative lower bound of the Gaussian frequency) with its tail at the explicit rate
`exp(-(a/48)²/4/r²)`. The second conjunct (the stress tail) is `frequency_stress_tail`, and the
chart cutoff is the one of `exists_chartCutoff` (both in `FrequencyTails.lean`).

* `frequency_derivative_h8`: the hypothesis `h8` of `frequency_ceiling_of_derivative_lower`
  with the count radius `a/24` and the tail rate `(a/96)²/2`.
* `frequency_ceiling_of_input` (F1), `anchor_of_input`,
  `limit_frequency_of_input` (F2), `frequency_form_lower_of_input` (F3),
  `count_ball_of_input` (F4), `pole_moment_of_input` (F5).

The Hardy step (6) is redone at the chart scale: `freqAsm_pole_hardy` gives
`∫ k_r n/|x|² ≤ 4 (E_r + C e^{-(a/96)²/(2r²)} (q + cellKinetic))` for `r ≤ a/48` at every size
`l ≥ L₀(Λ, a)`, with a bump equal to `1` on `B_{a/48}` inside one Hardy chart of the supercell.
This puts every error of (7) and (8) at a rate depending on `a` only, as `h8` requires
(`κ ≥ (a/96)²/2`). Prop N (`nuclear_form_lower`) holds on `B_{a/24}` at large sizes, which makes
the shifted stress at the constant `D/a²` nonnegative there; the weighted form term is then
dropped for (8), (D) and (F5), and kept on a ball `B_{At} ⊆ B_{a/48}` for (F3).
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

open private GroundCell.freqEnergy_pole_core freqEnergy_exists_bump freqEnergy_inv_sq_mul_exp_le
  freqEnergy_moment_algebra GroundCell.freqEnergy_measurable_countForm
  from ThermalCrystals.Ground.FrequencyEnergy

/-! ## The input: `frequency_derivative_lower` (1) -/

/-- **The input `frequency_derivative_lower` (1).** The first conjunct of `frequency_derivative_lower_statement`, with the tail rate made explicit: the error is
`ε = C₁ exp(-(a/48)²/4/r²) (q + cellKinetic)` instead of `∃ κ > 0, … exp(-κ/r²) …`. With the
chart weight `ω = k_r χ₀(·/(a/24))`, for every derivative value `D` of the Gaussian frequency at
`r`: `D ≥ (2r/M) (∫ ω S - C (1+a)/a² ∫ ω C - ε)`. The second conjunct (the stress tail) is the
proved `frequency_stress_tail` (`FrequencyTails.lean`). -/
def FrequencyDerivativeLowerInput : Prop :=
  ∀ χ₀ : Phys → ℝ, ChartCutoff 1 χ₀ →
  ∃ C ≥ (0 : ℝ), ∀ {Λ : Lattice} {a : ℝ}, 0 < a → ∃ C₁ ≥ (0 : ℝ), ∃ L₀ : ℕ,
    ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys),
    ChartSeparated M c a → ∀ r : ℝ, 0 < r → r ≤ a →
      let S := Λ.supercell l hl
      let m := (E.gaussMass c r).toReal
      let wt : Phys → ℝ := fun x => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)
      let ε := C₁ * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)
      ∀ D : ℝ, HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r →
        2 * r / m * ((∫ x, wt x * E.rellichStress (greenProjection S (c + x)))
          - C * (1 + a) / a ^ 2 * (∫ x, wt x * E.chartCount c a (c + x)) - ε) ≤ D

/-! ## The Hardy step with an explicit tail rate -/

/-- **Gaussian tail with the explicit rate `R²/4`.** Outside `B_R`, the Gaussian of width
`r ∈ (0, R]` against the lifted column density plus
tag kinetic density is at most `C exp(-(R²/4)/r²) (M.q + cellKinetic)`, with `C` depending on
the lattice and `R` only. -/
theorem freqAsm_gauss_tail (Λ : Lattice) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ l (hl : 1 ≤ l) {M : NeutralMotif Λ} (E : GroundCell M l hl) (c : Phys)
      (r : ℝ), 0 < r → r ≤ R →
      ∫ x in {x : Phys | R ≤ ‖x‖}, gaussKernel r x *
          (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) ≤
        C * Real.exp (-(R ^ 2 / 4) / r ^ 2) * (M.q + E.cellKinetic) := by
  refine ⟨primitiveGaussConst Λ (2 * R), primitiveGaussConst_nonneg Λ _,
    fun l hl M E c r hr hrR => ?_⟩
  have hd : Measurable fun x => ‖E.column x‖ₑ ^ 2 :=
    E.column_stronglyMeasurable.eNorm.pow_const 2
  let F : Cell → ℝ≥0∞ := fun x => ‖E.column x‖ₑ ^ 2 + ∑ a : Fin 3, ‖E.columnGrad a x‖ₑ ^ 2
  have hF : Measurable F := hd.add E.measurable_columnGrad_sq
  have hinv : PrimitiveInvariant Λ l hl F := by
    intro t ht g hg
    have h1 := E.primitiveInvariant_density t ht g hg
    have h2 := E.primitiveInvariant_kinetic t ht g hg
    beta_reduce at h1 h2
    have hm1 : Measurable fun x => g (x + t) * ‖E.column x‖ₑ ^ 2 :=
      (hg.comp (measurable_add_const t)).mul hd
    have hm2 : Measurable fun x => g x * ‖E.column x‖ₑ ^ 2 := hg.mul hd
    simp only [F, mul_add]
    rw [lintegral_add_left hm1, lintegral_add_left hm2, h1, h2]
  have hmass : ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, F θ ∂cellMeasure (Λ.supercell l hl) =
      ENNReal.ofReal (M.q + E.cellKinetic) := by
    change ENNReal.ofReal (((l : ℝ) ^ 3)⁻¹) * ∫⁻ θ, (‖E.column θ‖ₑ ^ 2 +
      ∑ a : Fin 3, ‖E.columnGrad a θ‖ₑ ^ 2) ∂cellMeasure (Λ.supercell l hl) = _
    rw [lintegral_add_left hd, mul_add, E.density_tile_mass,
      E.kinetic_tile_mass, ENNReal.ofReal_add (Nat.cast_nonneg _) E.cellKinetic_nonneg]
  have hbound := setLIntegral_gauss_tail_le Λ l hl hF hinv c hr hrR
  rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg (primitiveGaussConst_nonneg Λ _)
    (Real.exp_pos _).le)] at hbound
  have hρ : Measurable fun y => E.rellichDensity y + E.rellichKinetic y :=
    E.measurable_rellichDensity.add E.measurable_rellichKinetic
  have hmeas : Measurable fun x : Phys => gaussKernel r x *
      (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) :=
    (by unfold gaussKernel; fun_prop : Measurable fun x : Phys => gaussKernel r x).mul
      (hρ.comp ((measurable_liftId _).comp (measurable_const.add measurable_id)))
  have heq : ∫ x in {x : Phys | R ≤ ‖x‖}, gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) =
      (∫⁻ x in {x : Phys | R ≤ ‖x‖}, ENNReal.ofReal (gaussKernel r x *
        (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y)
          (c + x))).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => mul_nonneg
      (gaussKernel_pos r x).le (add_nonneg (E.rellichDensity_nonneg _)
        (E.rellichKinetic_nonneg _))) hmeas.aestronglyMeasurable
  rw [heq]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg
    (primitiveGaussConst_nonneg Λ _) (Real.exp_pos _).le)
    (add_nonneg (Nat.cast_nonneg _) E.cellKinetic_nonneg)) (le_trans (le_of_eq ?_) hbound)
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (gaussKernel_pos r x).le]
  congr 1
  change ENNReal.ofReal (E.rellichDensity _ + E.rellichKinetic _) = F _
  rw [ENNReal.ofReal_add (E.rellichDensity_nonneg _) (E.rellichKinetic_nonneg _),
    E.ofReal_rellichDensity, E.ofReal_rellichKinetic]

/-- **Large charts from some size on.** For every radius `ρ` there is a size `L₀` such that for
`l ≥ L₀` every closed ball of radius `ρ` lies in one fundamental chart of `Λ.supercell l hl`
(the chart coordinates of the supercell are those of `Λ` divided by `l`). -/
theorem freqAsm_chart (Λ : Lattice) (ρ : ℝ) :
    ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ c : Phys,
      ∃ b, closedBall c ρ ⊆ hardyChartRegion (Λ.supercell l hl) b := by
  let T := (Matrix.toLin' Λ.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  have hT (v : Phys) : T v = toCoord Λ v := rfl
  refine ⟨⌈2 * ‖T‖ * |ρ|⌉₊ + 1, fun l hl hle c => ?_⟩
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hlbig : 2 * ‖T‖ * |ρ| < l := by
    have h1 := Nat.le_ceil (2 * ‖T‖ * |ρ|)
    have h2 : ((⌈2 * ‖T‖ * |ρ|⌉₊ + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast hle
    push_cast at h2
    linarith
  have sc (v : Phys) : toCoord S v = (l : ℝ)⁻¹ • toCoord Λ v := by
    have h := toCoord_supercell_fromCoord Λ l hl (toCoord S v)
    rw [fromCoord_toCoord] at h
    rw [h, smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
  refine ⟨toCoord S c - fun _ => 1 / 2, fun y hy => ?_⟩
  refine ⟨toCoord S y, fun k => ?_, fromCoord_toCoord S y⟩
  have hd : ‖y - c‖ ≤ ρ := by rw [← dist_eq_norm]; exact hy
  have key : |toCoord S y k - toCoord S c k| < 1 / 2 := by
    have e : toCoord S y k - toCoord S c k = (l : ℝ)⁻¹ * T (y - c) k := by
      rw [sc, sc, map_sub, hT, hT]
      simp [mul_sub]
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hl0)]
    have h1 : |T (y - c) k| ≤ ‖T‖ * ‖y - c‖ :=
      (norm_le_pi_norm (T (y - c)) k).trans (T.le_opNorm _)
    have h2 : ‖T‖ * ‖y - c‖ ≤ ‖T‖ * |ρ| :=
      mul_le_mul_of_nonneg_left (hd.trans (le_abs_self ρ)) (norm_nonneg _)
    rw [inv_mul_eq_div, div_lt_iff₀ hl0]
    linarith
  rw [abs_lt] at key
  simp only [Pi.sub_apply, mem_Ioc]
  constructor <;> linarith

/-- **The explicit tail rate `(a/96)²/2`.** For `l ≥ L₀(Λ, a)` the ball
`B_{a/24}(c)` lies in one chart of the supercell (`freqAsm_chart`); the Hardy step at that chart
scale (`GroundCell.freqEnergy_pole_core` of `FrequencyEnergy.lean`) has its tail outside
`B_{a/48}`, of rate `(a/48)²/4` (`freqAsm_gauss_tail`), halved to `(a/96)²/2` when the factor
`1/r²` of the bump gradient is absorbed. For `0 < r ≤ a/48`:
`∫ k_r n/‖x‖² ≤ 4 (E(r) + C exp(-(a/96)²/(2 r²)) (q + cellKinetic))`. -/
theorem freqAsm_pole_hardy (Λ : Lattice) {a : ℝ} (ha : 0 < a) :
    ∃ C ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {M : NeutralMotif Λ}
      (E : GroundCell M l hl) (c : Phys) (r : ℝ), 0 < r → r ≤ a / 48 →
      ∫ x : Phys, gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2 ≤
        4 * (E.gaussEnergy c r +
          C * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + E.cellKinetic)) := by
  set ρ := a / 24 with hρdef
  have hρ : 0 < ρ := by positivity
  obtain ⟨L₀, hchart⟩ := freqAsm_chart Λ ρ
  obtain ⟨ψ, G', hG', hψs, hψ0, hψ1, hψin, hψout, hdG⟩ := freqEnergy_exists_bump hρ
  obtain ⟨Ct, hCt, htail⟩ := freqAsm_gauss_tail Λ (ρ / 2)
  set κt := (ρ / 2) ^ 2 / 4 with hκtdef
  have hκt : 0 < κt := by positivity
  set B₀ := 12 * (G' + G' ^ 2) + 4 / ρ ^ 2 with hB₀
  set B₁ := 12 * G' * ρ with hB₁
  have hB₀0 : 0 ≤ B₀ := by positivity
  have hB₁0 : 0 ≤ B₁ := by positivity
  have hrate : -((a / 96) ^ 2 / 2) = -(κt / 2) := by rw [hκtdef, hρdef]; ring
  refine ⟨(B₀ + 2 * B₁ / κt) * Ct / 4, by positivity, L₀,
    fun l hl hle M E c r hr hrr => ?_⟩
  rw [hrate]
  obtain ⟨b, hb⟩ := hchart l hl hle c
  have hcore := (GroundCell.freqEnergy_pole_core E c b hρ hG' hr hψs hψ0 hψ1 hψin hψout hdG hb).2
  have hrr' : r ≤ ρ / 2 := by rw [hρdef]; linarith
  have ht := htail l hl E c r hr hrr'
  set IA := ∫ x in {x : Phys | ρ / 2 ≤ ‖x‖}, gaussKernel r x *
    (Λ.supercell l hl).lift (fun y => E.rellichDensity y + E.rellichKinetic y) (c + x) with hIA
  have hq : (0 : ℝ) ≤ M.q + E.cellKinetic := by
    have := E.cellKinetic_nonneg; positivity
  have hIA0 : 0 ≤ IA := setIntegral_nonneg (measurableSet_le measurable_const measurable_norm)
    fun x _ => mul_nonneg (gaussKernel_pos r x).le
      (add_nonneg (E.rellichDensity_nonneg _) (E.rellichKinetic_nonneg _))
  have hcoef : 4 * (3 * (G' + G' ^ 2 + G' * ρ / r ^ 2)) + 4 / ρ ^ 2 =
      B₀ + B₁ * (1 / r ^ 2) := by
    rw [hB₀, hB₁]; ring
  rw [hcoef] at hcore
  have he1 : Real.exp (-κt / r ^ 2) ≤ Real.exp (-(κt / 2) / r ^ 2) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have he2 := freqEnergy_inv_sq_mul_exp_le hκt hr
  have hX : (B₀ + B₁ * (1 / r ^ 2)) * IA ≤
      (B₀ + 2 * B₁ / κt) * Ct * Real.exp (-(κt / 2) / r ^ 2) * (M.q + E.cellKinetic) := by
    have h1 : (B₀ + B₁ * (1 / r ^ 2)) * IA ≤
        (B₀ + B₁ * (1 / r ^ 2)) * (Ct * Real.exp (-κt / r ^ 2) * (M.q + E.cellKinetic)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have h2 : (B₀ + B₁ * (1 / r ^ 2)) * Real.exp (-κt / r ^ 2) ≤
        (B₀ + 2 * B₁ / κt) * Real.exp (-(κt / 2) / r ^ 2) := by
      have := mul_le_mul_of_nonneg_left he2 hB₁0
      have := mul_le_mul_of_nonneg_left he1 hB₀0
      have e : (B₀ + 2 * B₁ / κt) * Real.exp (-(κt / 2) / r ^ 2) =
          B₀ * Real.exp (-(κt / 2) / r ^ 2) + B₁ * (2 / κt * Real.exp (-(κt / 2) / r ^ 2)) := by
        ring
      rw [e]
      nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hCt hq)
    nlinarith
  nlinarith

/-! ## One ensemble: the derivative bound with the shifted stress kept -/

/-- The chart weight vanishes off `B_{a/24}`. -/
private theorem freqAsm_cutoff_zero {a : ℝ} (ha : 0 < a) {χ₀ : Phys → ℝ}
    (hχout : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0) {x : Phys} (hx : a / 24 ≤ ‖x‖) :
    χ₀ ((a / 24)⁻¹ • x) = 0 := by
  have hR : 0 < a / 24 := by positivity
  apply hχout
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div, le_div_iff₀ hR,
    one_mul]
  exact hx

/-- The chart weight is the full Gaussian on `B_{a/48}`. -/
private theorem freqAsm_cutoff_one {a : ℝ} (ha : 0 < a) {χ₀ : Phys → ℝ}
    (hχone : ∀ x, ‖x‖ ≤ 1 / 2 → χ₀ x = 1) {x : Phys} (hx : ‖x‖ ≤ a / 48) :
    χ₀ ((a / 24)⁻¹ • x) = 1 := by
  have hR : 0 < a / 24 := by positivity
  apply hχone
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_eq_div, div_le_iff₀ hR]
  linarith

/-- The algebra of the core bound: (1) of `frequency_derivative_lower` with `∫ ω S = P - Z ∫ ω n/‖x‖ - K ∫ ω C`,
`∫ ω n/‖x‖ ≤ J`, `∫ ω C ≤ Q` and the pole moment bound for `r J/M`. -/
private theorem freqAsm_core_algebra {m r P Wn WC J Q Z K C₂ ε H D h WS : ℝ} (hm : 0 < m)
    (hr : 0 < r) (hZ : 0 ≤ Z) (hK : 0 ≤ K) (hC₂ : 0 ≤ C₂)
    (hsplit : WS = P - Z * Wn - K * WC) (hWn : Wn ≤ J) (hWC : WC ≤ Q)
    (hpole : r * J / m ≤ Real.sqrt 2 * Real.sqrt h + 8 * Z * r +
      2 * r * (1 + (2 * K * Q + 2 * ε + H) / m))
    (hD : 2 * r / m * (WS - C₂ * WC - ε) ≤ D) :
    2 * r / m * P - 2 * Real.sqrt 2 * Z * Real.sqrt h
      - r * (16 * Z ^ 2 + 4 * Z + (8 * Z * K + 2 * K + 2 * C₂) * (Q / m)
        + ((8 * Z + 2) * ε + 4 * Z * H) / m) ≤ D := by
  have i2 : r * Wn / m ≤ r * J / m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWn hr.le) hm.le
  have i3 : r * WC / m ≤ r * Q / m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hWC hr.le) hm.le
  have i4 := mul_le_mul_of_nonneg_left (i2.trans hpole) hZ
  have i5 := mul_le_mul_of_nonneg_left i3 (add_nonneg hK hC₂)
  subst hsplit
  simp only [div_eq_mul_inv] at *
  linarith

section Core

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

/-- The integrands of the chart weight `ω = k_r χ₀(·/(a/24))` against the stress, the count,
the pole density `n/‖x‖` and the shifted stress are integrable. -/
theorem GroundCell.freqAsm_integrable_weight (E : GroundCell M l hl) (c : Phys) (a K : ℝ)
    {r : ℝ} (hr : 0 < r) {χ₀ : Phys → ℝ} (hχc : Continuous χ₀) (hχ0 : ∀ x, 0 ≤ χ₀ x)
    (hχ1 : ∀ x, χ₀ x ≤ 1) :
    Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) ∧
    Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.chartCount c a (c + x)) ∧
    Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖)) ∧
    Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.shiftedStress c a K (c + x)) := by
  have hkc : Continuous fun x : Phys => gaussKernel r x := by unfold gaussKernel; fun_prop
  have hχa : Continuous fun x : Phys => χ₀ ((a / 24)⁻¹ • x) :=
    hχc.comp (continuous_const_smul _)
  have hb : ∀ᵐ x : Phys, ‖χ₀ ((a / 24)⁻¹ • x)‖ ≤ 1 := ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hχ0 _)]; exact hχ1 _
  have iS : Integrable (fun x : Phys => gaussKernel r x *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) :=
    integrable_gauss_mul_lift (Λ.supercell l hl) c hr zero_le_one (φ := gaussKernel r) hkc
      (fun x => by rw [abs_of_pos (gaussKernel_pos r x), one_mul])
      (h := E.rellichStress) E.integrable_rellichStress_μcell
  have iC := E.freqEnergy_integrable_chartCount c a hr
  have iJ := (E.freqEnergy_integrable_pole c hr).1
  have w1 := iS.bdd_mul hχa.aestronglyMeasurable hb
  have w2 := iC.bdd_mul hχa.aestronglyMeasurable hb
  have w3 := iJ.bdd_mul hχa.aestronglyMeasurable hb
  have v1 : Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) :=
    w1.congr (ae_of_all _ fun x => by ring)
  have v2 : Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      E.chartCount c a (c + x)) :=
    w2.congr (ae_of_all _ fun x => by ring)
  have v3 : Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
      (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖)) :=
    w3.congr (ae_of_all _ fun x => by ring)
  refine ⟨v1, v2, v3, ((v1.add (v3.const_mul (centreCharge M c))).add
    (v2.const_mul K)).congr (ae_of_all _ fun x => ?_)⟩
  simp only [GroundCell.shiftedStress, add_sub_cancel_left, Pi.add_apply]
  ring

/-- **(7) at one ensemble, with the stress tail bounded by `ε`.** Prop N in the form
`-K C ≤ S + Z n/‖x‖` on `B_{a/24}`, a Hardy bound `∫ k_r n/‖x‖² ≤ 4 (E(r) + H)` and
`|∫ (k_r - ω) S| ≤ ε` give `r J/M ≤ √2 √(N + 3/2) + 8 Z r + 2 r (1 + (2 K Q + 2 ε + H)/M)`. -/
theorem GroundCell.freqAsm_pole_moment (E : GroundCell M l hl) (c : Phys)
    {a K ε H r : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hH : 0 ≤ H) (hr : 0 < r)
    {χ₀ : Phys → ℝ} (hχc : Continuous χ₀) (hχ0 : ∀ x, 0 ≤ χ₀ x) (hχ1 : ∀ x, χ₀ x ≤ 1)
    (hχout : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (hN : ∀ᵐ x : Phys, ‖x‖ < a / 24 → -K * E.chartCount c a (c + x) ≤
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c / ‖x‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)))
    (hHardy : ∫ x : Phys, gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2 ≤
        4 * (E.gaussEnergy c r + H))
    (hT : |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| ≤ ε) :
    r * (∫ x : Phys, gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) /
        (E.gaussMass c r).toReal ≤
      Real.sqrt 2 * Real.sqrt (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) +
        8 * centreCharge M c * r +
        2 * r * (1 + (2 * K * (∫ x in ball (0 : Phys) (a / 24),
            gaussKernel r x * E.chartCount c a (c + x)) + 2 * ε + H) /
          (E.gaussMass c r).toReal) := by
  have hm : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have hQ : 0 ≤ ∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x) :=
    setIntegral_nonneg measurableSet_ball fun x _ =>
      mul_nonneg (gaussKernel_pos r x).le (countForm_nonneg _ _)
  have hTa := abs_nonneg (∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
    E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))
  have hKQ := mul_nonneg hK hQ
  have hE := E.freqEnergy_energy_le c ha hK hr hχc hχ0 hχ1 hχout hN
  have hCS := (E.freqEnergy_integrable_pole c hr).2.2
  have h7 := freqEnergy_moment_algebra hm hr (E.freqEnergy_frequency_add_nonneg c hr)
    (centreCharge_nonneg M c) (by linarith) hCS hHardy hE
  refine h7.trans ?_
  have hs := (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith : 2 * K *
      (∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) +
      2 * |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| + H ≤
      2 * K * (∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) +
        2 * ε + H) hm.le)).trans (Ground.freqCeiling_sqrt_le (div_nonneg (by linarith) hm.le))
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 * r)
  linarith

/-- **The derivative bound at one ensemble, with the shifted stress kept.** From (1) and (2) of
`frequency_derivative_lower` at one ensemble (`hD`, `hT`, any count coefficient `C₂ ≥ 0` and error `ε`), Prop N with
coefficient `K` on `B_{a/24}` (`hN`) and the Hardy bound with error `H`:
`2r/M ∫ ω S_K - 2√2 Z √(N + 3/2) - r (16 Z² + 4 Z + (8 Z K + 2 K + 2 C₂) Q/M
  + ((8 Z + 2) ε + 4 Z H)/M) ≤ D`, where `S_K = GroundCell.shiftedStress c a K` and
`Q = ∫_{B_{a/24}} k_r C`. -/
theorem GroundCell.freqAsm_derivative_core (E : GroundCell M l hl) (c : Phys)
    {a K C₂ ε H r D : ℝ} (ha : 0 < a) (hK : 0 ≤ K) (hC₂ : 0 ≤ C₂) (hH : 0 ≤ H) (hr : 0 < r)
    {χ₀ : Phys → ℝ} (hχc : Continuous χ₀) (hχ0 : ∀ x, 0 ≤ χ₀ x) (hχ1 : ∀ x, χ₀ x ≤ 1)
    (hχout : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (hN : ∀ᵐ x : Phys, ‖x‖ < a / 24 → -K * E.chartCount c a (c + x) ≤
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c / ‖x‖ * E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)))
    (hHardy : ∫ x : Phys, gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ ^ 2 ≤
        4 * (E.gaussEnergy c r + H))
    (hT : |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| ≤ ε)
    (hD : 2 * r / (E.gaussMass c r).toReal *
        ((∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))
          - C₂ * (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x))
          - ε) ≤ D) :
    2 * r / (E.gaussMass c r).toReal *
        (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.shiftedStress c a K (c + x))
      - 2 * Real.sqrt 2 * centreCharge M c *
          Real.sqrt (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2)
      - r * (16 * centreCharge M c ^ 2 + 4 * centreCharge M c
          + (8 * centreCharge M c * K + 2 * K + 2 * C₂) *
            ((∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) /
              (E.gaussMass c r).toReal)
          + ((8 * centreCharge M c + 2) * ε + 4 * centreCharge M c * H) /
              (E.gaussMass c r).toReal) ≤ D := by
  have hm : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  obtain ⟨iS, iC, iJ, iP⟩ := E.freqAsm_integrable_weight c a K hr hχc hχ0 hχ1
  have iJ' := (E.freqEnergy_integrable_pole c hr).1
  have iCk := E.freqEnergy_integrable_chartCount c a hr
  have hsplit : (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))) =
      (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.shiftedStress c a K (c + x))
        - centreCharge M c * (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖))
        - K * ∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x) := by
    have e : (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
        E.shiftedStress c a K (c + x)) = fun x => (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c * (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖))) +
        K * (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x)) := by
      funext x
      simp only [GroundCell.shiftedStress, add_sub_cancel_left]
      ring
    have i1 : Integrable (fun x : Phys => gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c * (gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
          (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖))) :=
      iS.add (iJ.const_mul _)
    rw [e, integral_add i1 (iC.const_mul _), integral_add iS (iJ.const_mul _),
      integral_const_mul, integral_const_mul]
    ring
  have hWn : (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
        (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖)) ≤
      ∫ x : Phys, gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ := by
    refine integral_mono iJ iJ' fun x => ?_
    have h0 : 0 ≤ gaussKernel r x *
        E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖ :=
      div_nonneg (mul_nonneg (gaussKernel_pos r x).le (E.rellichDensity_nonneg _))
        (norm_nonneg _)
    have e : gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
        (E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) =
        χ₀ ((a / 24)⁻¹ • x) * (gaussKernel r x *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) := by ring
    rw [e]
    exact mul_le_of_le_one_left h0 (hχ1 _)
  have hWC : (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x)) ≤
      ∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x) := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono iC (iCk.indicator measurableSet_ball) fun x => ?_
    have hC0 : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
    have hk0 := (gaussKernel_pos r x).le
    by_cases hx : x ∈ ball (0 : Phys) (a / 24)
    · rw [indicator_of_mem hx]
      have e : gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x) =
          χ₀ ((a / 24)⁻¹ • x) * (gaussKernel r x * E.chartCount c a (c + x)) := by ring
      rw [e]
      exact mul_le_of_le_one_left (mul_nonneg hk0 hC0) (hχ1 _)
    · rw [indicator_of_notMem hx, freqAsm_cutoff_zero ha hχout
        (by rw [mem_ball_zero_iff, not_lt] at hx; exact hx)]
      simp
  have hpole := E.freqAsm_pole_moment c ha hK hH hr hχc hχ0 hχ1 hχout hN hHardy hT
  exact freqAsm_core_algebra hm hr (centreCharge_nonneg M c) hK hC₂ hsplit hWn hWC hpole hD

/-- The chart weight against a shifted stress that is a.e. nonnegative on `B_{a/24}` has a
nonnegative integral. -/
private theorem GroundCell.freqAsm_weight_nonneg (E : GroundCell M l hl) (c : Phys)
    {a K r : ℝ} (ha : 0 < a) {χ₀ : Phys → ℝ} (hχ0 : ∀ x, 0 ≤ χ₀ x)
    (hχout : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (hpos : ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x)) :
    0 ≤ ∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.shiftedStress c a K (c + x) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hpos] with x hx
  by_cases hxr : ‖x‖ < a / 24
  · exact mul_nonneg (mul_nonneg (gaussKernel_pos r x).le (hχ0 _)) (hx hxr)
  · rw [freqAsm_cutoff_zero ha hχout (not_lt.mp hxr), mul_zero, zero_mul]
    exact le_rfl

/-- The count density is integrable on every ball about the centre. -/
private theorem GroundCell.freqAsm_integrableOn_chartCount (E : GroundCell M l hl) (c : Phys)
    (a : ℝ) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    IntegrableOn (fun x : Phys => E.chartCount c a (c + x)) (ball (0 : Phys) ρ) := by
  have iC := E.freqEnergy_integrable_chartCount c a hr
  have hmC : Measurable fun x : Phys => E.chartCount c a (c + x) :=
    (GroundCell.freqEnergy_measurable_countForm E (measurableSet_radialCoreBall _ _ _)).comp
      ((PhysicalSpectator.measurable_greenProjection _).comp (measurable_const_add c))
  refine ((iC.const_mul (Real.exp (ρ ^ 2 / (2 * r ^ 2)))).integrableOn).mono'
    hmC.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [mem_ball_zero_iff] at hx
  have hC0 : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
  rw [Real.norm_of_nonneg hC0]
  have hk : 1 ≤ Real.exp (ρ ^ 2 / (2 * r ^ 2)) * gaussKernel r x := by
    unfold gaussKernel
    rw [← Real.exp_add]
    apply Real.one_le_exp
    have hx2 : ‖x‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg x]
    rw [neg_div, ← sub_eq_add_neg, sub_nonneg]
    exact div_le_div_of_nonneg_right hx2 (by positivity)
  calc E.chartCount c a (c + x) = 1 * E.chartCount c a (c + x) := (one_mul _).symm
    _ ≤ (Real.exp (ρ ^ 2 / (2 * r ^ 2)) * gaussKernel r x) * E.chartCount c a (c + x) :=
        mul_le_mul_of_nonneg_right hk hC0
    _ = Real.exp (ρ ^ 2 / (2 * r ^ 2)) * (gaussKernel r x * E.chartCount c a (c + x)) := by ring

/-- **The form term on a small ball.** If the shifted stress with coefficient `K' ≥ K` is a.e.
nonnegative on `B_{a/24}` and `A t ≤ a/48`, then
`e^{-A²/2} ∫_{B_{At}} S_K ≤ ∫ ω S_{K'}`, `ω = k_t χ₀(·/(a/24))`. -/
private theorem GroundCell.freqAsm_ball_le (E : GroundCell M l hl) (c : Phys) {a t A K K' : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hAt : A * t ≤ a / 48) (hKK : K ≤ K')
    {χ₀ : Phys → ℝ} (hχc : Continuous χ₀) (hχ0 : ∀ x, 0 ≤ χ₀ x) (hχ1 : ∀ x, χ₀ x ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 / 2 → χ₀ x = 1) (hχout : ∀ x, 1 ≤ ‖x‖ → χ₀ x = 0)
    (hpos : ∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K' (c + x)) :
    Real.exp (-(A ^ 2) / 2) * ∫ x in ball (0 : Phys) (A * t), E.shiftedStress c a K (c + x) ≤
      ∫ x : Phys, gaussKernel t x * χ₀ ((a / 24)⁻¹ • x) * E.shiftedStress c a K' (c + x) := by
  have hB : MeasurableSet (ball (0 : Phys) (A * t)) := measurableSet_ball
  have hin : ∀ x ∈ ball (0 : Phys) (A * t), ‖x‖ < a / 24 := fun x hx => by
    rw [mem_ball_zero_iff] at hx; linarith
  have hposB : ∀ᵐ x ∂(volume.restrict (ball (0 : Phys) (A * t))),
      0 ≤ E.shiftedStress c a K' (c + x) := by
    filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae hpos] with x hxB hx
    exact hx (hin x hxB)
  have h1 : (∫ x in ball (0 : Phys) (A * t), E.shiftedStress c a K (c + x)) ≤
      ∫ x in ball (0 : Phys) (A * t), E.shiftedStress c a K' (c + x) := by
    by_cases hI : IntegrableOn (fun x => E.shiftedStress c a K (c + x)) (ball (0 : Phys) (A * t))
    · have iCB := E.freqAsm_integrableOn_chartCount c a ht (A * t)
      have hC0 : 0 ≤ ∫ x in ball (0 : Phys) (A * t), E.chartCount c a (c + x) :=
        setIntegral_nonneg hB fun x _ => countForm_nonneg _ _
      have e : (∫ x in ball (0 : Phys) (A * t), E.shiftedStress c a K' (c + x)) =
          (∫ x in ball (0 : Phys) (A * t), E.shiftedStress c a K (c + x)) +
            (K' - K) * ∫ x in ball (0 : Phys) (A * t), E.chartCount c a (c + x) := by
        rw [← integral_const_mul, ← integral_add hI (iCB.const_mul _)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [GroundCell.shiftedStress]
        ring
      rw [e]
      have := mul_nonneg (sub_nonneg.2 hKK) hC0
      linarith
    · rw [integral_undef hI]
      exact setIntegral_nonneg_of_ae_restrict hposB
  have iP := (E.freqAsm_integrable_weight c a K' ht hχc hχ0 hχ1).2.2.2
  have h2 : Real.exp (-(A ^ 2) / 2) *
      (∫ x in ball (0 : Phys) (A * t), E.shiftedStress c a K' (c + x)) ≤
      ∫ x : Phys, gaussKernel t x * χ₀ ((a / 24)⁻¹ • x) * E.shiftedStress c a K' (c + x) := by
    rw [← integral_const_mul, ← integral_indicator hB]
    refine integral_mono_of_nonneg ?_ iP ?_
    · filter_upwards [hpos] with x hx
      by_cases hxB : x ∈ ball (0 : Phys) (A * t)
      · rw [indicator_of_mem hxB]
        exact mul_nonneg (Real.exp_pos _).le (hx (hin x hxB))
      · simp [indicator_of_notMem hxB]
    · filter_upwards [hpos] with x hx
      by_cases hxB : x ∈ ball (0 : Phys) (A * t)
      · rw [indicator_of_mem hxB]
        have hx0 := hx (hin x hxB)
        have hxn : ‖x‖ < A * t := by rwa [mem_ball_zero_iff] at hxB
        rw [freqAsm_cutoff_one ha hχone (by linarith), mul_one]
        refine mul_le_mul_of_nonneg_right ?_ hx0
        unfold gaussKernel
        apply Real.exp_le_exp.2
        have hx2 : ‖x‖ ^ 2 ≤ (A * t) ^ 2 := by nlinarith [norm_nonneg x]
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      · rw [indicator_of_notMem hxB]
        by_cases hxr : ‖x‖ < a / 24
        · exact mul_nonneg (mul_nonneg (gaussKernel_pos t x).le (hχ0 _)) (hx hxr)
        · rw [freqAsm_cutoff_zero ha hχout (not_lt.mp hxr), mul_zero, zero_mul]
  have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(A ^ 2) / 2)).le
  linarith

end Core

/-! ## From one ensemble to every large size -/

/-- The two error comparisons: the `frequency_derivative_lower` error at rate `(a/48)²/4` and the Hardy error at rate
`(a/96)²/2` are both bounded by one multiple of `exp(-(a/96)²/(2r²)) (q + cellKinetic)`. -/
private theorem freqAsm_err_le {Z A CH e₇ e₉ q : ℝ} (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hCH : 0 ≤ CH)
    (he : e₇ ≤ e₉) (he₉ : 0 ≤ e₉) (hq : 0 ≤ q) :
    (8 * Z + 2) * (A * e₇ * q) + 4 * Z * (CH * e₉ * q) ≤
        ((8 * Z + 2) * A + 4 * Z * CH + 2 * A + CH) * e₉ * q ∧
      2 * (A * e₇ * q) + CH * e₉ * q ≤
        ((8 * Z + 2) * A + 4 * Z * CH + 2 * A + CH) * e₉ * q := by
  have p := mul_le_mul_of_nonneg_right he hq
  have p1 := mul_le_mul_of_nonneg_left p (by positivity : (0 : ℝ) ≤ (8 * Z + 2) * A)
  have p2 := mul_le_mul_of_nonneg_left p (by positivity : (0 : ℝ) ≤ 2 * A)
  have n1 : 0 ≤ (2 * A + CH) * (e₉ * q) := by positivity
  have n2 : 0 ≤ ((8 * Z + 2) * A + 4 * Z * CH) * (e₉ * q) := by positivity
  constructor <;> linarith

/-- **The core at every large size.** With `KN = D/a²` (the constant of Prop N) and constants
`C₂, C₁` depending on the cutoff, the lattice, the motif, the centre and `a`, for every
`K ≥ KN`, every size `l ≥ L₀`, every ensemble and every `0 < r ≤ a/48`:
the shifted stress `S + Z n/‖x‖ + K C` is a.e. nonnegative on `B_{a/24}` (Prop N);
the pole moment bound (7) holds with all errors at the rate `(a/96)²/2`; and the derivative
bound of `GroundCell.freqAsm_derivative_core` holds with those errors. -/
private theorem freqAsm_size_core (hFDL : FrequencyDerivativeLowerInput) {χ₀ : Phys → ℝ}
    (hχ₀ : ChartCutoff 1 χ₀) {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (a : ℝ)
    (ha : 0 < a) (hsep : ChartSeparated M c a) :
    ∃ KN ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ L₀ : ℕ, ∀ K, KN ≤ K →
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (r : ℝ), 0 < r → r ≤ a / 48 →
        (∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ E.shiftedStress c a K (c + x)) ∧
        r * (∫ x : Phys, gaussKernel r x *
            E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) / ‖x‖) /
            (E.gaussMass c r).toReal ≤
          Real.sqrt 2 * Real.sqrt (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2) +
            8 * centreCharge M c * r +
            2 * r * (1 + 2 * K * ((∫ x in ball (0 : Phys) (a / 24),
                gaussKernel r x * E.chartCount c a (c + x)) / (E.gaussMass c r).toReal)
              + C₁ * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + E.cellKinetic) /
                (E.gaussMass c r).toReal) ∧
        ∀ D : ℝ, HasDerivAt (frequency fun s => (E.gaussMass c s).toReal) D r →
          2 * r / (E.gaussMass c r).toReal * (∫ x : Phys, gaussKernel r x *
              χ₀ ((a / 24)⁻¹ • x) * E.shiftedStress c a K (c + x))
            - 2 * Real.sqrt 2 * centreCharge M c *
                Real.sqrt (frequency (fun s => (E.gaussMass c s).toReal) r + 3 / 2)
            - r * (16 * centreCharge M c ^ 2 + 4 * centreCharge M c
              + (8 * centreCharge M c * K + 2 * K + 2 * C₂) *
                ((∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * E.chartCount c a (c + x)) /
                  (E.gaussMass c r).toReal)
              + C₁ * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + E.cellKinetic) /
                (E.gaussMass c r).toReal) ≤ D := by
  obtain ⟨Cf, hCf, hF⟩ := hFDL χ₀ hχ₀
  obtain ⟨C₁f, hC₁f, L₁, hL₁⟩ := hF ha
  obtain ⟨C₁t, hC₁t, L₄, hL₄⟩ := frequency_stress_tail χ₀ hχ₀ ha
  obtain ⟨DN, hDN, hNf⟩ := nuclear_form_lower
  obtain ⟨L₂, hL₂⟩ := hNf ha
  obtain ⟨CH, hCH, L₃, hL₃⟩ := freqAsm_pole_hardy Λ ha
  have hZ0 : 0 ≤ centreCharge M c := centreCharge_nonneg M c
  have hχc : Continuous χ₀ := hχ₀.smooth.continuous
  have hχ0 : ∀ x, 0 ≤ χ₀ x := hχ₀.freqTail_nonneg
  have hχ1 : ∀ x, χ₀ x ≤ 1 := hχ₀.freqTail_le_one zero_le_one
  have hA : 0 ≤ C₁f + C₁t := add_nonneg hC₁f hC₁t
  refine ⟨DN / a ^ 2, by positivity, Cf * (1 + a) / a ^ 2, by positivity,
    (8 * centreCharge M c + 2) * (C₁f + C₁t) + 4 * centreCharge M c * CH + 2 * (C₁f + C₁t) + CH,
    by positivity, max (max L₁ L₄) (max L₂ L₃), fun K hK l hl hle E r hr hra => ?_⟩
  have hle1 : L₁ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle
  have hle4 : L₄ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle
  have hle2 : L₂ ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle
  have hle3 : L₃ ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hra' : r ≤ a := by linarith
  have hm : 0 < (E.gaussMass c r).toReal :=
    ENNReal.toReal_pos (E.gaussMass_pos c r).ne' (E.gaussMass_lt_top c hr).ne
  have hq : (0 : ℝ) ≤ M.q + E.cellKinetic := by have := E.cellKinetic_nonneg; positivity
  -- Prop N with the coefficient `K`
  have hNx : ∀ᵐ x : Phys, ‖x‖ < a / 24 → -K * E.chartCount c a (c + x) ≤
      E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)) +
        centreCharge M c / ‖x‖ *
          E.rellichDensity (greenProjection (Λ.supercell l hl) (c + x)) := by
    filter_upwards [(measurePreserving_add_left (volume : Measure Phys) c).quasiMeasurePreserving.ae
      (hL₂ l hl hle2 E)] with x hx hxR
    have e : c + x - c = x := add_sub_cancel_left c x
    have h3 := (hx c hsep (by rw [e]; exact hxR)).2
    rw [e] at h3
    have hC0 : 0 ≤ E.chartCount c a (c + x) := countForm_nonneg _ _
    have := mul_le_mul_of_nonneg_right hK hC0
    linarith
  -- the errors
  have he : Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) ≤ Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) (by positivity))
  have he₇ := (Real.exp_pos (-(a / 48) ^ 2 / 4 / r ^ 2)).le
  have he₉ := (Real.exp_pos (-((a / 96) ^ 2 / 2) / r ^ 2)).le
  obtain ⟨E1, E2⟩ := freqAsm_err_le hZ0 hA hCH he he₉ hq
  have hH0 : 0 ≤ CH * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + E.cellKinetic) := by
    positivity
  have hHardy := hL₃ l hl hle3 E c r hr hra
  have hT : |∫ x : Phys, (gaussKernel r x - gaussKernel r x * χ₀ ((a / 24)⁻¹ • x)) *
        E.rellichStress (greenProjection (Λ.supercell l hl) (c + x))| ≤
      (C₁f + C₁t) * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic) := by
    have h := hL₄ l hl hle4 E c hsep r hr hra'
    dsimp only at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₁f) he₇) hq
  refine ⟨?_, ?_, fun D hD => ?_⟩
  · filter_upwards [hNx] with x hx hxr
    have h := hx hxr
    simp only [GroundCell.shiftedStress, add_sub_cancel_left]
    linarith
  · have hpole := E.freqAsm_pole_moment c ha hK0 hH0 hr hχc hχ0 hχ1 hχ₀.zero hNx hHardy hT
    have e : (2 * K * (∫ x in ball (0 : Phys) (a / 24),
          gaussKernel r x * E.chartCount c a (c + x)) +
        2 * ((C₁f + C₁t) * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)) +
        CH * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + E.cellKinetic)) /
          (E.gaussMass c r).toReal =
        2 * K * ((∫ x in ball (0 : Phys) (a / 24),
          gaussKernel r x * E.chartCount c a (c + x)) / (E.gaussMass c r).toReal) +
        (2 * ((C₁f + C₁t) * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)) +
          CH * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + E.cellKinetic)) /
            (E.gaussMass c r).toReal := by ring
    rw [e] at hpole
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right E2 hm.le)
      (by positivity : (0 : ℝ) ≤ 2 * r)
    linarith
  · have h1 := hL₁ l hl hle1 E c hsep r hr hra'
    dsimp only at h1
    have h1' := h1 D hD
    have hD' : 2 * r / (E.gaussMass c r).toReal *
        ((∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
            E.rellichStress (greenProjection (Λ.supercell l hl) (c + x)))
          - Cf * (1 + a) / a ^ 2 *
            (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) * E.chartCount c a (c + x))
          - (C₁f + C₁t) * Real.exp (-(a / 48) ^ 2 / 4 / r ^ 2) * (M.q + E.cellKinetic)) ≤ D := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1'
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC₁t : C₁f ≤ C₁f + C₁t) he₇) hq
      linarith
    have hcore := E.freqAsm_derivative_core c ha hK0 (by positivity) hH0 hr hχc hχ0 hχ1
      hχ₀.zero hNx hHardy hT hD'
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right E1 hm.le) hr.le
    linarith

/-- The core along a ground sequence (`freqAsm_size_core` at the sizes of the sequence). -/
private theorem freqAsm_seq_core (hFDL : FrequencyDerivativeLowerInput) {χ₀ : Phys → ℝ}
    (hχ₀ : ChartCutoff 1 χ₀) {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (a : ℝ)
    (ha : 0 < a) (hsep : ChartSeparated M c a) (G : GroundSequence M) :
    ∃ KN ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∀ K, KN ≤ K →
      ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ a / 48 →
        (∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ (G.ensemble j).shiftedStress c a K (c + x)) ∧
        r * (∫ x : Phys, gaussKernel r x * (G.ensemble j).rellichDensity
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖) /
            G.mass c j r ≤
          Real.sqrt 2 * Real.sqrt (G.freq c j r + 3 / 2) + 8 * centreCharge M c * r +
            2 * r * (1 + 2 * K * ((∫ x in ball (0 : Phys) (a / 24),
                gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j r)
              + C₁ * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) *
                (M.q + (G.ensemble j).cellKinetic) / G.mass c j r) ∧
        ∀ D : ℝ, HasDerivAt (G.freq c j) D r →
          2 * r / G.mass c j r * (∫ x : Phys, gaussKernel r x * χ₀ ((a / 24)⁻¹ • x) *
              (G.ensemble j).shiftedStress c a K (c + x))
            - 2 * Real.sqrt 2 * centreCharge M c * Real.sqrt (G.freq c j r + 3 / 2)
            - r * (16 * centreCharge M c ^ 2 + 4 * centreCharge M c
              + (8 * centreCharge M c * K + 2 * K + 2 * C₂) *
                ((∫ x in ball (0 : Phys) (a / 24),
                  gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j r)
              + C₁ * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) *
                (M.q + (G.ensemble j).cellKinetic) / G.mass c j r) ≤ D := by
  obtain ⟨KN, hKN, C₂, hC₂, C₁, hC₁, L₀, hcore⟩ := freqAsm_size_core hFDL hχ₀ M c a ha hsep
  refine ⟨KN, hKN, C₂, hC₂, C₁, hC₁, fun K hK => ?_⟩
  filter_upwards [G.size_tendsto.eventually_ge_atTop L₀] with j hj
  exact hcore K hK (G.size j) (G.size_pos j) hj (G.ensemble j)

/-! ## (8), (F1) and the anchor -/

/-- **The hypothesis `h8` of `frequency_ceiling_of_derivative_lower`**, with
the count radius `ρ = a/24` and the tail rate `κ = (a/96)²/2`, from `hFDL`,
`frequency_stress_tail`, `GroundCell.freqEnergy_energy_le`, the Hardy step
`freqAsm_pole_hardy`, Prop N on the chart ball (`nuclear_form_lower`) and `√x ≤ 1 + x`. The chart
cutoff is the one of `exists_chartCutoff`. The anchor is not used. -/
theorem frequency_derivative_h8 (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (c : Phys) (a : ℝ) (ha : 0 < a) (hsep : ChartSeparated M c a)
    (G : GroundSequence M) :
    ∃ C ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ κ ≥ (a / 96) ^ 2 / 2, ∃ r₁ > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₁ → ∀ D : ℝ, HasDerivAt (G.freq c j) D r →
        -C * Real.sqrt (G.freq c j r + 3 / 2)
          - C * r * (1 + (∫ x in ball (0 : Phys) (a / 24),
                gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j r
            + C₁ * Real.exp (-κ / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) / G.mass c j r)
          ≤ D := by
  obtain ⟨χ₀, hχ₀⟩ := exists_chartCutoff 1 one_pos
  obtain ⟨KN, hKN, C₂, hC₂, C₁, hC₁, hcore⟩ := freqAsm_seq_core hFDL hχ₀ M c a ha hsep G
  have hZ := centreCharge_nonneg M c
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  refine ⟨2 * Real.sqrt 2 * centreCharge M c + 16 * centreCharge M c ^ 2 + 4 * centreCharge M c
    + (8 * centreCharge M c * KN + 2 * KN + 2 * C₂) + 1, by positivity, C₁, hC₁,
    (a / 96) ^ 2 / 2, le_rfl, a / 48, by positivity, ?_⟩
  filter_upwards [hcore KN le_rfl] with j hj r hr hra D hD
  obtain ⟨hpos, -, hder⟩ := hj r hr hra
  have hm := G.mass_pos c j hr
  have hP := mul_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * r) hm.le)
    (GroundCell.freqAsm_weight_nonneg (G.ensemble j) c (r := r) ha hχ₀.freqTail_nonneg
      hχ₀.zero hpos)
  have h := hder D hD
  have hs : 0 ≤ Real.sqrt (G.freq c j r + 3 / 2) := Real.sqrt_nonneg _
  have hX : 0 ≤ r * ((∫ x in ball (0 : Phys) (a / 24),
      gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j r) :=
    mul_nonneg hr.le (div_nonneg (setIntegral_nonneg measurableSet_ball fun x _ =>
      mul_nonneg (gaussKernel_pos r x).le (countForm_nonneg _ _)) hm.le)
  have hY : 0 ≤ r * (C₁ * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) *
      (M.q + (G.ensemble j).cellKinetic) / G.mass c j r) := by
    have := (G.ensemble j).cellKinetic_nonneg
    positivity
  have q1 : 0 ≤ (16 * centreCharge M c ^ 2 + 4 * centreCharge M c
      + (8 * centreCharge M c * KN + 2 * KN + 2 * C₂) + 1) *
        Real.sqrt (G.freq c j r + 3 / 2) := by positivity
  have q2 : 0 ≤ (2 * Real.sqrt 2 * centreCharge M c
      + (8 * centreCharge M c * KN + 2 * KN + 2 * C₂) + 1) * r := by positivity
  have q3 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * centreCharge M c
    + 16 * centreCharge M c ^ 2 + 4 * centreCharge M c + 1) hX
  have q4 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 * centreCharge M c
    + 16 * centreCharge M c ^ 2 + 4 * centreCharge M c
    + (8 * centreCharge M c * KN + 2 * KN + 2 * C₂)) hY
  linarith

/-- **(F1), `frequency_ceiling_statement` under `frequency_derivative_lower` (1).** One application of
`frequency_ceiling_of_derivative_lower` with the count radius `a/24` and the input (8) of
`frequency_derivative_h8`. -/
theorem frequency_ceiling_of_input (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ Nstar ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ j in atTop,
      (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r s, 0 < r → 1 ≤ s → s * r ≤ r₀ →
        G.mass c j (s * r) ≤ s ^ (3 + 2 * Nstar) * G.mass c j r) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r) :=
  frequency_ceiling_of_derivative_lower M hmom hH hT c a ha hsep G hanc (ρ := a / 24)
    (by linarith) (frequency_derivative_h8 hFDL M c a ha hsep G)

/-- **The anchor under `frequency_derivative_lower` (1)**: `anchor_of_frequency_ceiling` composed with
`frequency_ceiling_of_input`. -/
theorem anchor_of_input (hFDL : FrequencyDerivativeLowerInput) : AnchorConclusion :=
  anchor_of_frequency_ceiling fun M hmom hH hT c a ha hsep G hanc =>
    frequency_ceiling_of_input hFDL M hmom hH hT c a ha hsep G hanc

/-! ## Bounds along the sequence from (F1) -/

/-- From the frequency ceiling and the polynomial lower bound of (F1): eventually, for
`0 < r ≤ r₀`, `N ≤ N_*`, `Q/M ≤ C_q (1 + |log r|)^{8/5}` (`GroundSequence.countBound_gauss_log`)
and `e^{-(a/96)²/(2r²)} (q + cellKinetic)/M ≤ Y` (the anchor, `GroundSequence.Anchored.mass_lower`,
and `GroundUniformTagKinetic`). -/
private theorem freqAsm_seq_bounds {Λ : Lattice} {M : NeutralMotif Λ}
    (hmom : GroundCountExpMoment M) (hT : GroundUniformTagKinetic M) (c : Phys) {a : ℝ}
    (ha : 0 < a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) {Nstar r₀ m : ℝ}
    (hNstar : 0 ≤ Nstar) (hm : 0 < m)
    (hF1 : ∀ᶠ j in atTop, (∀ r, 0 < r → r ≤ r₀ → G.freq c j r ≤ Nstar) ∧
      (∀ r, 0 < r → r ≤ r₀ → m * r ^ (3 + 2 * Nstar) ≤ G.mass c j r)) :
    ∃ Cq ≥ (0 : ℝ), ∃ Yb ≥ (0 : ℝ), ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ →
      G.freq c j r ≤ Nstar ∧
      (∫ x in ball (0 : Phys) (a / 24), gaussKernel r x * (G.ensemble j).chartCount c a (c + x)) /
          G.mass c j r ≤ Cq * (1 + |Real.log r|) ^ (8 / 5 : ℝ) ∧
      Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) /
          G.mass c j r ≤ Yb := by
  obtain ⟨Cq, hCq, hcnt⟩ := G.countBound_gauss_log hmom c (a := a) (ρ := a / 24) (by linarith) hm
    (by positivity : (0 : ℝ) ≤ 3 + 2 * Nstar) (hF1.mono fun j h => h.2)
  obtain ⟨m₀, hm₀, hlow⟩ := hanc.mass_lower
  obtain ⟨Kt, hKt⟩ := hT.eventually_sequence G
  have hq0 : (0 : ℝ) ≤ M.q + max Kt 0 := by positivity
  refine ⟨Cq, hCq, (M.q + max Kt 0) / m₀, by positivity, ?_⟩
  filter_upwards [hF1, hcnt, hlow, hKt] with j hF hc hl hk r hr hrr
  have hmr := G.mass_pos c j hr
  refine ⟨hF.1 r hr hrr, ?_, ?_⟩
  · rw [div_le_iff₀ hmr]
    exact hc r hr hrr
  · have h1 := hl r hr
    have e : -((a / 96) ^ 2) / (2 * r ^ 2) = -((a / 96) ^ 2 / 2) / r ^ 2 := by ring
    rw [e] at h1
    have he := Real.exp_pos (-((a / 96) ^ 2 / 2) / r ^ 2)
    have hτ : (M.q : ℝ) + (G.ensemble j).cellKinetic ≤ M.q + max Kt 0 := by
      linarith [le_max_left Kt 0]
    rw [div_le_div_iff₀ hmr hm₀]
    calc Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + (G.ensemble j).cellKinetic) * m₀
        ≤ Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2) * (M.q + max Kt 0) * m₀ := by gcongr
      _ = (M.q + max Kt 0) * (m₀ * Real.exp (-((a / 96) ^ 2 / 2) / r ^ 2)) := by ring
      _ ≤ (M.q + max Kt 0) * G.mass c j r := mul_le_mul_of_nonneg_left h1 hq0

/-- `t (1 + |log t|)^{8/5}` is bounded on `(0, r₀]`. -/
theorem freqAsm_mul_log_le (r₀ : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ t, 0 < t → t ≤ r₀ → t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ B := by
  refine ⟨9 + |r₀| * (1 + |r₀|) ^ 2, by positivity, fun t ht htr => ?_⟩
  have h1 : 1 ≤ 1 + |Real.log t| := by linarith [abs_nonneg (Real.log t)]
  have h2 : (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ (1 + |Real.log t|) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  rw [Real.rpow_two] at h2
  refine (mul_le_mul_of_nonneg_left h2 ht.le).trans ?_
  have hr0 : 0 ≤ |r₀| * (1 + |r₀|) ^ 2 := by positivity
  rcases le_total t 1 with h | h
  · have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hs1 : Real.sqrt t ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt h
    have hl := Real.abs_log_mul_self_lt (Real.sqrt t) hs0 hs1
    rw [Real.log_sqrt ht.le, abs_mul, abs_div, abs_of_pos hs0, abs_two] at hl
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hb : Real.sqrt t * (1 + |Real.log t|) ≤ 3 := by nlinarith
    have h0 : 0 ≤ Real.sqrt t * (1 + |Real.log t|) := by positivity
    have e : t * (1 + |Real.log t|) ^ 2 = (Real.sqrt t * (1 + |Real.log t|)) ^ 2 := by
      rw [mul_pow, hst]
    rw [e]
    nlinarith
  · have ht' : t ≤ |r₀| := htr.trans (le_abs_self r₀)
    have hlog : |Real.log t| ≤ |r₀| := by
      rw [abs_of_nonneg (Real.log_nonneg h)]
      have := Real.log_le_sub_one_of_pos ht
      linarith
    have : t * (1 + |Real.log t|) ^ 2 ≤ |r₀| * (1 + |r₀|) ^ 2 := by gcongr
    linarith

/-- The algebra of (F3): the core bound with `N ≤ N_*`, `Q/M ≤ C_q L`, `τ ≤ Y` and `L ≥ 1`. -/
private theorem freqAsm_lower_algebra {t m P s sN X Y L Z c₁ Cq Yb D : ℝ} (ht : 0 ≤ t)
    (hZ : 0 ≤ Z) (hc₁ : 0 ≤ c₁) (hL : 1 ≤ L) (hsN : 0 ≤ sN) (hs : s ≤ sN) (hX : X ≤ Cq * L)
    (hY : Y ≤ Yb) (hCq : 0 ≤ Cq) (hYb : 0 ≤ Yb)
    (h : 2 * t / m * P - 2 * Real.sqrt 2 * Z * s - t * (16 * Z ^ 2 + 4 * Z + c₁ * X + Y) ≤ D) :
    2 * t / m * P - (2 * Real.sqrt 2 * Z * sN + 16 * Z ^ 2 + 4 * Z + c₁ * Cq + Yb)
      - (2 * Real.sqrt 2 * Z * sN + 16 * Z ^ 2 + 4 * Z + c₁ * Cq + Yb) * t * L ≤ D := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : 2 * Real.sqrt 2 * Z * s ≤ 2 * Real.sqrt 2 * Z * sN :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : t * (c₁ * X) ≤ t * (c₁ * (Cq * L)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hc₁) ht
  have h3 : t * Y ≤ t * (Yb * L) :=
    mul_le_mul_of_nonneg_left (hY.trans (le_mul_of_one_le_right hYb hL)) ht
  have h4 : t * (16 * Z ^ 2 + 4 * Z) ≤ t * ((16 * Z ^ 2 + 4 * Z) * L) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hL) ht
  have h5 : 0 ≤ 16 * Z ^ 2 + 4 * Z + c₁ * Cq + Yb := by positivity
  have h6 : 0 ≤ 2 * Real.sqrt 2 * Z * sN * (t * L) := by
    have : 0 ≤ L := by linarith
    positivity
  linarith

/-- **The lower bounds along the sequence**, with the constant `KN = D/a²` of Prop N first: for
every `K ≥ KN` there are `C, r₂` such that eventually, for `0 < t ≤ r₂`, the shifted stress
`S_K` is a.e. nonnegative on `B_{a/24}`, `t J/M ≤ C`, and
`2t/M ∫ ω S_K - C - C t (1 + |log t|)^{8/5} ≤ D` for every derivative value `D`. -/
private theorem freqAsm_seq_lower (hFDL : FrequencyDerivativeLowerInput) {χ₀ : Phys → ℝ}
    (hχ₀ : ChartCutoff 1 χ₀) {Λ : Lattice} (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M)
    (hH : GroundUniformH2 M) (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ KN ≥ (0 : ℝ), ∀ K, KN ≤ K → ∃ C ≥ (0 : ℝ), ∃ r₂ > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ t, 0 < t → t ≤ r₂ →
        (∀ᵐ x : Phys, ‖x‖ < a / 24 → 0 ≤ (G.ensemble j).shiftedStress c a K (c + x)) ∧
        t * (∫ x : Phys, gaussKernel t x * (G.ensemble j).rellichDensity
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖) /
            G.mass c j t ≤ C ∧
        ∀ D : ℝ, HasDerivAt (G.freq c j) D t →
          2 * t / G.mass c j t * (∫ x : Phys, gaussKernel t x * χ₀ ((a / 24)⁻¹ • x) *
              (G.ensemble j).shiftedStress c a K (c + x))
            - C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D := by
  obtain ⟨KN, hKN, C₂, hC₂, C₁, hC₁, hcore⟩ := freqAsm_seq_core hFDL hχ₀ M c a ha hsep G
  obtain ⟨Nstar, hNstar, r₀, hr₀, m, hm, hev⟩ :=
    frequency_ceiling_of_input hFDL M hmom hH hT c a ha hsep G hanc
  obtain ⟨Cq, hCq, Yb, hYb, hbd⟩ := freqAsm_seq_bounds hmom hT c ha G hanc hNstar hm
    (hev.mono fun j h => ⟨h.1, h.2.2⟩)
  have hr₂ : 0 < min (a / 48) r₀ := lt_min (by positivity) hr₀
  obtain ⟨Bl, hBl, hlog⟩ := freqAsm_mul_log_le (min (a / 48) r₀)
  refine ⟨KN, hKN, fun K hK => ?_⟩
  have hK0 : 0 ≤ K := hKN.trans hK
  have hZ := centreCharge_nonneg M c
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsN : 0 ≤ Real.sqrt (Nstar + 3 / 2) := Real.sqrt_nonneg _
  have hc₁ : 0 ≤ 8 * centreCharge M c * K + 2 * K + 2 * C₂ := by positivity
  have hK0' : 0 ≤ 2 * Real.sqrt 2 * centreCharge M c * Real.sqrt (Nstar + 3 / 2)
      + 16 * centreCharge M c ^ 2 + 4 * centreCharge M c
      + (8 * centreCharge M c * K + 2 * K + 2 * C₂) * Cq + C₁ * Yb := by positivity
  have hCp : 0 ≤ Real.sqrt 2 * Real.sqrt (Nstar + 3 / 2) + 8 * centreCharge M c * min (a / 48) r₀
      + 2 * min (a / 48) r₀ + 4 * K * Cq * Bl + 2 * min (a / 48) r₀ * (C₁ * Yb) := by positivity
  refine ⟨(2 * Real.sqrt 2 * centreCharge M c * Real.sqrt (Nstar + 3 / 2)
      + 16 * centreCharge M c ^ 2 + 4 * centreCharge M c
      + (8 * centreCharge M c * K + 2 * K + 2 * C₂) * Cq + C₁ * Yb)
    + (Real.sqrt 2 * Real.sqrt (Nstar + 3 / 2) + 8 * centreCharge M c * min (a / 48) r₀
      + 2 * min (a / 48) r₀ + 4 * K * Cq * Bl + 2 * min (a / 48) r₀ * (C₁ * Yb)),
    by positivity, min (a / 48) r₀, hr₂, ?_⟩
  filter_upwards [hcore K hK, hbd] with j hj hb t ht htr
  have htr1 : t ≤ a / 48 := htr.trans (min_le_left _ _)
  have htr0 : t ≤ r₀ := htr.trans (min_le_right _ _)
  obtain ⟨hpos, hpole, hder⟩ := hj t ht htr1
  obtain ⟨hfr, hX, hY⟩ := hb t ht htr0
  have hm := G.mass_pos c j ht
  have hs : Real.sqrt (G.freq c j t + 3 / 2) ≤ Real.sqrt (Nstar + 3 / 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hYC : C₁ * Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) * (M.q + (G.ensemble j).cellKinetic) /
      G.mass c j t ≤ C₁ * Yb := by
    rw [show C₁ * Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) * (M.q + (G.ensemble j).cellKinetic) /
      G.mass c j t = C₁ * (Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) *
        (M.q + (G.ensemble j).cellKinetic) / G.mass c j t) by ring]
    exact mul_le_mul_of_nonneg_left hY hC₁
  have hL : 1 ≤ (1 + |Real.log t|) ^ (8 / 5 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg (Real.log t)]) (by norm_num)
  have hCY : 0 ≤ C₁ * Yb := mul_nonneg hC₁ hYb
  refine ⟨hpos, ?_, fun D hD => ?_⟩
  · have htl := hlog t ht htr
    have hQ : 0 ≤ (∫ x in ball (0 : Phys) (a / 24),
        gaussKernel t x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j t :=
      div_nonneg (setIntegral_nonneg measurableSet_ball fun x _ =>
        mul_nonneg (gaussKernel_pos t x).le (countForm_nonneg _ _)) hm.le
    have i1 := mul_le_mul_of_nonneg_left hs hs2
    have i2 : t * ((∫ x in ball (0 : Phys) (a / 24),
        gaussKernel t x * (G.ensemble j).chartCount c a (c + x)) / G.mass c j t) ≤ Cq * Bl := by
      calc _ ≤ t * (Cq * (1 + |Real.log t|) ^ (8 / 5 : ℝ)) := mul_le_mul_of_nonneg_left hX ht.le
        _ = Cq * (t * (1 + |Real.log t|) ^ (8 / 5 : ℝ)) := by ring
        _ ≤ Cq * Bl := mul_le_mul_of_nonneg_left htl hCq
    have i3 := mul_le_mul_of_nonneg_left i2 hK0
    have i4 : t * (C₁ * Real.exp (-((a / 96) ^ 2 / 2) / t ^ 2) *
        (M.q + (G.ensemble j).cellKinetic) / G.mass c j t) ≤ min (a / 48) r₀ * (C₁ * Yb) :=
      (mul_le_mul_of_nonneg_left hYC ht.le).trans (mul_le_mul_of_nonneg_right htr hCY)
    have i5 := mul_le_mul_of_nonneg_left htr hZ
    have hK0'' := hK0'
    linarith
  · have h1 := freqAsm_lower_algebra ht.le hZ hc₁ hL hsN hs hX hYC hCq hCY (hder D hD)
    have h2 : 0 ≤ (Real.sqrt 2 * Real.sqrt (Nstar + 3 / 2) + 8 * centreCharge M c * min (a / 48) r₀
        + 2 * min (a / 48) r₀ + 4 * K * Cq * Bl + 2 * min (a / 48) r₀ * (C₁ * Yb)) * t *
          (1 + |Real.log t|) ^ (8 / 5 : ℝ) := by
      have : 0 ≤ (1 + |Real.log t|) ^ (8 / 5 : ℝ) := by linarith
      positivity
    linarith

/-- (D) of `limit_frequency_of_bounds`: the derivative lower bound
`N_j'(t) ≥ -C - C t (1 + |log t|)^{8/5}`, from `freqAsm_seq_lower` at the Prop N constant
(where the kept form term is nonnegative). -/
private theorem freqAsm_deriv_lower (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ → ∀ D : ℝ,
      HasDerivAt (G.freq c j) D t → -C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D := by
  obtain ⟨χ₀, hχ₀⟩ := exists_chartCutoff 1 one_pos
  obtain ⟨KN, hKN, hlow⟩ := freqAsm_seq_lower hFDL hχ₀ M hmom hH hT c a ha hsep G hanc
  obtain ⟨C, hC, r₂, hr₂, hev⟩ := hlow KN le_rfl
  refine ⟨C, hC, r₂, hr₂, ?_⟩
  filter_upwards [hev] with j hj t ht htr D hD
  obtain ⟨hpos, -, hder⟩ := hj t ht htr
  have hP := mul_nonneg (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * t) (G.mass_pos c j ht).le)
    (GroundCell.freqAsm_weight_nonneg (G.ensemble j) c (r := t) ha hχ₀.freqTail_nonneg
      hχ₀.zero hpos)
  have := hder D hD
  linarith

/-! ## (F2)–(F5) -/

/-- **(F2), `limit_frequency_statement` under `frequency_derivative_lower` (1)**: `limit_frequency_of_bounds` with
(F1) from `frequency_ceiling_of_input` and (D) from the derivative bound at the Prop N
constant. -/
theorem limit_frequency_of_input (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96))
    (n : Cell → ℝ) (hn : TendstoUniformly G.density n atTop) :
    ∃ ℓ ≥ (0 : ℝ), Tendsto (frequency (densityGaussMass Λ n c)) (𝓝[>] 0) (𝓝 ℓ) ∧
      ∀ b > (0 : ℝ), Tendsto (fun r => densityGaussMass Λ n c (b * r) / densityGaussMass Λ n c r)
        (𝓝[>] 0) (𝓝 (b ^ (3 + 2 * ℓ))) :=
  limit_frequency_of_bounds M hmom hH hT c a ha hsep G hanc n hn
    (frequency_ceiling_of_input hFDL M hmom hH hT c a ha hsep G hanc)
    (freqAsm_deriv_lower hFDL M hmom hH hT c a ha hsep G hanc)

/-- **(F3), `frequency_form_lower_statement` under `frequency_derivative_lower` (1).** For every `K ≥ 0` and aperture
`A > 0`, with `κ = 2 e^{-A²/2}`: the form term `κ t/M ∫_{B_{At}} S_K` minus
`C + C t (1 + |log t|)^{8/5}` bounds the derivative of the frequency from below. For `K` below
the Prop N constant `KN` the integral is compared with the one at `max K KN` (the count density
is nonnegative). -/
theorem frequency_form_lower_of_input (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ K ≥ (0 : ℝ), ∀ A > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ → ∀ D : ℝ, HasDerivAt (G.freq c j) D t →
        κ * t / G.mass c j t *
            (∫ x in ball (0 : Phys) (A * t), (G.ensemble j).shiftedStress c a K (c + x))
          - C - C * t * (1 + |Real.log t|) ^ (8 / 5 : ℝ) ≤ D := by
  intro K _ A hA
  obtain ⟨χ₀, hχ₀⟩ := exists_chartCutoff 1 one_pos
  obtain ⟨KN, _, hlow⟩ := freqAsm_seq_lower hFDL hχ₀ M hmom hH hT c a ha hsep G hanc
  obtain ⟨C, hC, r₂, hr₂, hev⟩ := hlow (max K KN) (le_max_right _ _)
  refine ⟨2 * Real.exp (-(A ^ 2) / 2), by positivity, C, hC, min r₂ (a / (48 * A)),
    lt_min hr₂ (by positivity), ?_⟩
  filter_upwards [hev] with j hj t ht htr D hD
  obtain ⟨hpos, -, hder⟩ := hj t ht (htr.trans (min_le_left _ _))
  have hAt : A * t ≤ a / 48 := by
    have h := htr.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hball := GroundCell.freqAsm_ball_le (G.ensemble j) c ha ht hAt (le_max_left K KN)
    hχ₀.smooth.continuous hχ₀.freqTail_nonneg (hχ₀.freqTail_le_one zero_le_one) hχ₀.one
    hχ₀.zero hpos
  have hm := G.mass_pos c j ht
  have e : 2 * Real.exp (-(A ^ 2) / 2) * t / G.mass c j t *
      (∫ x in ball (0 : Phys) (A * t), (G.ensemble j).shiftedStress c a K (c + x)) =
      2 * t / G.mass c j t * (Real.exp (-(A ^ 2) / 2) *
        ∫ x in ball (0 : Phys) (A * t), (G.ensemble j).shiftedStress c a K (c + x)) := by ring
  have h2 := mul_le_mul_of_nonneg_left hball
    (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * t) hm.le)
  have := hder D hD
  rw [e]
  linarith

/-- **(F4), `count_ball_statement` under `frequency_derivative_lower` (1)**: the polynomial lower bound of (F1) and
`GroundSequence.countBound_ball`. -/
theorem count_ball_of_input (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∀ A > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t, 0 < t → t ≤ r₀ →
      ∫ x in ball (0 : Phys) (A * t), (G.ensemble j).chartCount c a (c + x) ≤
        C * (1 + |Real.log t|) ^ (8 / 5 : ℝ) * G.mass c j t := by
  intro A hA
  obtain ⟨Nstar, hNstar, r₀, hr₀, m, hm, hev⟩ :=
    frequency_ceiling_of_input hFDL M hmom hH hT c a ha hsep G hanc
  exact G.countBound_ball hmom c ha hA hr₀ hm (by positivity : (0 : ℝ) ≤ 3 + 2 * Nstar)
    (hev.mono fun j h => h.2.2)

/-- **(F5), `pole_moment_statement` under `frequency_derivative_lower` (1)**: `r J_j(r) ≤ C M_j(r)`, from the pole
moment bound (7) with `N ≤ N_*` (F1), the count bound (9) and the tails at the anchor rate. -/
theorem pole_moment_of_input (hFDL : FrequencyDerivativeLowerInput) {Λ : Lattice}
    (M : NeutralMotif Λ) (hmom : GroundCountExpMoment M) (hH : GroundUniformH2 M)
    (hT : GroundUniformTagKinetic M) (c : Phys) (a : ℝ) (ha : 0 < a)
    (hsep : ChartSeparated M c a) (G : GroundSequence M) (hanc : G.Anchored c (a / 96)) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ r, 0 < r → r ≤ r₀ →
      r * (∫ x : Phys, gaussKernel r x *
          (G.ensemble j).rellichDensity
            (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖) ≤
        C * G.mass c j r := by
  obtain ⟨χ₀, hχ₀⟩ := exists_chartCutoff 1 one_pos
  obtain ⟨KN, _, hlow⟩ := freqAsm_seq_lower hFDL hχ₀ M hmom hH hT c a ha hsep G hanc
  obtain ⟨C, hC, r₂, hr₂, hev⟩ := hlow KN le_rfl
  refine ⟨C, hC, r₂, hr₂, ?_⟩
  filter_upwards [hev] with j hj r hr hrr
  have h := (hj r hr hrr).2.1
  rwa [div_le_iff₀ (G.mass_pos c j hr)] at h

end ThermalCrystals.Ground
