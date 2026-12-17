import ThermalCrystals.Ground.OneHoleJetTailGates
import ThermalCrystals.Ground.OneHoleJetTailWeights
import ThermalCrystals.Ground.OneHoleJetTailBase

/-! # The weighted root payment of the one-tag tower

The top pad of the weighted tower has the gate `b W` with a contractive mask `b`. Its base
slot is paid by twice the weighted mass `‖W · ev u‖²` of the physical column, because crops do
not increase weighted norms (`oneHole_conormal_tower_gates`).

* `columnMult_gate_mul`: the multiplier of a product gate is the composition.
* `weighted_root_pays`: the weighted root payment.
* `weighted_mass_le_of_chart_moment`: the weighted mass of the physical column from a chart
  moment, the form of `oneHole_chart_weighted_mass_statement`.
-/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground

open ColumnEngine GateKinetic

local notation "μ" => (volume : Measure Phys)

/-- The multiplier of a product of gates is the composition of their multipliers. -/
theorem columnMult_gate_mul {S : Lattice} {n : ℕ} (a b : Rep n) (v : ColumnSpace S n) :
    columnMult S (a * b) v = columnMult S a (columnMult S b v) := by
  apply Lp.ext
  filter_upwards [columnMult_ae (a * b) v, columnMult_ae a (columnMult S b v),
    columnMult_ae b v] with p h1 h2 h3
  rw [h1, h2, h3]
  change ((a p.2.2 * b p.2.2 : ℝ) : ℂ) * v p = _
  push_cast
  ring

/-- **The weighted root payment.** Let the top pad's mask be the multiplier of `gate * W` with
`|gate| ≤ 1`, and let the cut column `w` have weighted evaluation pointwise at most that of the
physical column `u`. Then every radial weight bounded by one pays the degree-0 tail of the cut
kinetic column by twice any bound `X` of the weighted mass `‖W · ev u‖²`. -/
theorem weighted_root_pays {S : Lattice} {n : ℕ} {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℂ Q] [CompleteSpace Q] (ev : Q →L[ℂ] ColumnSpace S n)
    (inj : Function.Injective ((Real.sqrt 2 : ℂ) • ev)) {gate : Rep n} (W : Rep n)
    (hg : ∀ q, |gate q| ≤ 1) (T : ColumnSpace S n →L[ℂ] ColumnSpace S n)
    (hT : ∀ h, T h = columnMult S (gate * W) h) (wide : ℝ → ℝ) (hw : ∀ r, |wide r| ≤ 1)
    (w u : Lp Q 2 μ)
    (hcut : ∀ᵐ x ∂μ, ‖columnMult S W (ev (w x))‖ ≤ ‖columnMult S W (ev (u x))‖)
    {X : ℝ} (hX : ‖((gateCLM S n W).comp ev).compLp u‖ ^ 2 ≤ X) :
    Pays wide T (angularTail 0
      ((AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic.compLp w)) (2 * X) := by
  intro f B hB f0 fm bound
  rw [angularTail_zero_apply] at bound
  let p := ((gateCLM S n W).comp ev).compLp u
  have hint : Integrable (fun x => B * (2 * ‖p x‖ ^ 2)) μ :=
    (((Lp.memLp p).integrable_norm_pow (by norm_num)).const_mul 2).const_mul B
  have e : (∫ x, B * (2 * ‖p x‖ ^ 2)) = B * (2 * ‖p‖ ^ 2) := by
    rw [integral_const_mul, integral_const_mul, integral_norm_sq_eq_norm_sq]
  refine (integral_mono_of_nonneg (.of_forall f0) hint ?_).trans_eq e |>.trans
    (mul_le_mul_of_nonneg_left (by linarith) hB)
  filter_upwards [bound, hcut,
    (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic.coeFn_compLp w,
    ((gateCLM S n W).comp ev).coeFn_compLp u] with x hx hc hk hp
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ hB)
  have ek : (AngularChartDomain.oneTag ((Real.sqrt 2 : ℂ) • ev) inj).kinetic =
      (Real.sqrt 2 : ℂ) • ev := rfl
  rw [hk, hp, ek, ContinuousLinearMap.comp_apply, gateCLM_apply]
  have h1 : (wide ‖x‖) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hw _)
  have h2 : ‖T (((Real.sqrt 2 : ℂ) • ev) (w x))‖ ^ 2 ≤ 2 * ‖columnMult S W (ev (u x))‖ ^ 2 := by
    rw [hT, smul_apply, columnMult_gate_mul, ← gateCLM_apply W, map_smul,
      ← gateCLM_apply gate, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num),
      gateCLM_apply, gateCLM_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_columnMult_le_of_abs_le hg _).trans hc) 2
  calc (wide ‖x‖) ^ 2 * ‖T (((Real.sqrt 2 : ℂ) • ev) (w x))‖ ^ 2
      ≤ 1 * (2 * ‖columnMult S W (ev (u x))‖ ^ 2) :=
        mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The squared norm of a weighted column is the weighted integral of its pointwise square. -/
theorem ofReal_norm_columnMult_sq {S : Lattice} {n : ℕ} (W : Rep n) (v : ColumnSpace S n) :
    ENNReal.ofReal (‖columnMult S W v‖ ^ 2) =
      ∫⁻ p, ENNReal.ofReal ((W p.2.2) ^ 2 * ‖v p‖ ^ 2) ∂(columnMeasure S n) := by
  have mass (u : ColumnSpace S n) : ‖u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂(columnMeasure S n) := by
    have h := norm_sq_toLp (Lp.memLp u)
    rwa [Lp.toLp_coeFn] at h
  have intg : Integrable (fun p => ‖columnMult S W v p‖ ^ 2) (columnMeasure S n) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  rw [mass, ofReal_integral_eq_lintegral_ofReal intg (.of_forall fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [columnMult_ae W v] with p hp
  rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **The weighted mass from a chart moment.** Let the physical column evaluate to
`χ(‖x‖) • m (F x)` with `|χ| ≤ 1` vanishing from radius `R` on, and let `W² ≤ Φ`. Then the
weighted mass `‖W · ev u‖²` is at most any bound `C` of the chart moment
`∫_{B(0,R)} ∫ Φ |m F|²`. -/
theorem weighted_mass_le_of_chart_moment {S : Lattice} {n : ℕ} {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    (ev : Q →L[ℂ] ColumnSpace S n) (W : Rep n) (Φ : ColumnIndex n → ℝ)
    (hΦ : ∀ p, (W p.2.2) ^ 2 ≤ Φ p) (m : ColumnSpace S n →L[ℂ] ColumnSpace S n)
    (F : Phys → ColumnSpace S n) (χ : ℝ → ℝ) (hχ : ∀ r, |χ r| ≤ 1) {R : ℝ}
    (hzero : ∀ r, R ≤ r → χ r = 0) (u : Lp Q 2 μ)
    (hEval : ∀ᵐ x ∂μ, ev (u x) = (χ ‖x‖ : ℂ) • m (F x)) {C : ℝ} (hC : 0 ≤ C)
    (hmom : (∫⁻ x in ball (0 : Phys) R, ∫⁻ p, ENNReal.ofReal (Φ p) *
      ENNReal.ofReal (‖m (F x) p‖ ^ 2) ∂(columnMeasure S n)) ≤ ENNReal.ofReal C) :
    ‖((gateCLM S n W).comp ev).compLp u‖ ^ 2 ≤ C := by
  let P := ((gateCLM S n W).comp ev).compLp u
  have intg : Integrable (fun x => ‖P x‖ ^ 2) μ :=
    (Lp.memLp P).integrable_norm_pow (by norm_num)
  rw [← integral_norm_sq_eq_norm_sq, ← ENNReal.ofReal_le_ofReal_iff hC,
    ofReal_integral_eq_lintegral_ofReal intg (.of_forall fun _ => sq_nonneg _)]
  refine le_trans ?_ hmom
  rw [← lintegral_indicator measurableSet_ball]
  apply lintegral_mono_ae
  filter_upwards [hEval, ((gateCLM S n W).comp ev).coeFn_compLp u] with x he hp
  rw [hp, ContinuousLinearMap.comp_apply, gateCLM_apply, he, ← gateCLM_apply W,
    map_smul, gateCLM_apply]
  by_cases hx : x ∈ ball (0 : Phys) R
  · rw [indicator_of_mem hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 : |χ ‖x‖| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hχ _)
    calc ENNReal.ofReal (|χ ‖x‖| ^ 2 * ‖columnMult S W (m (F x))‖ ^ 2)
        ≤ ENNReal.ofReal (‖columnMult S W (m (F x))‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (sq_nonneg _) h1)
      _ = ∫⁻ p, ENNReal.ofReal ((W p.2.2) ^ 2 * ‖m (F x) p‖ ^ 2) ∂(columnMeasure S n) :=
          ofReal_norm_columnMult_sq W _
      _ ≤ _ := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul ((sq_nonneg _).trans (hΦ p))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hΦ p) (sq_nonneg _))
  · rw [indicator_of_notMem hx]
    have hR : R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using hx
    rw [hzero _ hR]
    simp

end ThermalCrystals.Ground
