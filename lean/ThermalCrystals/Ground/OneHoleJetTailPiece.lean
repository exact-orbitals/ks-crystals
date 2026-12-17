import ThermalCrystals.Ground.OneHoleJetTestedShell
import ThermalCrystals.Ground.OneHoleJetTailGates

/-! # The tail piece of the residual increment: shell calculus

Piece 1 of J4 bounds the regular increment times the degree-`≥ k` tail. Pointwise on a small
ball the integrand is at most `K ‖x‖` times a localized pad tail, whose mass on the dyadic shell
`t/2 < ‖x‖ < 2t` is controlled by the x-layer pad energy. This file does the calculus.

* `oneHole_shell_lintegral_le_of_dom`: an a.e. domination `‖F x‖ ≤ K ‖x‖ ‖T x‖` on the ball and a
  bound on the mass of `T` on the dyadic shell at `t = ε` bound the mass of `F` on the
  physical shell `3ε/5 ≤ ‖x‖ ≤ 4ε/5` by `K² ε² B`.
* `oneHole_shell_rate_le`: with the shell bound `(5ε²)^a · 4ε² · P` at the exponent
  `a = k + 1/2 − ε'`, the factor `ε²` restores the full rate `ε^{2k+3}` for `ε ≤ 1`.
-/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

/-- **Shell transfer of a domination.** -/
theorem oneHole_shell_lintegral_le_of_dom {V W : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup W] {F : Phys → V} {T : Phys → W} {K ρ ε B : ℝ} (hK : 0 ≤ K)
    (hε : 0 < ε) (hερ : ε ≤ ρ)
    (hdom : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ < ρ → ‖F x‖ ≤ K * ‖x‖ * ‖T x‖)
    (hTint : IntegrableOn (fun x => ‖T x‖ ^ 2) {x : Phys | ε / 2 < ‖x‖ ∧ ‖x‖ < 2 * ε})
    (hT : ∫ x in {x : Phys | ε / 2 < ‖x‖ ∧ ‖x‖ < 2 * ε}, ‖T x‖ ^ 2 ≤ B) :
    (∫⁻ x in oneHolePhysShell ε, ‖F x‖ₑ ^ 2) ≤ ENNReal.ofReal (K ^ 2 * ε ^ 2 * B) := by
  set D := {x : Phys | ε / 2 < ‖x‖ ∧ ‖x‖ < 2 * ε} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hsub : oneHolePhysShell ε ⊆ D := fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by linarith, by linarith⟩
  have hpt : ∀ᵐ x ∂(volume.restrict (oneHolePhysShell ε)), ‖F x‖ₑ ^ 2 ≤
      ENNReal.ofReal (K ^ 2 * ε ^ 2 * ‖T x‖ ^ 2) := by
    have hm : MeasurableSet (oneHolePhysShell ε) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    rw [ae_restrict_iff' hm]
    filter_upwards [hdom] with x hx hxs
    obtain ⟨h1, h2⟩ := hxs
    have hxρ : ‖x‖ < ρ := by linarith
    have hxε : ‖x‖ ≤ ε := by linarith
    have hFx := hx hxρ
    have hle : ‖F x‖ ≤ K * ε * ‖T x‖ :=
      hFx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxε hK) (norm_nonneg _))
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc ‖F x‖ ^ 2 ≤ (K * ε * ‖T x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = K ^ 2 * ε ^ 2 * ‖T x‖ ^ 2 := by ring
  have hc : 0 ≤ K ^ 2 * ε ^ 2 := by positivity
  calc (∫⁻ x in oneHolePhysShell ε, ‖F x‖ₑ ^ 2)
      ≤ ∫⁻ x in oneHolePhysShell ε, ENNReal.ofReal (K ^ 2 * ε ^ 2 * ‖T x‖ ^ 2) :=
        lintegral_mono_ae hpt
    _ ≤ ∫⁻ x in D, ENNReal.ofReal (K ^ 2 * ε ^ 2 * ‖T x‖ ^ 2) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ x in D, K ^ 2 * ε ^ 2 * ‖T x‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal (hTint.const_mul _)
          (ae_of_all _ fun x => by positivity)).symm
    _ ≤ ENNReal.ofReal (K ^ 2 * ε ^ 2 * B) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hT hc

/-- **The rate.** At the exponent `a = k + 1/2 − ε'` with `0 ≤ ε' ≤ 1`, the dyadic shell bound
times `ε²` is at most `20^{k+1} P ε^{2k+3}` for `0 < ε ≤ 1`. -/
theorem oneHole_shell_rate_le (k : ℕ) {ε ε' P : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε'0 : 0 ≤ ε') (hε'1 : ε' ≤ 1) (hP : 0 ≤ P) :
    ε ^ 2 * ((5 * ε ^ 2) ^ ((k : ℝ) + 1 / 2 - ε') * (4 * ε ^ 2) * P) ≤
      (20 : ℝ) ^ (k + 1) * P * ε ^ (2 * k + 3) := by
  set a : ℝ := (k : ℝ) + 1 / 2 - ε' with ha
  have ha0 : -1 / 2 ≤ a := by rw [ha]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hsplit : (5 * ε ^ 2) ^ a = 5 ^ a * (ε ^ 2) ^ a :=
    Real.mul_rpow (by norm_num) (by positivity)
  have hε2 : (ε ^ 2) ^ a = ε ^ (2 * a) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
    norm_num
  -- `ε^{2a+4} ≤ ε^{2k+3}` because `2a + 4 ≥ 2k + 3`.
  have hpow : ε ^ (2 * a) * ε ^ 4 ≤ ε ^ (2 * k + 3) := by
    have h1 : ε ^ (2 * a) * ε ^ 4 = ε ^ (2 * a + 4) := by
      rw [Real.rpow_add hε, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, ← Real.rpow_natCast ε (2 * k + 3)]
    apply Real.rpow_le_rpow_of_exponent_ge hε hε1
    push_cast
    rw [ha]
    linarith
  have h5 : (5 : ℝ) ^ a ≤ 5 ^ (k + 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    rw [ha]
    linarith
  have h5pos : 0 ≤ (5 : ℝ) ^ a := Real.rpow_nonneg (by norm_num) _
  have hεa : 0 ≤ ε ^ (2 * a) := Real.rpow_nonneg hε.le _
  calc ε ^ 2 * ((5 * ε ^ 2) ^ a * (4 * ε ^ 2) * P)
      = 4 * 5 ^ a * P * (ε ^ (2 * a) * ε ^ 4) := by rw [hsplit, hε2]; ring
    _ ≤ 4 * 5 ^ (k + 1) * P * ε ^ (2 * k + 3) := by
        apply mul_le_mul _ hpow (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by norm_num)) hP
    _ ≤ (20 : ℝ) ^ (k + 1) * P * ε ^ (2 * k + 3) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hP
        rw [show (20 : ℝ) ^ (k + 1) = 4 ^ (k + 1) * 5 ^ (k + 1) by rw [← mul_pow]; norm_num]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (4 : ℝ) = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Column domination.** If `|f q · s q| ≤ c |g q|` for every configuration, then the column
`f · (s · v)` is at most `c` times the column `g · v` in norm. -/
theorem norm_columnMult_columnMult_le {S : Lattice} {n : ℕ} (f s g : GateKinetic.Rep n) {c : ℝ}
    (h : ∀ q, |f q * s q| ≤ c * |g q|) (v : ColumnSpace S n) :
    ‖columnMult S f (columnMult S s v)‖ ≤ c * ‖columnMult S g v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [columnMult_ae f (columnMult S s v), columnMult_ae s v, columnMult_ae g v]
    with p h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h p.2.2) (norm_nonneg _)

end ThermalCrystals.Ground
