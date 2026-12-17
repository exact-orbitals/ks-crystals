import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# A Laplace-support lemma

Let `g : ℝ → ℝ` be bounded on `[0, ∞)` and continuous there, and let `D > 0`. If the Laplace
transform `L(κ) = ∫_{s > 0} e^{-κ s} g(s) ds` satisfies `|L(κ)| ≤ C e^{-D κ}` for all large `κ`,
then `g` vanishes on `[0, D]`: `ThermalCrystals.Ground.laplace_support_eq_zero`.

The hypothesis `0 < D` cannot be relaxed to `0 ≤ D` with the conclusion on the closed interval:
for `D = 0` the hypothesis only says that `L` is bounded for large `κ`, which holds for every
bounded `g` (for instance `g = 1`, `L(κ) = 1 / κ`), while the conclusion would force `g 0 = 0`.

Route (Phragmén–Lindelöf, Liouville, Weierstrass):

* `H(z) = ∫₀^D e^{z (D - s)} g(s) ds` is entire, bounded by `B D e^{D ‖z‖}`, bounded by `B D`
  on `Re z ≤ 0`, and for real `κ ≥ max K₀ 1` one has
  `H(κ) = e^{κ D} L(κ) - e^{κ D} ∫_{s > D} e^{-κ s} g(s) ds`, hence `|H(κ)| ≤ C + B`.
* `PhragmenLindelof.right_half_plane_of_bounded_on_real` bounds `H` on `Re z ≥ 0`, so `H` is
  bounded and entire, hence constant; `H(-t) → 0` as `t → +∞`, so `H = 0`.
* In particular `∫₀^D p(e^{D - s}) g(s) ds = 0` for every real polynomial `p`. Polynomials in
  `e^{D - s}` approximate `g` uniformly on `[0, D]` (Weierstrass on `[1, e^D]` applied to
  `x ↦ g (D - log x)`), so `∫₀^D g² = 0` and `g = 0` on `[0, D]` by continuity.

Only large positive `κ` are used, so the value of the Laplace integral for `κ ≤ 0` (where the
integrand need not be integrable) plays no role; the values of `g` at negative arguments are
never used.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace ThermalCrystals.Ground

/-- The truncated transform `H(z) = ∫₀^D e^{z (D - s)} g(s) ds`, an entire function of `z`. -/
private def lapH (g : ℝ → ℝ) (D : ℝ) (z : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..D, Complex.exp (z * ((D - s : ℝ) : ℂ)) * (g s : ℂ)

private lemma lapH_integrand_continuousOn {g : ℝ → ℝ} {D : ℝ}
    (hcont : ContinuousOn g (Icc 0 D)) (z : ℂ) :
    ContinuousOn (fun s : ℝ => Complex.exp (z * ((D - s : ℝ) : ℂ)) * (g s : ℂ)) (Icc 0 D) :=
  (Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn hcont)

private lemma norm_lapH_integrand_le {g : ℝ → ℝ} {D B M s : ℝ} {z : ℂ}
    (hs : s ∈ Icc 0 D) (hM : 0 ≤ M) (hz : z.re ≤ M) (hg : |g s| ≤ B) :
    ‖Complex.exp (z * ((D - s : ℝ) : ℂ)) * (g s : ℂ)‖ ≤ Real.exp (M * D) * B := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have h1 : (z * ((D - s : ℝ) : ℂ)).re = z.re * (D - s) := by simp
  have h2 : z.re * (D - s) ≤ M * D :=
    calc z.re * (D - s) ≤ M * (D - s) := mul_le_mul_of_nonneg_right hz (by linarith [hs.2])
      _ ≤ M * D := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM
  rw [h1]
  exact mul_le_mul (Real.exp_le_exp.2 h2) hg (abs_nonneg _) (Real.exp_pos _).le

private lemma norm_lapH_le {g : ℝ → ℝ} {D B M : ℝ} (hD : 0 ≤ D)
    (hbdd : ∀ s ∈ Icc 0 D, |g s| ≤ B) (hM : 0 ≤ M) {z : ℂ} (hz : z.re ≤ M) :
    ‖lapH g D z‖ ≤ Real.exp (M * D) * B * D := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := D)
    (C := Real.exp (M * D) * B)
    (f := fun s : ℝ => Complex.exp (z * ((D - s : ℝ) : ℂ)) * (g s : ℂ)) (fun s hs => by
      rw [uIoc_of_le hD] at hs
      exact norm_lapH_integrand_le (Ioc_subset_Icc_self hs) hM hz
        (hbdd s (Ioc_subset_Icc_self hs)))
  rwa [sub_zero, abs_of_nonneg hD] at h

private lemma differentiable_lapH {g : ℝ → ℝ} {D B : ℝ} (hD : 0 ≤ D)
    (hcont : ContinuousOn g (Icc 0 D)) (hbdd : ∀ s ∈ Icc 0 D, |g s| ≤ B) :
    Differentiable ℂ (lapH g D) := by
  intro z₀
  have hcontF' : ContinuousOn
      (fun s : ℝ => Complex.exp (z₀ * ((D - s : ℝ) : ℂ)) * ((D - s : ℝ) : ℂ) * (g s : ℂ))
      (Icc 0 D) :=
    (Continuous.continuousOn (by fun_prop)).mul (Complex.continuous_ofReal.comp_continuousOn hcont)
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := D)
    (F := fun (z : ℂ) (s : ℝ) => Complex.exp (z * ((D - s : ℝ) : ℂ)) * (g s : ℂ))
    (F' := fun (z : ℂ) (s : ℝ) =>
      Complex.exp (z * ((D - s : ℝ) : ℂ)) * ((D - s : ℝ) : ℂ) * (g s : ℂ))
    (x₀ := z₀) (s := Metric.ball z₀ 1)
    (bound := fun _ => Real.exp ((‖z₀‖ + 1) * D) * B * D)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => by
      rw [uIoc_of_le hD]
      exact ((lapH_integrand_continuousOn hcont z).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((lapH_integrand_continuousOn hcont z₀).intervalIntegrable_of_Icc hD)
    (by
      rw [uIoc_of_le hD]
      exact (hcontF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (Eventually.of_forall fun s hs z hz => by
      rw [uIoc_of_le hD] at hs
      have hs' : s ∈ Icc 0 D := Ioc_subset_Icc_self hs
      have hzre : z.re ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' _ _
        have h2 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
        linarith [Complex.re_le_norm z]
      have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd s hs')
      have h3 : ‖((D - s : ℝ) : ℂ)‖ ≤ D := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs'.2])]
        linarith [hs'.1]
      rw [mul_right_comm, norm_mul]
      exact mul_le_mul
        (norm_lapH_integrand_le hs' (by positivity) hzre (hbdd s hs')) h3 (norm_nonneg _)
        (mul_nonneg (Real.exp_pos _).le hB))
    intervalIntegrable_const
    (Eventually.of_forall fun s _ z _ => by
      simpa using ((hasDerivAt_id z).mul_const ((D - s : ℝ) : ℂ)).cexp.mul_const (g s : ℂ))
  exact key.2.differentiableAt

private lemma lapH_ofReal (g : ℝ → ℝ) (D κ : ℝ) :
    lapH g D (κ : ℂ) = ((∫ s in (0 : ℝ)..D, Real.exp (κ * (D - s)) * g s : ℝ) : ℂ) := by
  rw [lapH, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp

/-- On large positive reals the truncated transform is controlled by the Laplace transform. -/
private lemma abs_lapH_real_le {g : ℝ → ℝ} {D C B κ : ℝ} (hD : 0 ≤ D)
    (hcont : ContinuousOn g (Ici 0)) (hbdd : ∀ s, 0 ≤ s → |g s| ≤ B) (hκ : 1 ≤ κ)
    (hlap : |∫ s in Ioi 0, Real.exp (-(κ * s)) * g s| ≤ C * Real.exp (-(D * κ))) :
    |∫ s in (0 : ℝ)..D, Real.exp (κ * (D - s)) * g s| ≤ C + B := by
  have hκ0 : 0 < κ := by linarith
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd 0 le_rfl)
  have hdom : ∀ c : ℝ, IntegrableOn (fun s : ℝ => Real.exp (-κ * s) * B) (Ioi c) := fun c =>
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hκ0) c).mul_const B
  have hle : ∀ s, 0 ≤ s → ‖Real.exp (-(κ * s)) * g s‖ ≤ Real.exp (-κ * s) * B := fun s hs => by
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, neg_mul]
    exact mul_le_mul_of_nonneg_left (hbdd s hs) (Real.exp_pos _).le
  have hfcont : ContinuousOn (fun s : ℝ => Real.exp (-(κ * s)) * g s) (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul hcont
  have hint : ∀ c : ℝ, 0 ≤ c →
      IntegrableOn (fun s : ℝ => Real.exp (-(κ * s)) * g s) (Ioi c) := fun c hc =>
    have hsub : Ioi c ⊆ Ici 0 := fun s hs => hc.trans (le_of_lt hs)
    Integrable.mono' (hdom c)
      ((hfcont.mono hsub).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun s (hs : c < s) => hle s (hc.trans hs.le)))
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hint 0 le_rfl) (hint D hD)
  have htail : |∫ s in Ioi D, Real.exp (-(κ * s)) * g s| ≤ Real.exp (-(κ * D)) / κ * B := by
    have h := norm_integral_le_of_norm_le (hdom D)
      ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun s (hs : D < s) => hle s (hD.trans hs.le)))
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.2 hκ0) D, Real.norm_eq_abs,
      neg_div_neg_eq, neg_mul] at h
    exact h
  have hscale : ∫ s in (0 : ℝ)..D, Real.exp (κ * (D - s)) * g s
      = Real.exp (κ * D) * ∫ s in (0 : ℝ)..D, Real.exp (-(κ * s)) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hscale, eq_sub_of_add_eq hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h3 : |(∫ s in Ioi 0, Real.exp (-(κ * s)) * g s)
      - ∫ s in Ioi D, Real.exp (-(κ * s)) * g s|
      ≤ C * Real.exp (-(D * κ)) + Real.exp (-(κ * D)) / κ * B :=
    (abs_sub _ _).trans (add_le_add hlap htail)
  calc Real.exp (κ * D) * |(∫ s in Ioi 0, Real.exp (-(κ * s)) * g s)
        - ∫ s in Ioi D, Real.exp (-(κ * s)) * g s|
      ≤ Real.exp (κ * D) * (C * Real.exp (-(D * κ)) + Real.exp (-(κ * D)) / κ * B) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = C + B / κ := by
        rw [mul_comm D κ, Real.exp_neg]
        field_simp
    _ ≤ C + B := by
        gcongr
        exact div_le_self hB hκ

/-- The truncated transform tends to zero along the negative real axis. -/
private lemma tendsto_lapH_neg {g : ℝ → ℝ} {D B : ℝ} (hD : 0 ≤ D)
    (hcont : ContinuousOn g (Icc 0 D)) (hbdd : ∀ s ∈ Icc 0 D, |g s| ≤ B) :
    Tendsto (fun t : ℝ => lapH g D ((-t : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := D) (l := atTop)
    (F := fun (t : ℝ) (s : ℝ) => Complex.exp (((-t : ℝ) : ℂ) * ((D - s : ℝ) : ℂ)) * (g s : ℂ))
    (f := fun _ => (0 : ℂ)) (fun _ => B)
    (Eventually.of_forall fun t => by
      rw [uIoc_of_le hD]
      exact ((lapH_integrand_continuousOn hcont _).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((eventually_ge_atTop 0).mono fun t ht => Eventually.of_forall fun s hs => by
      rw [uIoc_of_le hD] at hs
      have hs' : s ∈ Icc 0 D := Ioc_subset_Icc_self hs
      simpa using norm_lapH_integrand_le (z := ((-t : ℝ) : ℂ)) hs' le_rfl
        (by simpa using ht) (hbdd s hs'))
    intervalIntegrable_const
    (by
      filter_upwards [(Set.countable_singleton D).ae_notMem volume] with s hsD hs
      rw [uIoc_of_le hD] at hs
      have hlt : 0 < D - s := sub_pos.2 (lt_of_le_of_ne hs.2 fun h => hsD (by simp [h]))
      have h1 : Tendsto (fun t : ℝ => Complex.exp (((-t : ℝ) : ℂ) * ((D - s : ℝ) : ℂ)))
          atTop (𝓝 0) := by
        rw [Complex.tendsto_exp_nhds_zero_iff]
        have h2 : (fun t : ℝ => (((-t : ℝ) : ℂ) * ((D - s : ℝ) : ℂ)).re)
            = fun t : ℝ => -t * (D - s) := by
          funext t
          simp
        rw [h2]
        exact tendsto_neg_atTop_atBot.atBot_mul_const hlt
      simpa using h1.mul_const (g s : ℂ))
  simpa [lapH] using h

/-- Under the Laplace decay hypothesis the truncated transform vanishes identically. -/
private lemma lapH_eq_zero {g : ℝ → ℝ} {D C K₀ B : ℝ} (hD : 0 ≤ D)
    (hcont : ContinuousOn g (Ici 0)) (hbdd : ∀ s, 0 ≤ s → |g s| ≤ B)
    (hlap : ∀ κ, K₀ ≤ κ →
      |∫ s in Ioi 0, Real.exp (-(κ * s)) * g s| ≤ C * Real.exp (-(D * κ)))
    (z : ℂ) : lapH g D z = 0 := by
  have hcont' : ContinuousOn g (Icc 0 D) := hcont.mono Icc_subset_Ici_self
  have hbdd' : ∀ s ∈ Icc 0 D, |g s| ≤ B := fun s hs => hbdd s hs.1
  have hdiff : Differentiable ℂ (lapH g D) := differentiable_lapH hD hcont' hbdd'
  have hleft : ∀ w : ℂ, w.re ≤ 0 → ‖lapH g D w‖ ≤ B * D := fun w hw => by
    simpa using norm_lapH_le hD hbdd' le_rfl hw
  have hright : ∀ w : ℂ, 0 ≤ w.re → ‖lapH g D w‖ ≤ B * D := fun w hw => by
    refine PhragmenLindelof.right_half_plane_of_bounded_on_real hdiff.diffContOnCl
      ⟨1, one_lt_two, D, ?_⟩ ?_ (fun x => hleft _ (by simp)) hw
    · refine Asymptotics.IsBigO.of_bound (B * D) (Eventually.of_forall fun u => ?_)
      have h := norm_lapH_le hD hbdd' (norm_nonneg u) (Complex.re_le_norm u)
      rw [Real.rpow_one, Real.norm_eq_abs, Real.abs_exp, mul_comm D]
      linarith
    · refine isBoundedUnder_of_eventually_le (a := C + B) ?_
      filter_upwards [eventually_ge_atTop (max K₀ 1)] with κ hκ
      rw [lapH_ofReal, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lapH_real_le hD hcont hbdd (le_of_max_le_right hκ)
        (hlap κ (le_of_max_le_left hκ))
  have hbound : ∀ w, ‖lapH g D w‖ ≤ B * D := fun w =>
    (le_total w.re 0).elim (hleft w) (hright w)
  have hconst : ∀ t : ℝ, lapH g D ((-t : ℝ) : ℂ) = lapH g D z := fun t =>
    hdiff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.2 ⟨B * D, by rintro _ ⟨w, rfl⟩; exact hbound w⟩) _ _
  have hlim := tendsto_lapH_neg hD hcont' hbdd'
  simp only [hconst] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- All polynomial moments in `e^{D - s}` vanish once the truncated transform vanishes. -/
private lemma integral_polynomial_exp_mul_eq_zero {g : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hcont : ContinuousOn g (Icc 0 D)) (hH : ∀ z, lapH g D z = 0) (p : Polynomial ℝ) :
    ∫ s in (0 : ℝ)..D, p.eval (Real.exp (D - s)) * g s = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hi : ∀ r : Polynomial ℝ,
        IntervalIntegrable (fun s : ℝ => r.eval (Real.exp (D - s)) * g s) volume 0 D := fun r =>
      ContinuousOn.intervalIntegrable_of_Icc hD
        ((Continuous.continuousOn (r.continuous.comp (by fun_prop))).mul hcont)
    simp only [Polynomial.eval_add, add_mul]
    rw [intervalIntegral.integral_add (hi p) (hi q), hp, hq, add_zero]
  | monomial n a =>
    have h0 : ∫ s in (0 : ℝ)..D, Real.exp ((n : ℝ) * (D - s)) * g s = 0 := by
      have h := hH ((n : ℝ) : ℂ)
      rw [lapH_ofReal] at h
      exact_mod_cast h
    simp only [Polynomial.eval_monomial, ← Real.exp_nat_mul, mul_assoc]
    rw [intervalIntegral.integral_const_mul, h0, mul_zero]

/-- Polynomials in `e^{D - s}` approximate `g` uniformly on `[0, D]`. -/
private lemma exists_polynomial_exp_near {g : ℝ → ℝ} {D : ℝ}
    (hcont : ContinuousOn g (Icc 0 D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ s ∈ Icc 0 D, |p.eval (Real.exp (D - s)) - g s| < ε := by
  have hψ : ContinuousOn (fun x : ℝ => g (D - Real.log x)) (Icc 1 (Real.exp D)) := by
    refine hcont.comp (continuousOn_const.sub (Real.continuousOn_log.mono fun x hx => ?_))
      fun x hx => ?_
    · exact (zero_lt_one.trans_le hx.1).ne'
    · have hx0 : 0 < x := zero_lt_one.trans_le hx.1
      exact ⟨sub_nonneg.2 ((Real.log_le_iff_le_exp hx0).2 hx.2),
        sub_le_self _ (Real.log_nonneg hx.1)⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 1 (Real.exp D) _ hψ ε hε
  refine ⟨p, fun s hs => ?_⟩
  have h := hp (Real.exp (D - s))
    ⟨Real.one_le_exp (sub_nonneg.2 hs.2), Real.exp_le_exp.2 (sub_le_self _ hs.1)⟩
  simpa using h

/-- **Laplace-support lemma.** Let `g` be continuous on `[0, ∞)` with `|g| ≤ B` there, and let
`D > 0`. If the Laplace transform `∫_{s > 0} e^{-κ s} g(s) ds` is bounded in absolute value by
`C e^{-D κ}` for every `κ ≥ K₀`, then `g` vanishes on `[0, D]`.

The hypothesis `0 < D` is needed: for `D = 0` the decay hypothesis holds for every bounded `g`
(with `C = B` and `K₀ = 1`), so `g 0 = 0` cannot follow. -/
theorem laplace_support_eq_zero {g : ℝ → ℝ} {D C K₀ B : ℝ} (hD : 0 < D)
    (hcont : ContinuousOn g (Ici 0)) (hbdd : ∀ s, 0 ≤ s → |g s| ≤ B)
    (hlap : ∀ κ, K₀ ≤ κ → |∫ s in Ioi 0, Real.exp (-(κ * s)) * g s| ≤ C * Real.exp (-(D * κ))) :
    ∀ s ∈ Icc 0 D, g s = 0 := by
  have hcont' : ContinuousOn g (Icc 0 D) := hcont.mono Icc_subset_Ici_self
  have hB : 0 ≤ B := (abs_nonneg _).trans (hbdd 0 le_rfl)
  have hH : ∀ z, lapH g D z = 0 := lapH_eq_zero hD.le hcont hbdd hlap
  have hgg : IntervalIntegrable (fun s => g s * g s) volume 0 D :=
    ContinuousOn.intervalIntegrable_of_Icc hD.le (hcont'.mul hcont')
  have hsq : ∫ s in (0 : ℝ)..D, g s * g s = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_)
      (intervalIntegral.integral_nonneg hD.le fun s _ => mul_self_nonneg _)
    have hBD : 0 < B * D + 1 := by positivity
    obtain ⟨p, hp⟩ := exists_polynomial_exp_near hcont' (div_pos hδ hBD)
    have hpi : IntervalIntegrable (fun s : ℝ => p.eval (Real.exp (D - s)) * g s) volume 0 D :=
      ContinuousOn.intervalIntegrable_of_Icc hD.le
        ((Continuous.continuousOn (p.continuous.comp (by fun_prop))).mul hcont')
    have hpg := integral_polynomial_exp_mul_eq_zero hD.le hcont' hH p
    have heq : ∫ s in (0 : ℝ)..D, g s * g s
        = ∫ s in (0 : ℝ)..D, (g s - p.eval (Real.exp (D - s))) * g s := by
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub hgg hpi, hpg, sub_zero]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := D)
      (C := δ / (B * D + 1) * B)
      (f := fun s : ℝ => (g s - p.eval (Real.exp (D - s))) * g s) (fun s hs => by
        rw [uIoc_of_le hD.le] at hs
        have hs' : s ∈ Icc 0 D := Ioc_subset_Icc_self hs
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]
        exact mul_le_mul (hp s hs').le (hbdd s hs'.1) (abs_nonneg _) (div_pos hδ hBD).le)
    rw [sub_zero, abs_of_pos hD, Real.norm_eq_abs] at hnorm
    have h1 : δ / (B * D + 1) * B * D ≤ δ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hBD]
      nlinarith [mul_nonneg hB hD.le]
    rw [heq, zero_add]
    exact (le_abs_self _).trans (hnorm.trans h1)
  have hae : (fun s => g s * g s) =ᵐ[volume.restrict (Ioc 0 D)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hD.le
      (Eventually.of_forall fun s => mul_self_nonneg (g s)) hgg).1 hsq
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have hzero : EqOn (fun s => g s * g s) 0 (Icc 0 D) :=
    Measure.eqOn_Icc_of_ae_eq volume hD.ne hae (hcont'.mul hcont') continuousOn_const
  intro s hs
  exact mul_self_eq_zero.1 (hzero hs)

end ThermalCrystals.Ground
