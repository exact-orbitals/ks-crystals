import ThermalCrystals.Ground.MovingSmearDeriv

/-!
# Moving-smear Piola comparison: the smear defect identity

Euclidean core of the moving-smear comparison, second part.

* `movingSmear_single` (D4): for one bump carried by the flow,
  `∫ η(x - φ_t y) Ψ(x) dx - ∫ η(x - y) Ψ(φ_t x) dx
     = ∫₀ᵗ ∫ η(x - φ_s y) D(Ψ ∘ φ_{t-s})(x) (v(φ_s y) - v(x)) dx ds`.
* `smearCorrection_test` (D5): the correction field carries the smear defect,
  `∫ DΨ · p = ∑ i, (∫ η(x - φ_t z_i) Ψ(x) dx - ∫ η(x - z_i) Ψ(φ_t x) dx)`.

Both hold for every `C¹` test function `Ψ`, with no support or growth condition: the profile `η`
has compact support, so every integrand is continuous with compact support.

The proof of D4 moves the bump to the origin (`x = φ_s y + u`), applies the fundamental theorem
of calculus in `s` at fixed `u` with the transport derivative D2, and exchanges the two
integrals. D5 sums D4 over the centres and uses the Piola test identity D3 at each time.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff Interval

namespace ThermalCrystals.Ground

namespace Transport

section MovingSmear

variable {n : ℕ} {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R V a : ℝ}
  {η : Phys → ℝ}

/-! ## The bump in coordinates centred at the moving centre -/

/-- The test function at the bump point `φ_s y + u` transported to time `t`, weighted by the
profile. -/
private def bumpValue (η : Phys → ℝ) (φ : ℝ → Phys → Phys) (Ψ : Phys → ℂ) (t : ℝ) (y : Phys)
    (s : ℝ) (u : Phys) : ℂ :=
  η u • Ψ (φ (t - s) (φ s y + u))

/-- The time derivative of `bumpValue`. -/
private def bumpRate (η : Phys → ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys) (Ψ : Phys → ℂ)
    (t : ℝ) (y : Phys) (s : ℝ) (u : Phys) : ℂ :=
  η u • fderiv ℝ Ψ (φ (t - s) (φ s y + u))
    (fderiv ℝ (φ (t - s)) (φ s y + u) (v (φ s y) - v (φ s y + u)))

private lemma bumpValue_hasDerivAt (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) {Ψ : Phys → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (y : Phys) (s : ℝ) (u : Phys) :
    HasDerivAt (fun σ => bumpValue η φ Ψ t y σ u) (bumpRate η v φ Ψ t y s u) s := by
  have hD2 := isFlowOf_transport_hasDerivAt hv hφ t s y u
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (φ (t - s) (φ s y + u))) (φ (t - s) (φ s y + u)) :=
    (hΨ.differentiable_one _).hasFDerivAt
  exact (hΨd.comp_hasDerivAt s hD2).const_smul (η u)

private lemma bumpRate_continuous (hη : Continuous η) (hv : FlowField v K K₂)
    (hφ : IsFlowOf v φ) {Ψ : Phys → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (y : Phys) :
    Continuous (Function.uncurry (bumpRate η v φ Ψ t y)) := by
  have hcurve : Continuous fun p : ℝ × Phys => φ p.1 y :=
    (hφ.continuous_curve y).comp continuous_fst
  have hw : Continuous fun p : ℝ × Phys => φ p.1 y + p.2 := hcurve.add continuous_snd
  have hτ : Continuous fun p : ℝ × Phys => t - p.1 := continuous_const.sub continuous_fst
  have hX : Continuous fun p : ℝ × Phys => φ (t - p.1) (φ p.1 y + p.2) :=
    (hφ.continuous_uncurry hv).comp (hτ.prodMk hw)
  have hA : Continuous fun p : ℝ × Phys => fderiv ℝ (φ (t - p.1)) (φ p.1 y + p.2) :=
    (hφ.continuous_fderiv_uncurry hv).comp (hτ.prodMk hw)
  have hvc : Continuous v := hv.contDiff.continuous
  have hvec : Continuous fun p : ℝ × Phys => v (φ p.1 y) - v (φ p.1 y + p.2) :=
    (hvc.comp hcurve).sub (hvc.comp hw)
  have hdΨ : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  exact (hη.comp continuous_snd).smul ((hdΨ.comp hX).clm_apply (hA.clm_apply hvec))

private lemma bumpRate_eq_zero (hη : GreenSmear a η) (Ψ : Phys → ℂ) (t : ℝ) (y : Phys) (s : ℝ)
    {u : Phys} (hu : u ∉ closedBall (0 : Phys) a) : bumpRate η v φ Ψ t y s u = 0 := by
  have hu' : a ≤ ‖u‖ := by
    rw [mem_closedBall_zero_iff, not_le] at hu
    exact hu.le
  rw [bumpRate, smearProfile_eq_zero_of_le hη hu', zero_smul]

/-- An integral against a translated profile, in coordinates centred at the translation. -/
private lemma integral_smear_translate (g : Phys → ℂ) (w : Phys) :
    ∫ x, η (x - w) • g x = ∫ u, η u • g (w + u) := by
  rw [← integral_add_left_eq_self (fun x => η (x - w) • g x) w]
  simp only [add_sub_cancel_left]

/-- A continuous function times a translated profile is integrable. -/
private lemma integrable_smear_translate_smul (hη : GreenSmear a η) (w : Phys) {g : Phys → ℂ}
    (hg : Continuous g) : Integrable fun x => η (x - w) • g x := by
  refine ((hη.smooth.continuous.comp (continuous_id.sub continuous_const)).smul
    hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall w a) fun x hx => ?_)
  have hx' : a ≤ ‖x - w‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx.le
  change η (x - w) • g x = 0
  rw [smearProfile_eq_zero_of_le hη hx', zero_smul]

private lemma bumpValue_integrable (hη : GreenSmear a η) (hv : FlowField v K K₂)
    (hφ : IsFlowOf v φ) {Ψ : Phys → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (y : Phys) (s : ℝ) :
    Integrable (bumpValue η φ Ψ t y s) := by
  have hg : Continuous fun u => Ψ (φ (t - s) (φ s y + u)) :=
    hΨ.continuous.comp ((hφ.continuous hv (t - s)).comp (continuous_const.add continuous_id))
  have h := integrable_smear_translate_smul hη 0 hg
  simp only [sub_zero] at h
  exact h

/-- The space integral on the right of D4, in coordinates centred at the moving centre. -/
private lemma movingSmear_rate_eq (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) {Ψ : Phys → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (y : Phys) (s : ℝ) :
    ∫ x, η (x - φ s y) • fderiv ℝ (fun x => Ψ (φ (t - s) x)) x (v (φ s y) - v x) =
      ∫ u, bumpRate η v φ Ψ t y s u := by
  rw [integral_smear_translate
    (fun x => fderiv ℝ (fun x => Ψ (φ (t - s) x)) x (v (φ s y) - v x)) (φ s y)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [bumpRate]
  rw [movingSmear_fderiv_comp hv hφ hΨ.differentiable_one]

/-- The space integral on the right of D4 is an integrable function of time on every bounded
interval. -/
private lemma movingSmear_rate_intervalIntegrable (hη : GreenSmear a η) (hv : FlowField v K K₂)
    (hφ : IsFlowOf v φ) {Ψ : Phys → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (y : Phys) (a' b' : ℝ) :
    IntervalIntegrable (fun s =>
      ∫ x, η (x - φ s y) • fderiv ℝ (fun x => Ψ (φ (t - s) x)) x (v (φ s y) - v x))
      volume a' b' := by
  simp_rw [movingSmear_rate_eq hv hφ hΨ t y]
  rw [intervalIntegrable_iff]
  exact (movingSmear_integrable_prod
    (bumpRate_continuous hη.smooth.continuous hv hφ hΨ t y)
    (fun s _ hu => bumpRate_eq_zero hη Ψ t y s hu) a' b').integral_prod_left

/-- Fundamental theorem of calculus under the space integral: if `H' s u` is the time derivative
of `H s u`, jointly continuous, and vanishes for `u` outside a fixed ball, then
`∫ H t - ∫ H 0 = ∫₀ᵗ ∫ H' s ds`. -/
private lemma integral_sub_eq_intervalIntegral {H H' : ℝ → Phys → ℂ} {ρ : ℝ} (t : ℝ)
    (hder : ∀ s u, HasDerivAt (fun σ => H σ u) (H' s u) s)
    (hcont : Continuous (Function.uncurry H'))
    (hsupp : ∀ s u, u ∉ closedBall (0 : Phys) ρ → H' s u = 0)
    (ht : Integrable (H t)) (h0 : Integrable (H 0)) :
    (∫ u, H t u) - ∫ u, H 0 u = ∫ s in (0 : ℝ)..t, ∫ u, H' s u := by
  rw [← integral_sub ht h0,
    intervalIntegral_integral_swap (movingSmear_integrable_prod hcont hsupp 0 t)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hc : Continuous fun s => H' s u := hcont.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s u)
    (hc.intervalIntegrable 0 t)).symm

/-! ## D4 and D5 -/

/-- **(D4) One moving bump.** The pointwise fundamental theorem of calculus for
`s ↦ Ψ(φ_{t-s}(φ_s y + u))`, integrated against `η(u) du`, then Fubini. The test function `Ψ`
is any `C¹` function. -/
theorem movingSmear_single (hη : GreenSmear a η) (h : LocalFlow c R V K K₂ v φ) {Ψ : Phys → ℂ}
    (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (y : Phys) :
    (∫ x, η (x - φ t y) • Ψ x) - ∫ x, η (x - y) • Ψ (φ t x) =
      ∫ s in (0 : ℝ)..t, ∫ x,
        η (x - φ s y) • fderiv ℝ (fun x => Ψ (φ (t - s) x)) x (v (φ s y) - v x) := by
  have hv := h.isField
  have hφ := h.isFlow
  have e1 : ∫ x, η (x - φ t y) • Ψ x = ∫ u, bumpValue η φ Ψ t y t u := by
    rw [integral_smear_translate Ψ (φ t y)]
    simp only [bumpValue, sub_self, hφ.zero]
  have e2 : ∫ x, η (x - y) • Ψ (φ t x) = ∫ u, bumpValue η φ Ψ t y 0 u := by
    rw [integral_smear_translate (fun x => Ψ (φ t x)) y]
    simp only [bumpValue, sub_zero, hφ.zero]
  rw [e1, e2]
  simp_rw [movingSmear_rate_eq hv hφ hΨ t y]
  exact integral_sub_eq_intervalIntegral t (fun s u => bumpValue_hasDerivAt hv hφ hΨ t y s u)
    (bumpRate_continuous hη.smooth.continuous hv hφ hΨ t y)
    (fun s _ hu => bumpRate_eq_zero hη Ψ t y s hu)
    (bumpValue_integrable hη hv hφ hΨ t y t) (bumpValue_integrable hη hv hφ hΨ t y 0)

/-- **(D5) The correction field carries the smear defect:**
`μ_t - (φ_t)_# μ_0 = -div p`, tested against `C¹` functions. The test function `Ψ` is any `C¹`
function. -/
theorem smearCorrection_test (hη : GreenSmear a η) (h : LocalFlow c R V K K₂ v φ)
    {Ψ : Phys → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (t : ℝ) (z : Fin n → Phys) :
    ∫ y, fderiv ℝ Ψ y (smearCorrection η v φ t z y) =
      ∑ i, ((∫ x, η (x - φ t (z i)) • Ψ x) - ∫ x, η (x - z i) • Ψ (φ t x)) := by
  have hv := h.isField
  have hφ := h.isFlow
  have hvc : Continuous v := hv.contDiff.continuous
  have hdΨ : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv one_ne_zero
  have hPc : Continuous fun p : ℝ × Phys =>
      piolaPush φ (t - p.1) (movingCurrent η v fun i => φ p.1 (z i)) p.2 :=
    continuous_piolaPush_movingCurrent hη.smooth.continuous hv hφ t z
  have hcont : Continuous (Function.uncurry fun (s : ℝ) (y : Phys) =>
      fderiv ℝ Ψ y (piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y)) :=
    (hdΨ.comp continuous_snd).clm_apply hPc
  have hsupp : ∀ (s : ℝ) (y : Phys), y ∉ closedBall c (R + a) →
      fderiv ℝ Ψ y (piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y) = 0 := by
    intro s y hy
    have hy' : R + a ≤ ‖y - c‖ := by
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      exact hy.le
    rw [piolaPush_movingCurrent_eq_zero hη h _ _ hy', map_zero]
  -- the derivative of the test function passes under the time integral, then Fubini
  have h1 : ∫ y, fderiv ℝ Ψ y (smearCorrection η v φ t z y) =
      ∫ s in (0 : ℝ)..t, ∫ y,
        fderiv ℝ Ψ y (piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y) := by
    rw [intervalIntegral_integral_swap (movingSmear_integrable_prod hcont hsupp 0 t)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hPy : Continuous fun s : ℝ =>
        piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y :=
      hPc.comp (continuous_id.prodMk continuous_const)
    exact ((fderiv ℝ Ψ y).intervalIntegral_comp_comm (hPy.intervalIntegrable 0 t)).symm
  -- at each time: the Piola test identity, then linearity in the current
  have h2 : ∀ s : ℝ,
      ∫ y, fderiv ℝ Ψ y (piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y) =
        ∑ i, ∫ x, η (x - φ s (z i)) •
          fderiv ℝ (fun x => Ψ (φ (t - s) x)) x (v (φ s (z i)) - v x) := by
    intro s
    have hC1 : ContDiff ℝ 1 fun x => Ψ (φ (t - s) x) := hΨ.comp (hφ.contDiff_one hv (t - s))
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable fun x =>
        η (x - φ s (z i)) •
          fderiv ℝ (fun x => Ψ (φ (t - s) x)) x (v (φ s (z i)) - v x) := fun i _ =>
      integrable_smear_translate_smul hη (φ s (z i))
        ((hC1.continuous_fderiv one_ne_zero).clm_apply (continuous_const.sub hvc))
    rw [← piola_test h hΨ (t - s), ← integral_finsetSum _ hint]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [movingCurrent, map_sum, map_smul]
  rw [h1, intervalIntegral.integral_congr fun s _ => h2 s,
    intervalIntegral.integral_finsetSum fun i _ =>
      movingSmear_rate_intervalIntegrable hη hv hφ hΨ t (z i) 0 t]
  exact Finset.sum_congr rfl fun i _ => (movingSmear_single hη h hΨ t (z i)).symm

end MovingSmear

end Transport

end ThermalCrystals.Ground
