import ThermalCrystals.Ground.MovingSmearIdentity

/-!
# Moving-smear Piola comparison: `L²` bounds

Euclidean core of the moving-smear comparison, third part.

* `smearCorrection_bound` (D7): the correction field `p` vanishes at distance `R + a` from the
  centre of the flow ball, is continuous, and
  `∫ ‖p‖² ≤ 2 (a B)² ε² ∫_{B(c, R + a)} N_r²` for `ε = exp(K|t|) - 1 ≤ 1` and every count radius
  `r ≥ a exp(K|t|)`. The counts are those of the initial centres.
* `piola_energy` (D8): the Piola push of a continuous field equals the field at distance at
  least `R` from the centre, and its energy on every concentric ball of radius at least `R` is at
  most `(1 + ε)²` times the energy of the field there.

Route of D7: Cauchy–Schwarz in time, Tonelli, the bound `‖Dφ_τ‖ ≤ exp(K|τ|)` with volume
preservation, the pointwise current bound D6, the comparison
`N_a(x; φ_s z) ≤ N_r(φ_{-s} x; z)` from the Lipschitz bound of `φ_{-s}`, invariance of the ball
of radius `R + a`, and `K|t| (exp(2K|t|) - 1)/2 ≤ 2 ε²`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff Interval

namespace ThermalCrystals.Ground

namespace Transport

section MovingSmear

variable {n : ℕ} {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R V a : ℝ}
  {η : Phys → ℝ}

/-! ## Geometry of the flow ball -/

/-- Every closed ball about the centre that contains the flow ball is its own preimage under
each flow map. -/
lemma preimage_closedBall (h : LocalFlow c R V K K₂ v φ) {ρ : ℝ} (hρ : R ≤ ρ) (τ : ℝ) :
    φ τ ⁻¹' closedBall c ρ = closedBall c ρ := by
  have hout : ∀ y, y ∉ closedBall c ρ → v y = 0 := fun y hy => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    exact h.support y (hρ.trans hy.le)
  ext y
  constructor
  · intro hy
    have h1 := h.isFlow.mapsTo_closedBall h.isField hout (-τ) hy
    rwa [h.isFlow.neg_apply h.isField] at h1
  · intro hy
    exact h.isFlow.mapsTo_closedBall h.isField hout τ hy

/-- At distance at least `R` from the centre the derivative of every flow map is the identity.
Beyond the sphere the field vanishes on a neighbourhood; on the sphere the claim follows by
continuity of the derivative. -/
private lemma fderiv_flow_eq_id (h : LocalFlow c R V K K₂ v φ) (t : ℝ) {y : Phys}
    (hy : R ≤ ‖y - c‖) : fderiv ℝ (φ t) y = ContinuousLinearMap.id ℝ Phys := by
  have hclosed : IsClosed {y : Phys | fderiv ℝ (φ t) y = ContinuousLinearMap.id ℝ Phys} :=
    isClosed_eq (h.isFlow.continuous_fderiv h.isField t) continuous_const
  have hsub : (closedBall c R)ᶜ ⊆
      {y : Phys | fderiv ℝ (φ t) y = ContinuousLinearMap.id ℝ Phys} := by
    intro x hx
    refine h.isFlow.fderiv_of_eventually_eq_zero h.isField ?_ t
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with x' hx'
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hx'
    exact h.support x' hx'.le
  have hy' : y ∈ closure (closedBall c R)ᶜ := by
    rw [closure_compl, interior_closedBall' c R, mem_compl_iff, mem_ball, dist_eq_norm, not_lt]
    exact hy
  exact closure_minimal hsub hclosed hy'

/-! ## D8: Piola energy -/

/-- **(D8) Piola energy (P6).** The pushed field equals the field outside the flow ball, and
on every concentric ball of radius at least `R` its energy grows by at most `(1+ε)²`. Hence
the change of the total field energy is `((1+ε)² - 1)` times the energy in the flow ball: the
field-energy change is local. -/
theorem piola_energy (h : LocalFlow c R V K K₂ v φ) (t : ℝ) {E : Phys → Phys}
    (hE : Continuous E) :
    (∀ y, R ≤ ‖y - c‖ → piolaPush φ t E y = E y) ∧
      ∀ ρ, R ≤ ρ →
        ∫ y in closedBall c ρ, ‖piolaPush φ t E y‖ ^ 2 ≤
          (1 + distortion K t) ^ 2 * ∫ y in closedBall c ρ, ‖E y‖ ^ 2 := by
  have hv := h.isField
  have hφ := h.isFlow
  refine ⟨fun y hy => ?_, fun ρ hρ => ?_⟩
  · rw [piolaPush, hφ.apply_of_eq_zero hv (h.support y hy), fderiv_flow_eq_id h t hy]
    rfl
  · have hpre := preimage_closedBall h hρ (-t)
    have hmp := hφ.measurePreserving hv h.traceFree (-t)
    have hme := hφ.measurableEmbedding hv (-t)
    have key : ∫ y in closedBall c ρ, ‖E (φ (-t) y)‖ ^ 2 =
        ∫ y in closedBall c ρ, ‖E y‖ ^ 2 := by
      have h0 := hmp.setIntegral_preimage_emb hme (fun y => ‖E y‖ ^ 2) (closedBall c ρ)
      rwa [hpre] at h0
    have hEφ : Continuous fun y => E (φ (-t) y) := hE.comp (hφ.continuous hv (-t))
    have hPc : Continuous (piolaPush φ t E) := piolaPush_continuous hv hφ t hE
    have hexp : 1 + distortion K t = Real.exp (K * |t|) := by
      rw [distortion]
      ring
    rw [← key, ← integral_const_mul]
    refine setIntegral_mono_on
      ((hPc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c ρ))
      (((hEφ.norm.pow 2).const_mul _).continuousOn.integrableOn_compact
        (isCompact_closedBall c ρ)) measurableSet_closedBall fun y _ => ?_
    have h1 : ‖piolaPush φ t E y‖ ≤ (1 + distortion K t) * ‖E (φ (-t) y)‖ := by
      rw [hexp]
      exact norm_piolaPush_le hv hφ t E y
    calc ‖piolaPush φ t E y‖ ^ 2 ≤ ((1 + distortion K t) * ‖E (φ (-t) y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (1 + distortion K t) ^ 2 * ‖E (φ (-t) y)‖ ^ 2 := mul_pow _ _ _

/-! ## Scalar lemmas for D7 -/

private lemma abs_le_abs_of_mem_uIoc {s t : ℝ} (hs : s ∈ Ι (0 : ℝ) t) : |s| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIoc_of_le ht] at hs
    rw [abs_of_pos hs.1, abs_of_nonneg ht]
    exact hs.2
  · rw [uIoc_of_ge ht] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos ht]
    linarith [hs.1]

/-- Cauchy–Schwarz in time: `‖∫ₐᵇ f‖² ≤ |b - a| ∫_{Ι a b} ‖f‖²` for continuous `f`. -/
private lemma sq_norm_intervalIntegral_le {f : ℝ → Phys} (hf : Continuous f) (a b : ℝ) :
    ‖∫ s in a..b, f s‖ ^ 2 ≤ |b - a| * ∫ s in Ι a b, ‖f s‖ ^ 2 := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ s in Ι a b, ‖f s‖ := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ s in Ι a b, ‖f s‖ ^ 2 := ⟨_, rfl⟩
  have hnorm : ‖∫ s in a..b, f s‖ ≤ I := by
    rw [hI]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have hL : ∫ _ in Ι a b, (1 : ℝ) = |b - a| := by
    rw [setIntegral_const, Measure.real, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _),
      smul_eq_mul, mul_one]
  have hfi : IntegrableOn (fun s => ‖f s‖) (Ι a b) := hf.norm.integrableOn_uIoc
  have hfi2 : IntegrableOn (fun s => ‖f s‖ ^ 2) (Ι a b) := (hf.norm.pow 2).integrableOn_uIoc
  have hq : 0 ≤ |b - a| * (|b - a| * J - I ^ 2) := by
    have h0 : 0 ≤ ∫ s in Ι a b, (|b - a| * ‖f s‖ - I) ^ 2 := integral_nonneg fun s => sq_nonneg _
    have h1 : ∫ s in Ι a b, (|b - a| * ‖f s‖ - I) ^ 2 =
        |b - a| ^ 2 * J - 2 * |b - a| * I * I + I ^ 2 * |b - a| := by
      have e : (fun s => (|b - a| * ‖f s‖ - I) ^ 2) = fun s =>
          |b - a| ^ 2 * ‖f s‖ ^ 2 - 2 * |b - a| * I * ‖f s‖ + I ^ 2 * 1 := by
        funext s
        ring
      have hA : IntegrableOn (fun s => |b - a| ^ 2 * ‖f s‖ ^ 2) (Ι a b) := hfi2.const_mul _
      have hB : IntegrableOn (fun s => 2 * |b - a| * I * ‖f s‖) (Ι a b) := hfi.const_mul _
      have hAB : IntegrableOn (fun s => |b - a| ^ 2 * ‖f s‖ ^ 2 - 2 * |b - a| * I * ‖f s‖)
          (Ι a b) := hA.sub hB
      have hC : IntegrableOn (fun _ : ℝ => I ^ 2 * 1) (Ι a b) :=
        continuous_const.integrableOn_uIoc
      rw [e, integral_add hAB hC, integral_sub hA hB, integral_const_mul, integral_const_mul,
        integral_const_mul, hL, ← hI, ← hJ]
    rw [h1] at h0
    linarith
  rcases (abs_nonneg (b - a)).eq_or_lt with h0 | hpos
  · have hab : b = a := by
      have h1 := abs_eq_zero.mp h0.symm
      linarith
    subst hab
    simp
  · have h2 : 0 ≤ |b - a| * J - I ^ 2 := (mul_nonneg_iff_of_pos_left hpos).mp hq
    have h3 : ‖∫ s in a..b, f s‖ ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [← hJ]
    linarith

/-- The time integral of the squared Piola factor: `K ∫_{Ι 0 t} exp(K|t - s|)² ds =
(exp(K|t|)² - 1) / 2`. -/
private lemma mul_integral_exp_sq (K t : ℝ) :
    K * ∫ s in Ι (0 : ℝ) t, Real.exp (K * |t - s|) ^ 2 = (Real.exp (K * |t|) ^ 2 - 1) / 2 := by
  rcases le_total 0 t with ht | ht
  · rw [uIoc_of_le ht, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_const_mul]
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => -(Real.exp (K * (t - s)) ^ 2) / 2)
        (K * Real.exp (K * |t - s|) ^ 2) s := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      rw [abs_of_nonneg (by linarith [hs.2] : (0 : ℝ) ≤ t - s)]
      have h1 : HasDerivAt (fun s => K * (t - s)) (K * -1) s :=
        ((hasDerivAt_id s).const_sub t).const_mul K
      have h2 := ((h1.exp.pow 2).neg).div_const 2
      convert h2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_neg, mul_one, neg_neg]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) 0 t)]
    simp only [sub_self, mul_zero, Real.exp_zero, one_pow, sub_zero, abs_of_nonneg ht]
    ring
  · rw [uIoc_of_ge ht, ← intervalIntegral.integral_of_le ht,
      ← intervalIntegral.integral_const_mul]
    have hd : ∀ s ∈ uIcc t (0 : ℝ), HasDerivAt (fun s => Real.exp (K * (s - t)) ^ 2 / 2)
        (K * Real.exp (K * |t - s|) ^ 2) s := by
      intro s hs
      rw [uIcc_of_le ht] at hs
      rw [abs_of_nonpos (by linarith [hs.1] : t - s ≤ 0), neg_sub]
      have h1 : HasDerivAt (fun s => K * (s - t)) (K * 1) s :=
        ((hasDerivAt_id s).sub_const t).const_mul K
      have h2 := (h1.exp.pow 2).div_const 2
      convert h2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) t 0)]
    simp only [zero_sub, mul_neg, sub_self, mul_zero, Real.exp_zero, one_pow, one_div,
      abs_of_nonpos ht]
    ring

/-- `K|t| (exp(2K|t|) - 1)/2 ≤ 2 ε²` for `ε = exp(K|t|) - 1 ≤ 1`. -/
private lemma distortion_scalar_bound {t : ℝ} (hK : 0 ≤ K) (ht : distortion K t ≤ 1) :
    K * |t| * ((Real.exp (K * |t|) ^ 2 - 1) / 2) ≤ 2 * distortion K t ^ 2 := by
  have hx0 : 0 ≤ K * |t| := mul_nonneg hK (abs_nonneg t)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = distortion K t := ⟨_, rfl⟩
  have hE : Real.exp (K * |t|) = 1 + ε := by
    rw [hε, distortion]
    ring
  have hx : K * |t| ≤ ε := by
    have h1 := Real.add_one_le_exp (K * |t|)
    linarith
  rw [← hε] at ht ⊢
  rw [hE]
  have hε0 : 0 ≤ ε := hx0.trans hx
  have h2 : ((1 + ε) ^ 2 - 1) / 2 = ε + ε ^ 2 / 2 := by ring
  rw [h2]
  have h1 : K * |t| * (ε + ε ^ 2 / 2) ≤ ε * (ε + ε ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right hx (add_nonneg hε0 (by positivity))
  nlinarith [mul_nonneg hε0 hε0, mul_nonneg (mul_nonneg hε0 hε0) (sub_nonneg.mpr ht)]

/-! ## Integral bounds for D7 -/

/-- `L²` bound of the Piola push: `∫ ‖Piola_τ F‖² ≤ exp(K|τ|)² ∫ ‖F‖²`. -/
private lemma integral_sq_norm_piolaPush_le (h : LocalFlow c R V K K₂ v φ) (τ : ℝ)
    {F : Phys → Phys} (hF : Integrable fun x => ‖F x‖ ^ 2) :
    ∫ y, ‖piolaPush φ τ F y‖ ^ 2 ≤ Real.exp (K * |τ|) ^ 2 * ∫ x, ‖F x‖ ^ 2 := by
  have hmp := h.isFlow.measurePreserving h.isField h.traceFree (-τ)
  have hme := h.isFlow.measurableEmbedding h.isField (-τ)
  have hint : Integrable fun y => ‖F (φ (-τ) y)‖ ^ 2 :=
    (hmp.integrable_comp_emb hme (g := fun x => ‖F x‖ ^ 2)).mpr hF
  rw [← hmp.integral_comp hme fun x => ‖F x‖ ^ 2, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) (hint.const_mul _)
    (Eventually.of_forall fun y => ?_)
  calc ‖piolaPush φ τ F y‖ ^ 2 ≤ (Real.exp (K * |τ|) * ‖F (φ (-τ) y)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_piolaPush_le h.isField h.isFlow τ F y) 2
    _ = Real.exp (K * |τ|) ^ 2 * ‖F (φ (-τ) y)‖ ^ 2 := mul_pow _ _ _

/-- A centre transported to within `a` of `x` started within `a exp(K|s|)` of `φ_{-s} x`. -/
private lemma ballCount_flow_le (hv : FlowField v K K₂) (hφ : IsFlowOf v φ) {s r : ℝ}
    (hr : a * Real.exp (K * |s|) ≤ r) (z : Fin n → Phys) (x : Phys) :
    ballCount (fun i => φ s (z i)) x a ≤ ballCount z (φ (-s) x) r := by
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : φ s (z i) ∈ closedBall x a
  · have hmem : z i ∈ closedBall (φ (-s) x) r := by
      rw [mem_closedBall, dist_eq_norm] at hi ⊢
      have h1 := hφ.norm_sub_le hv (-s) (φ s (z i)) x
      rw [hφ.neg_apply hv, abs_neg] at h1
      calc ‖z i - φ (-s) x‖ ≤ Real.exp (K * |s|) * ‖φ s (z i) - x‖ := h1
        _ ≤ Real.exp (K * |s|) * a := mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
        _ ≤ r := by
          rw [mul_comm]
          exact hr
    rw [indicator_of_mem hi, indicator_of_mem hmem]
  · rw [indicator_of_notMem hi]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

private lemma integrableOn_ballCount_sq (z : Fin n → Phys) (r : ℝ) (c : Phys) (ρ : ℝ) :
    IntegrableOn (fun x => ballCount z x r ^ 2) (closedBall c ρ) := by
  refine Measure.integrableOn_of_bounded (M := (n : ℝ) ^ 2)
    (isCompact_closedBall c ρ).measure_lt_top.ne
    ((measurable_ballCount z r).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ballCount_nonneg z x r) (ballCount_le_card z x r) 2

private lemma continuous_sq_norm_movingCurrent (hη : GreenSmear a η) (hv : FlowField v K K₂)
    (z : Fin n → Phys) : Continuous fun x => ‖movingCurrent η v z x‖ ^ 2 :=
  ((continuous_movingCurrent (X := Phys) hη.smooth.continuous hv.contDiff.continuous
    (ζ := fun _ => z) (fun _ => continuous_const) continuous_id).norm.pow 2)

private lemma sq_norm_movingCurrent_eq_zero (hη : GreenSmear a η)
    (h : LocalFlow c R V K K₂ v φ) (z : Fin n → Phys) {x : Phys}
    (hx : x ∉ closedBall c (R + a)) : ‖movingCurrent η v z x‖ ^ 2 = 0 := by
  rw [mem_closedBall, dist_eq_norm, not_le] at hx
  rw [movingCurrent_eq_zero hη h z hx.le, norm_zero]
  norm_num

/-- `L²` bound of the current of the transported centres by the counts of the initial centres at
the enlarged radius, over the invariant ball of radius `R + a`. -/
private lemma integral_sq_norm_movingCurrent_le {B : ℝ} (hη : GreenSmear a η)
    (hB : ∀ x, η x ≤ B) (h : LocalFlow c R V K K₂ v φ) {s r : ℝ}
    (hr : a * Real.exp (K * |s|) ≤ r) (z : Fin n → Phys) :
    ∫ x, ‖movingCurrent η v (fun i => φ s (z i)) x‖ ^ 2 ≤
      (K * a * B) ^ 2 * ∫ x in closedBall c (R + a), ballCount z x r ^ 2 := by
  have hv := h.isField
  have hφ := h.isFlow
  have ha := hη.radius_pos
  have hK : 0 ≤ K := hv.nonneg
  have hB0 : 0 ≤ B := (hη.nonneg 0).trans (hB 0)
  have hpre := preimage_closedBall h (ρ := R + a) (by linarith) (-s)
  have hmp := hφ.measurePreserving hv h.traceFree (-s)
  have hme := hφ.measurableEmbedding hv (-s)
  have hQ : ∫ x in closedBall c (R + a), ballCount z (φ (-s) x) r ^ 2 =
      ∫ x in closedBall c (R + a), ballCount z x r ^ 2 := by
    have h0 := hmp.setIntegral_preimage_emb hme (fun x => ballCount z x r ^ 2)
      (closedBall c (R + a))
    rwa [hpre] at h0
  have hint : IntegrableOn (fun x => ballCount z (φ (-s) x) r ^ 2) (closedBall c (R + a)) := by
    have h0 := (hmp.integrableOn_comp_preimage hme (f := fun x => ballCount z x r ^ 2)
      (s := closedBall c (R + a))).mpr (integrableOn_ballCount_sq z r c (R + a))
    rwa [hpre] at h0
  rw [← hQ, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun x hx => sq_norm_movingCurrent_eq_zero hη h (fun i => φ s (z i)) hx]
  refine setIntegral_mono_on
    ((continuous_sq_norm_movingCurrent hη hv _).continuousOn.integrableOn_compact
      (isCompact_closedBall c (R + a))) (hint.const_mul _) measurableSet_closedBall
    fun x _ => ?_
  have h1 : ‖movingCurrent η v (fun i => φ s (z i)) x‖ ≤
      K * a * B * ballCount z (φ (-s) x) r :=
    (movingCurrent_bound hη hB h _ x).1.trans
      (mul_le_mul_of_nonneg_left (ballCount_flow_le hv hφ hr z x)
        (mul_nonneg (mul_nonneg hK ha.le) hB0))
  calc ‖movingCurrent η v (fun i => φ s (z i)) x‖ ^ 2
      ≤ (K * a * B * ballCount z (φ (-s) x) r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (K * a * B) ^ 2 * ballCount z (φ (-s) x) r ^ 2 := mul_pow _ _ _

/-! ## D7: the correction field -/

/-- **(D7) `L²` bound of the correction field,** by Cauchy-Schwarz in time and Tonelli (no
vector-valued Minkowski inequality). The counts are those of the initial centres at the
enlarged radius `r ≥ a exp(K|t|)`, over the flow-invariant ball of radius `R + a`. The
correction vanishes outside that ball. -/
theorem smearCorrection_bound {B : ℝ} (hη : GreenSmear a η) (hB : ∀ x, η x ≤ B)
    (h : LocalFlow c R V K K₂ v φ) {t r : ℝ} (ht : distortion K t ≤ 1)
    (hr : a * Real.exp (K * |t|) ≤ r) (z : Fin n → Phys) :
    (∀ y, R + a ≤ ‖y - c‖ → smearCorrection η v φ t z y = 0) ∧
      Continuous (smearCorrection η v φ t z) ∧
      ∫ y, ‖smearCorrection η v φ t z y‖ ^ 2 ≤
        2 * (a * B) ^ 2 * distortion K t ^ 2 *
          ∫ x in closedBall c (R + a), ballCount z x r ^ 2 := by
  have hv := h.isField
  have hφ := h.isFlow
  have ha := hη.radius_pos
  have hK : 0 ≤ K := hv.nonneg
  obtain ⟨P, hP⟩ : ∃ P : ℝ → Phys → Phys, P = fun s y =>
      piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y := ⟨_, rfl⟩
  have hPdef : ∀ s y, P s y = piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y :=
    fun s y => by rw [hP]
  have hcorr : ∀ y, smearCorrection η v φ t z y = ∫ s in (0 : ℝ)..t, P s y := fun y => by
    rw [hP, smearCorrection]
  have hPc : Continuous (Function.uncurry P) := by
    rw [hP]
    exact continuous_piolaPush_movingCurrent hη.smooth.continuous hv hφ t z
  have hP0 : ∀ s y, R + a ≤ ‖y - c‖ → P s y = 0 := fun s y hy => by
    rw [hPdef]
    exact piolaPush_movingCurrent_eq_zero hη h _ _ hy
  refine ⟨fun y hy => ?_, ?_, ?_⟩
  · rw [hcorr]
    simp only [hP0 _ y hy]
    exact intervalIntegral.integral_zero
  · have hc : Continuous fun y => ∫ s in (0 : ℝ)..t, P s y :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun y s => P s y) (hPc.comp continuous_swap) 0 t
    have e : smearCorrection η v φ t z = fun y => ∫ s in (0 : ℝ)..t, P s y := funext hcorr
    rw [e]
    exact hc
  · obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ x in closedBall c (R + a), ballCount z x r ^ 2 := ⟨_, rfl⟩
    rw [← hQ]
    have hQ0 : 0 ≤ Q := by
      rw [hQ]
      exact integral_nonneg fun x => sq_nonneg _
    have hfc : Continuous (Function.uncurry fun (s : ℝ) (y : Phys) => ‖P s y‖ ^ 2) :=
      hPc.norm.pow 2
    have hfint : Integrable (Function.uncurry fun (s : ℝ) (y : Phys) => ‖P s y‖ ^ 2)
        ((volume.restrict (Ι (0 : ℝ) t)).prod volume) := by
      refine movingSmear_integrable_prod hfc (c := c) (ρ := R + a)
        (fun s y hy => ?_) 0 t
      rw [mem_closedBall, dist_eq_norm, not_le] at hy
      rw [hP0 s y hy.le, norm_zero]
      norm_num
    -- Cauchy–Schwarz in time at each point
    have hpt : ∀ y, ‖smearCorrection η v φ t z y‖ ^ 2 ≤
        |t| * ∫ s in Ι (0 : ℝ) t, ‖P s y‖ ^ 2 := fun y => by
      have h0 := sq_norm_intervalIntegral_le (f := fun s => P s y)
        (hPc.comp (continuous_id.prodMk continuous_const)) 0 t
      rw [sub_zero] at h0
      rw [hcorr]
      exact h0
    -- integrate over space and exchange the integrals
    have hsw : ∫ s in Ι (0 : ℝ) t, ∫ y, ‖P s y‖ ^ 2 = ∫ y, ∫ s in Ι (0 : ℝ) t, ‖P s y‖ ^ 2 :=
      integral_integral_swap hfint
    have hstep1 : ∫ y, ‖smearCorrection η v φ t z y‖ ^ 2 ≤
        |t| * ∫ s in Ι (0 : ℝ) t, ∫ y, ‖P s y‖ ^ 2 := by
      rw [hsw, ← integral_const_mul]
      exact integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
        (hfint.integral_prod_right.const_mul _) (Eventually.of_forall hpt)
    -- the space integral at each time
    have hstep2 : ∀ s ∈ Ι (0 : ℝ) t, ∫ y, ‖P s y‖ ^ 2 ≤
        Real.exp (K * |t - s|) ^ 2 * ((K * a * B) ^ 2 * Q) := by
      intro s hs
      have hs' : |s| ≤ |t| := abs_le_abs_of_mem_uIoc hs
      have hrs : a * Real.exp (K * |s|) ≤ r :=
        le_trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs' hK)) ha.le) hr
      have hjint : Integrable fun x => ‖movingCurrent η v (fun i => φ s (z i)) x‖ ^ 2 :=
        (continuous_sq_norm_movingCurrent hη hv _).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall c (R + a)) fun x hx =>
            sq_norm_movingCurrent_eq_zero hη h _ hx)
      simp only [hPdef]
      rw [hQ]
      exact (integral_sq_norm_piolaPush_le h (t - s) hjint).trans
        (mul_le_mul_of_nonneg_left (integral_sq_norm_movingCurrent_le hη hB h hrs z)
          (sq_nonneg _))
    have hstep3 : ∫ s in Ι (0 : ℝ) t, ∫ y, ‖P s y‖ ^ 2 ≤
        ∫ s in Ι (0 : ℝ) t, Real.exp (K * |t - s|) ^ 2 * ((K * a * B) ^ 2 * Q) :=
      setIntegral_mono_on hfint.integral_prod_left
        (Continuous.integrableOn_uIoc (by fun_prop)) measurableSet_uIoc hstep2
    calc ∫ y, ‖smearCorrection η v φ t z y‖ ^ 2
        ≤ |t| * ∫ s in Ι (0 : ℝ) t, Real.exp (K * |t - s|) ^ 2 * ((K * a * B) ^ 2 * Q) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep3 (abs_nonneg t))
      _ = (a * B) ^ 2 * Q *
            (K * |t| * (K * ∫ s in Ι (0 : ℝ) t, Real.exp (K * |t - s|) ^ 2)) := by
          rw [integral_mul_const]
          ring
      _ = (a * B) ^ 2 * Q * (K * |t| * ((Real.exp (K * |t|) ^ 2 - 1) / 2)) := by
          rw [mul_integral_exp_sq]
      _ ≤ (a * B) ^ 2 * Q * (2 * distortion K t ^ 2) :=
          mul_le_mul_of_nonneg_left (distortion_scalar_bound hK ht)
            (mul_nonneg (sq_nonneg _) hQ0)
      _ = 2 * (a * B) ^ 2 * distortion K t ^ 2 * Q := by ring

end MovingSmear

end Transport

end ThermalCrystals.Ground
