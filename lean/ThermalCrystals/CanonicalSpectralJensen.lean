module

public import ThermalCrystals.Defs

/-! # Detailed balance and Jensen's inequality for transitions

A transition `(j, i)` goes from the energy level `i` to the level `j`. With the Gibbs weight at
the source `i`, Jensen's inequality over the transitions bounds the mode `λ` of an operator by the
remainder `[H, A] + λA` and a term that is exponentially small in `βλ`. -/

@[expose] public noncomputable section

namespace ThermalCrystals

variable {ι : Type*}

/-- Canonical probability weight on the energy level `i`. -/
def canonicalGibbsWeight (β : ℝ) (E : ι → ℝ)
    (_hZ : Summable fun i => Real.exp (-β * E i)) (i : ι) : ℝ :=
  Real.exp (-β * E i) / (∑' l, Real.exp (-β * E l))

/-- The Gibbs-weighted squared transition entry, with the source weight at `k.2`. -/
def canonicalTransitionWeight (β : ℝ) (E : ι → ℝ)
    (hZ : Summable fun i => Real.exp (-β * E i)) (A : ι × ι → ℂ) (k : ι × ι) : ℝ :=
  canonicalGibbsWeight β E hZ k.2 * ‖A k‖ ^ 2

/-- Matrix entry of the mode remainder `[H, A] + λ A`. -/
def canonicalModeRemainder (E : ι → ℝ) (A : ι × ι → ℂ) (lam : ℝ) (k : ι × ι) : ℂ :=
  ((E k.1 - E k.2 + lam : ℝ) : ℂ) * A k

/-- Convergence conditions for the canonical partition sum, both transition
weights, and the absolute source-weighted energy pairing. -/
structure CanonicalSpectralData (β : ℝ) (E : ι → ℝ) (A : ι × ι → ℂ) : Prop where
  beta_pos : 0 < β
  partition_summable : Summable fun i => Real.exp (-β * E i)
  source_summable : Summable (canonicalTransitionWeight β E partition_summable A)
  target_summable : Summable fun k : ι × ι =>
    canonicalGibbsWeight β E partition_summable k.1 * ‖A k‖ ^ 2
  energy_abs_summable : Summable fun k : ι × ι =>
    canonicalTransitionWeight β E partition_summable A k * |E k.1 - E k.2|

namespace CanonicalSpectralData

variable {β : ℝ} {E : ι → ℝ} {A : ι × ι → ℂ}

/-- The source-weighted transition mass `p`. -/
def sourceMass (D : CanonicalSpectralData β E A) : ℝ :=
  ∑' k, canonicalTransitionWeight β E D.partition_summable A k

/-- The destination-weighted transition mass `q`. -/
def targetMass (D : CanonicalSpectralData β E A) : ℝ :=
  ∑' k : ι × ι, canonicalGibbsWeight β E D.partition_summable k.1 * ‖A k‖ ^ 2

/-- The real energy pairing, with energy change from the source to the destination. -/
def energyPairing (D : CanonicalSpectralData β E A) : ℝ :=
  ∑' k : ι × ι, canonicalTransitionWeight β E D.partition_summable A k * (E k.1 - E k.2)

/-- The quantity `r²`, the source-weighted squared norm of the mode remainder. -/
def remainderMass (D : CanonicalSpectralData β E A) (lam : ℝ)
    (_hR : Summable fun k : ι × ι =>
      canonicalTransitionWeight β E D.partition_summable (canonicalModeRemainder E A lam) k) : ℝ :=
  ∑' k, canonicalTransitionWeight β E D.partition_summable (canonicalModeRemainder E A lam) k

private theorem partition_pos [Nonempty ι]
    (hZ : Summable fun i => Real.exp (-β * E i)) :
    0 < ∑' i, Real.exp (-β * E i) := by
  let i : ι := Classical.choice ‹Nonempty ι›
  exact (Real.exp_pos _).trans_le (hZ.le_tsum i fun j _ => Real.exp_nonneg _)

theorem gibbsWeight_pos [Nonempty ι] (hZ : Summable fun i => Real.exp (-β * E i)) (i : ι) :
    0 < canonicalGibbsWeight β E hZ i :=
  div_pos (Real.exp_pos _) (partition_pos hZ)

variable [Nonempty ι] (D : CanonicalSpectralData β E A)

theorem transitionWeight_nonneg (k : ι × ι) :
    0 ≤ canonicalTransitionWeight β E D.partition_summable A k :=
  mul_nonneg (gibbsWeight_pos D.partition_summable k.2).le (sq_nonneg _)

theorem sourceMass_nonneg : 0 ≤ D.sourceMass :=
  tsum_nonneg D.transitionWeight_nonneg

theorem targetMass_nonneg : 0 ≤ D.targetMass :=
  tsum_nonneg fun k => mul_nonneg (gibbsWeight_pos D.partition_summable k.1).le (sq_nonneg _)

private theorem entries_zero_of_sourceMass_eq_zero (h : D.sourceMass = 0) (k : ι × ι) :
    A k = 0 := by
  have hw := D.source_summable.le_tsum k fun j _ => D.transitionWeight_nonneg j
  change canonicalTransitionWeight β E D.partition_summable A k ≤ D.sourceMass at hw
  rw [h] at hw
  have hz := le_antisymm hw (D.transitionWeight_nonneg k)
  rcases mul_eq_zero.mp hz with hz | hz
  · exact ((gibbsWeight_pos D.partition_summable k.2).ne' hz).elim
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- If the source mass is zero, then so is the target mass. -/
theorem targetMass_eq_zero (h : D.sourceMass = 0) : D.targetMass = 0 := by
  simp [targetMass, D.entries_zero_of_sourceMass_eq_zero h]

theorem targetMass_pos (hp : 0 < D.sourceMass) : 0 < D.targetMass := by
  by_contra! hq
  have hz := le_antisymm hq D.targetMass_nonneg
  have hA (k : ι × ι) : A k = 0 := by
    have hw := D.target_summable.le_tsum k fun j _ =>
      mul_nonneg (gibbsWeight_pos D.partition_summable j.1).le (sq_nonneg _)
    change canonicalGibbsWeight β E D.partition_summable k.1 * ‖A k‖ ^ 2 ≤ D.targetMass
      at hw
    rw [hz] at hw
    have heq := le_antisymm hw
      (mul_nonneg (gibbsWeight_pos D.partition_summable k.1).le (sq_nonneg _))
    rcases mul_eq_zero.mp heq with heq | heq
    · exact ((gibbsWeight_pos D.partition_summable k.1).ne' heq).elim
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp heq)
  simp [sourceMass, canonicalTransitionWeight, hA] at hp

theorem energy_summable : Summable fun k : ι × ι =>
    canonicalTransitionWeight β E D.partition_summable A k * (E k.1 - E k.2) := by
  apply Summable.of_abs
  simpa only [abs_mul, abs_of_nonneg (D.transitionWeight_nonneg _)] using D.energy_abs_summable

omit [Nonempty ι] in
private theorem weighted_exp (k : ι × ι) :
    canonicalTransitionWeight β E D.partition_summable A k *
        Real.exp (-β * (E k.1 - E k.2)) =
      canonicalGibbsWeight β E D.partition_summable k.1 * ‖A k‖ ^ 2 := by
  unfold canonicalTransitionWeight canonicalGibbsWeight
  calc
    _ = (Real.exp (-β * E k.2) * Real.exp (-β * (E k.1 - E k.2))) *
        (‖A k‖ ^ 2 / (∑' l, Real.exp (-β * E l))) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -β * E k.2 + -β * (E k.1 - E k.2) = -β * E k.1 by ring]
      ring

omit [Nonempty ι] in
/-- The exponential moment of the normalized transition weights is exactly `q/p`. -/
theorem normalized_exp_moment :
    (Summable fun k : ι × ι => (canonicalTransitionWeight β E D.partition_summable A k /
      D.sourceMass) * Real.exp (-β * (E k.1 - E k.2))) ∧
    (∑' k : ι × ι, (canonicalTransitionWeight β E D.partition_summable A k /
      D.sourceMass) * Real.exp (-β * (E k.1 - E k.2))) = D.targetMass / D.sourceMass := by
  have hterm (k : ι × ι) :
      (canonicalTransitionWeight β E D.partition_summable A k / D.sourceMass) *
          Real.exp (-β * (E k.1 - E k.2)) =
        (canonicalGibbsWeight β E D.partition_summable k.1 * ‖A k‖ ^ 2) / D.sourceMass := by
    rw [div_mul_eq_mul_div₀, D.weighted_exp]
  refine ⟨(D.target_summable.div_const D.sourceMass).congr fun k => (hterm k).symm, ?_⟩
  simp only [hterm, tsum_div_const, targetMass]

end CanonicalSpectralData

private theorem exp_jensen_tsum {w x : ι → ℝ} (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : (∑' i, w i) = 1) (hx : Summable fun i => w i * x i)
    (he : Summable fun i => w i * Real.exp (x i)) :
    Real.exp (∑' i, w i * x i) ≤ ∑' i, w i * Real.exp (x i) := by
  let m := ∑' i, w i * x i
  have hwm := hw.mul_left (1 - m)
  have htan : Summable fun i => Real.exp m * (w i * x i + (1 - m) * w i) :=
    (hx.add hwm).mul_left (Real.exp m)
  have hpoint (i : ι) :
      Real.exp m * (w i * x i + (1 - m) * w i) ≤ w i * Real.exp (x i) := by
    calc
      _ = w i * Real.exp m * (x i - m + 1) := by ring
      _ ≤ w i * Real.exp m * Real.exp (x i - m) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x i - m))
          (mul_nonneg (hw0 i) (Real.exp_nonneg m))
      _ = _ := by rw [mul_assoc, ← Real.exp_add, show m + (x i - m) = x i by ring]
  have hle := Summable.tsum_le_tsum hpoint htan he
  have htotal : (∑' i, w i * x i) + (1 - m) = 1 := by unfold m; ring
  rwa [tsum_mul_left, hx.tsum_add hwm, tsum_mul_left, hw1, mul_one, htotal, mul_one] at hle

variable [Nonempty ι] {β : ℝ} {E : ι → ℝ} {A : ι × ι → ℂ}

/-- The canonical spectral Jensen inequality. -/
theorem spectral_jensen_kms (D : CanonicalSpectralData β E A) (hp : 0 < D.sourceMass) :
    β⁻¹ * D.sourceMass * Real.log (D.sourceMass / D.targetMass) ≤ D.energyPairing := by
  let w : ι × ι → ℝ := fun k =>
    canonicalTransitionWeight β E D.partition_summable A k / D.sourceMass
  let x : ι × ι → ℝ := fun k => -β * (E k.1 - E k.2)
  have hw1 : (∑' k, w k) = 1 := by
    change (∑' k, canonicalTransitionWeight β E D.partition_summable A k / D.sourceMass) = 1
    rw [tsum_div_const]
    exact div_self hp.ne'
  have hterm (k : ι × ι) : w k * x k = (-β / D.sourceMass) *
      (canonicalTransitionWeight β E D.partition_summable A k * (E k.1 - E k.2)) := by
    dsimp [w, x]
    ring
  have hmean : (∑' k, w k * x k) = (-β / D.sourceMass) * D.energyPairing := by
    simp only [hterm, tsum_mul_left, CanonicalSpectralData.energyPairing]
  have hJ := exp_jensen_tsum (D.source_summable.div_const D.sourceMass)
    (fun k => div_nonneg (D.transitionWeight_nonneg k) hp.le) hw1
    ((D.energy_summable.mul_left (-β / D.sourceMass)).congr fun k => (hterm k).symm)
    D.normalized_exp_moment.1
  change Real.exp (∑' k, w k * x k) ≤
    (∑' k : ι × ι, (canonicalTransitionWeight β E D.partition_summable A k / D.sourceMass) *
      Real.exp (-β * (E k.1 - E k.2))) at hJ
  rw [D.normalized_exp_moment.2, hmean] at hJ
  have h := (Real.le_log_iff_exp_le (div_pos (D.targetMass_pos hp) hp)).2 hJ
  rw [Real.log_div (D.targetMass_pos hp).ne' hp.ne'] at h
  rw [Real.log_div hp.ne' (D.targetMass_pos hp).ne']
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ D.sourceMass / β by positivity [D.beta_pos])
  have hcancel : D.sourceMass / β * (-β / D.sourceMass) = -1 := by
    field_simp [D.beta_pos.ne', hp.ne']
  rw [← mul_assoc, hcancel] at hm
  linear_combination hm

private theorem mode_cross_le (D : CanonicalSpectralData β E A) (lam : ℝ)
    (hR : Summable fun k : ι × ι =>
      canonicalTransitionWeight β E D.partition_summable (canonicalModeRemainder E A lam) k) :
    D.energyPairing + lam * D.sourceMass ≤
      Real.sqrt D.sourceMass * Real.sqrt (D.remainderMass lam hR) := by
  let w := canonicalTransitionWeight β E D.partition_summable A
  let v := canonicalTransitionWeight β E D.partition_summable (canonicalModeRemainder E A lam)
  let d : ι × ι → ℝ := fun k => E k.1 - E k.2 + lam
  have hw (k : ι × ι) : 0 ≤ w k := D.transitionWeight_nonneg k
  have hv (k : ι × ι) : 0 ≤ v k :=
    mul_nonneg (CanonicalSpectralData.gibbsWeight_pos D.partition_summable k.2).le (sq_nonneg _)
  have hv_eq (k : ι × ι) : v k = w k * d k ^ 2 := by
    simp only [v, w, d, canonicalTransitionWeight, canonicalModeRemainder, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hW : Summable fun k => (Real.sqrt (w k)) ^ (2 : ℝ) := by
    simpa only [Real.rpow_two, Real.sq_sqrt (hw _)] using D.source_summable
  have hV : Summable fun k => (Real.sqrt (v k)) ^ (2 : ℝ) := by
    simpa only [Real.rpow_two, Real.sq_sqrt (hv _)] using hR
  have hCS := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun k => Real.sqrt_nonneg (w k))
    (fun k => Real.sqrt_nonneg (v k)) hW hV
  have hbound : (∑' k, Real.sqrt (w k) * Real.sqrt (v k)) ≤
      Real.sqrt D.sourceMass * Real.sqrt (D.remainderMass lam hR) := by
    change (∑' k, Real.sqrt (w k) * Real.sqrt (v k)) ≤
      Real.sqrt (∑' k, w k) * Real.sqrt (∑' k, v k)
    simpa only [Real.rpow_two, Real.sq_sqrt (hw _), Real.sq_sqrt (hv _),
      ← Real.sqrt_eq_rpow] using hCS.2
  have hpoint (k : ι × ι) : w k * d k ≤ Real.sqrt (w k) * Real.sqrt (v k) := by
    rw [hv_eq, Real.sqrt_mul (hw k), Real.sqrt_sq_eq_abs, ← mul_assoc, Real.mul_self_sqrt (hw k)]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw k)
  have hterm (k : ι × ι) : w k * d k = w k * (E k.1 - E k.2) + lam * w k := by
    dsimp [d]
    ring
  have hs : Summable fun k => lam * w k := D.source_summable.mul_left lam
  have he : Summable fun k => w k * (E k.1 - E k.2) := D.energy_summable
  have hcross := (he.add hs).congr fun k => (hterm k).symm
  have hle := (Summable.tsum_le_tsum hpoint hcross hCS.1).trans hbound
  rw [show (∑' k, w k * d k) = D.energyPairing + lam * D.sourceMass by
    simp only [hterm, he.tsum_add hs, tsum_mul_left]
    rfl] at hle
  exact hle

/-- `λ p ≤ √p r + β⁻¹ p log (q / p)`, where `p` and `q` are the source and target masses and `r²` is
the mass of the remainder. -/
theorem thermal_mode_log_bound (D : CanonicalSpectralData β E A) (lam : ℝ)
    (hR : Summable fun k : ι × ι =>
      canonicalTransitionWeight β E D.partition_summable (canonicalModeRemainder E A lam) k) :
    lam * D.sourceMass ≤
      Real.sqrt D.sourceMass * Real.sqrt (D.remainderMass lam hR) +
        β⁻¹ * D.sourceMass * Real.log (D.targetMass / D.sourceMass) := by
  rcases D.sourceMass_nonneg.eq_or_lt with hz | hp
  · simp [← hz]
  have hK := spectral_jensen_kms D hp
  have hC := mode_cross_le D lam hR
  rw [Real.log_div hp.ne' (D.targetMass_pos hp).ne'] at hK
  rw [Real.log_div (D.targetMass_pos hp).ne' hp.ne']
  linear_combination hC + hK

/-- The entropy remainder is bounded by its value at
`p = q * exp (-β * lam / 4 - 1)`. -/
private theorem entropy_remainder_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hβ : 0 < β)
    (lam : ℝ) :
    β⁻¹ * p * Real.log (q / p) ≤
      lam * p / 4 + (q / (Real.exp 1 * β)) * Real.exp (-β * lam / 4) := by
  let t := q * Real.exp (-β * lam / 4 - 1)
  have ht : 0 < t := mul_pos hq (Real.exp_pos _)
  have hlog : Real.log (q / p) = Real.log (t / p) + β * lam / 4 + 1 := by
    rw [Real.log_div hq.ne' hp.ne', Real.log_div ht.ne' hp.ne']
    dsimp only [t]
    rw [Real.log_mul hq.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hp))
    (show 0 ≤ β⁻¹ * p by positivity)
  have ht_div : β⁻¹ * p * (t / p) = t / β := by field_simp
  have ht_exp : t / β = (q / (Real.exp 1 * β)) * Real.exp (-β * lam / 4) := by
    dsimp only [t]
    rw [Real.exp_sub]
    field_simp [Real.exp_ne_zero]
  have hlinear : β⁻¹ * p * (β * lam / 4) = lam * p / 4 := by field_simp
  rw [hlog, mul_add, mul_add, hlinear]
  rw [mul_sub, ht_div, ht_exp, mul_one] at h
  linarith

/-- `λ² p ≤ 2 r² + (2 q / (e β)) λ exp (-β λ / 4)`. -/
theorem thermal_mode_bound (D : CanonicalSpectralData β E A) {lam : ℝ} (hlam : 0 < lam)
    (hR : Summable fun k : ι × ι =>
      canonicalTransitionWeight β E D.partition_summable (canonicalModeRemainder E A lam) k) :
    lam ^ 2 * D.sourceMass ≤ 2 * D.remainderMass lam hR +
      (2 * D.targetMass / (Real.exp 1 * β)) * lam * Real.exp (-β * lam / 4) := by
  have hr : 0 ≤ D.remainderMass lam hR := tsum_nonneg fun k =>
    mul_nonneg (CanonicalSpectralData.gibbsWeight_pos D.partition_summable k.2).le (sq_nonneg _)
  rcases D.sourceMass_nonneg.eq_or_lt with hz | hp
  · simp only [← hz, D.targetMass_eq_zero hz.symm, mul_zero, zero_mul, zero_div, add_zero]
    positivity
  have hYoung : Real.sqrt D.sourceMass * Real.sqrt (D.remainderMass lam hR) ≤
      lam * D.sourceMass / 4 + D.remainderMass lam hR / lam := by
    apply (le_of_mul_le_mul_left (a := lam) ?_ hlam)
    rw [mul_add, mul_div_cancel₀ _ hlam.ne']
    nlinarith [sq_nonneg (lam * Real.sqrt D.sourceMass / 2 -
        Real.sqrt (D.remainderMass lam hR)),
      Real.sq_sqrt hp.le, Real.sq_sqrt hr,
      congrArg (fun y => lam ^ 2 * y) (Real.sq_sqrt hp.le)]
  have hLog := thermal_mode_log_bound D lam hR
  have hEnt := entropy_remainder_le hp (D.targetMass_pos hp) D.beta_pos lam
  have hHalf : lam * D.sourceMass / 2 ≤ D.remainderMass lam hR / lam +
      (D.targetMass / (Real.exp 1 * β)) * Real.exp (-β * lam / 4) := by
    linarith
  have hScaled := mul_le_mul_of_nonneg_left hHalf (show 0 ≤ 2 * lam by positivity)
  have hcancel : lam * (D.remainderMass lam hR / lam) = D.remainderMass lam hR := by
    field_simp
  rw [mul_add, mul_assoc 2 lam (D.remainderMass lam hR / lam), hcancel] at hScaled
  linear_combination hScaled

end ThermalCrystals
