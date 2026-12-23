module

public import ThermalCrystals.Ground.SelectedSpectatorKinetic
public import ThermalCrystals.Ground.TranslatedProfile

/-! # A cutoff of one spectator divided by the root of the count

The cutoff of spectator `i` is divided by the square root of one plus the smooth count of the
others. The sum of the squared weights over the spectators is at most one. The derivatives of
the weight and the commutator with the kinetic operator are bounded by the local count.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier ForceBalance RadialCountCutoff LocalEnergy

variable {S : Lattice} {n : ℕ}

/-- The inverse square root of a positive multiplier. -/
def invSqrtRep (g : Rep n) (hg : ∀ q, 0 < g q) : Rep n :=
  ⟨fun q => (√(g q))⁻¹, (Real.continuous_sqrt.comp g.continuous).inv₀
    fun q => (Real.sqrt_pos.2 (hg q)).ne'⟩

/-- The derivatives of the inverse square root of a positive multiplier. -/
def invSqrtJet {g : Rep n} (D : Derivatives S g) (hg : ∀ q, 0 < g q) :
    Derivatives S (invSqrtRep g hg) :=
  let r := invSqrtRep g hg
  let r' (j : Fin n) (a : Fin 3) : Rep n := (-(1 / 2) : ℝ) • (r ^ 3 * D.d j a)
  have first (j : Fin n) (a : Fin 3) : WeightedDerivatives.Along S j a r (r' j a) := fun q t => by
    have pos := Real.sqrt_pos.2 (hg (sectorDisplace S (sectorAxis j a t) q))
    refine (((D.first j a q t).sqrt (hg _).ne').inv pos.ne').congr_deriv ?_
    change -(D.d j a _ / (2 * √(g _))) / √(g _) ^ 2 = -(1 / 2) * ((√(g _))⁻¹ ^ 3 * D.d j a _)
    field_simp
  { d := r'
    dd := fun j a => (-(1 / 2) : ℝ) • ((3 : ℝ) • (r ^ 2 * r' j a) * D.d j a + r ^ 3 * D.dd j a)
    first := first
    second := fun j a q t => by
      refine ((((first j a q t).pow 3).mul (D.second j a q t)).const_mul (-(1 / 2) : ℝ)).congr_deriv
        ?_
      change _ = -(1 / 2) * (3 * (r _ ^ 2 * r' j a _) * D.d j a _ + r _ ^ 3 * D.dd j a _)
      norm_num only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
      ring }

variable {P Q : WeightedDerivatives.Profile S} {A B : ℝ} {U : Set Cell}

theorem otherCount_pos (hP : ProfileBound P A) (i : Fin n) (q : SectorConfig n) :
    0 < otherCount P.val i q :=
  one_pos.trans_le (hP.otherCount_ge_one i q)

/-- The cutoff `Q` of spectator `i` divided by the root of the count of the others. -/
def inverseWeight (Q : WeightedDerivatives.Profile S) (hP : ProfileBound P A) (i : Fin n) : Rep n :=
  tagCut i Q.val * invSqrtRep (otherCount P.val i) (otherCount_pos hP i)

/-- The derivatives of the weight. -/
def inverseWeightJet (Q : WeightedDerivatives.Profile S) (hP : ProfileBound P A) (i : Fin n) :
    Derivatives S (inverseWeight Q hP i) :=
  productJet (tagCutJet i Q) (invSqrtJet (otherCountJet P i) (otherCount_pos hP i))

theorem inverseWeight_apply (hP : ProfileBound P A) (i : Fin n) (q : SectorConfig n) :
    inverseWeight Q hP i q = Q.val (q i).1 * (√(otherCount P.val i q))⁻¹ := rfl

theorem inverseWeight_sq (hP : ProfileBound P A) (i : Fin n) (q : SectorConfig n) :
    inverseWeight Q hP i q ^ 2 = Q.val (q i).1 ^ 2 / otherCount P.val i q := by
  rw [inverseWeight_apply, mul_pow, inv_pow, Real.sq_sqrt (otherCount_pos hP i q).le,
    div_eq_mul_inv]

theorem otherCount_perm (f : C(Cell, ℝ)) (i : Fin n) (τ : Equiv.Perm (Fin n))
    (q : SectorConfig n) : otherCount f i (q ∘ τ) = otherCount f (τ i) q := by
  rw [otherCount_apply, otherCount_apply]
  refine congrArg _ (Finset.sum_equiv τ (fun j => ?_) fun _ _ => rfl)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact not_congr τ.injective.eq_iff.symm

theorem inverseWeight_perm (hP : ProfileBound P A) (i : Fin n) (τ : Equiv.Perm (Fin n))
    (q : SectorConfig n) : inverseWeight Q hP i (q ∘ τ) = inverseWeight Q hP (τ i) q := by
  rw [inverseWeight_apply, inverseWeight_apply, otherCount_perm]
  rfl

/-- The squared weights of all spectators add up to at most one. -/
theorem sum_inverseWeight_sq_le (hP : ProfileBound P A) (hQP : ∀ θ, Q.val θ ^ 2 ≤ P.val θ)
    (q : SectorConfig n) : ∑ i, inverseWeight Q hP i q ^ 2 ≤ 1 := by
  let T := ∑ j, Q.val (q j).1 ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => sq_nonneg _
  have each (i : Fin n) : inverseWeight Q hP i q ^ 2 ≤ Q.val (q i).1 ^ 2 / T := by
    rcases (sq_nonneg (Q.val (q i).1)).eq_or_lt with h | h
    · rw [inverseWeight_sq, ← h, zero_div, zero_div]
    · have hT' : 0 < T := h.trans_le
        (Finset.single_le_sum (f := fun j => Q.val (q j).1 ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i))
      rw [inverseWeight_sq]
      refine div_le_div_of_nonneg_left h.le hT' ?_
      rw [otherCount_apply]
      simp only [T]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact add_le_add ((hQP _).trans (hP.le_one _)) (Finset.sum_le_sum fun j _ => hQP _)
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  rw [← Finset.sum_div]
  exact div_self_le_one T

theorem otherCountJet_other {i j : Fin n} (h : j ≠ i) (a : Fin 3) (q : SectorConfig n) :
    (otherCountJet P i).d j a q = P.d a (q j).1 ∧
      (otherCountJet P i).dd j a q = P.dd a (q j).1 := by
  simp only [otherCountJet, ContinuousMap.sum_apply]
  constructor <;> rw [Finset.sum_eq_single_of_mem j (by simp [h])]
  · simp [tagCutJet, tagCut]
  · intro k _ hk
    simp [tagCutJet, hk]
  · simp [tagCutJet, tagCut]
  · intro k _ hk
    simp [tagCutJet, hk]

theorem inverseWeightJet_self (hP : ProfileBound P A) (i : Fin n) (a : Fin 3)
    (q : SectorConfig n) :
    (inverseWeightJet Q hP i).d i a q = Q.d a (q i).1 * (√(otherCount P.val i q))⁻¹ ∧
      (inverseWeightJet Q hP i).dd i a q =
        Q.dd a (q i).1 * (√(otherCount P.val i q))⁻¹ := by
  have zero : (otherCountJet P i).d i a q = 0 ∧ (otherCountJet P i).dd i a q = 0 := by
    simp only [otherCountJet, ContinuousMap.sum_apply]
    constructor <;> refine Finset.sum_eq_zero fun j hj => ?_ <;>
      simp [tagCutJet, Finset.ne_of_mem_erase hj]
  let r := (√(otherCount P.val i q))⁻¹
  have own : (tagCutJet i Q).d i a q = Q.d a (q i).1 ∧
      (tagCutJet i Q).dd i a q = Q.dd a (q i).1 := by
    simp [tagCutJet, tagCut]
  constructor
  · change (tagCutJet i Q).d i a q * r +
      Q.val (q i).1 * (-(1 / 2) * (r ^ 3 * (otherCountJet P i).d i a q)) = _
    rw [zero.1, own.1]
    ring
  · change ((tagCutJet i Q).dd i a q * r +
        (tagCutJet i Q).d i a q * (-(1 / 2) * (r ^ 3 * (otherCountJet P i).d i a q))) +
      ((tagCutJet i Q).d i a q * (-(1 / 2) * (r ^ 3 * (otherCountJet P i).d i a q)) +
        Q.val (q i).1 * (-(1 / 2) * (3 * (r ^ 2 * (-(1 / 2) *
          (r ^ 3 * (otherCountJet P i).d i a q))) * (otherCountJet P i).d i a q +
            r ^ 3 * (otherCountJet P i).dd i a q))) = _
    rw [zero.1, zero.2, own.2]
    ring

theorem inverseWeightJet_other (hP : ProfileBound P A) {i j : Fin n} (h : j ≠ i) (a : Fin 3)
    (q : SectorConfig n) :
    (inverseWeightJet Q hP i).d j a q =
        Q.val (q i).1 * (-(1 / 2) * ((√(otherCount P.val i q))⁻¹ ^ 3 * P.d a (q j).1)) ∧
      (inverseWeightJet Q hP i).dd j a q =
        Q.val (q i).1 * (3 / 4 * (√(otherCount P.val i q))⁻¹ ^ 5 * P.d a (q j).1 ^ 2 -
          1 / 2 * (√(otherCount P.val i q))⁻¹ ^ 3 * P.dd a (q j).1) := by
  obtain ⟨one, two⟩ := otherCountJet_other (P := P) h a q
  let r := (√(otherCount P.val i q))⁻¹
  have own : (tagCutJet i Q).d j a q = 0 ∧ (tagCutJet i Q).dd j a q = 0 := by
    simp [tagCutJet, h.symm]
  constructor
  · change (tagCutJet i Q).d j a q * r +
      Q.val (q i).1 * (-(1 / 2) * (r ^ 3 * (otherCountJet P i).d j a q)) = _
    rw [one, own.1]
    ring
  · change ((tagCutJet i Q).dd j a q * r +
        (tagCutJet i Q).d j a q * (-(1 / 2) * (r ^ 3 * (otherCountJet P i).d j a q))) +
      ((tagCutJet i Q).d j a q * (-(1 / 2) * (r ^ 3 * (otherCountJet P i).d j a q)) +
        Q.val (q i).1 * (-(1 / 2) * (3 * (r ^ 2 * (-(1 / 2) *
          (r ^ 3 * (otherCountJet P i).d j a q))) * (otherCountJet P i).d j a q +
            r ^ 3 * (otherCountJet P i).dd j a q))) = _
    rw [one, two, own.1, own.2]
    ring

theorem invSqrt_mem (hP : ProfileBound P A) (i : Fin n) (q : SectorConfig n) :
    0 ≤ (√(otherCount P.val i q))⁻¹ ∧ (√(otherCount P.val i q))⁻¹ ≤ 1 :=
  ⟨inv_nonneg.2 (Real.sqrt_nonneg _),
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (hP.otherCount_ge_one i q))⟩

/-- The derivatives in a coordinate vanish when that spectator is outside the ball. -/
theorem inverseWeightJet_zero (hP : ProfileBound P A) (jP : ProfileJetBound P U B)
    (jQ : ProfileJetBound Q U B) (i j : Fin n) (a : Fin 3) (q : SectorConfig n)
    (hj : (q j).1 ∉ U) : (inverseWeightJet Q hP i).d j a q = 0 := by
  by_cases h : j = i
  · subst h
    rw [(inverseWeightJet_self hP j a q).1, jQ.d_zero a _ hj, zero_mul]
  · rw [(inverseWeightJet_other hP h a q).1, jP.d_zero a _ hj]
    ring

/-- The squared gradient of the weight of one spectator is bounded. -/
theorem inverseWeightJet_sq_le (hP : ProfileBound P A) (hA : 0 ≤ A)
    (jQ : ProfileJetBound Q U B) (hQ : ∀ θ, |Q.val θ| ≤ 1) (i : Fin n) (q : SectorConfig n) :
    ∑ j, ∑ a, (inverseWeightJet Q hP i).d j a q ^ 2 ≤
      U.indicator (fun _ => (1 : ℝ)) (q i).1 * (A + 3 * B ^ 2) := by
  obtain ⟨r0, r1⟩ := invSqrt_mem hP i q
  let r := (√(otherCount P.val i q))⁻¹
  by_cases hi : (q i).1 ∈ U
  swap
  · rw [indicator_of_notMem hi, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_)
    by_cases h : j = i
    · subst h
      rw [(inverseWeightJet_self hP j a q).1, jQ.d_zero a _ hi, zero_mul, zero_pow two_ne_zero]
    · rw [(inverseWeightJet_other hP h a q).1, jQ.val_zero _ hi, zero_mul, zero_pow two_ne_zero]
  rw [indicator_of_mem hi, one_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
  have hQ2 : Q.val (q i).1 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hQ _)
  refine add_le_add ?_ ?_
  · have hg := otherCount_pos hP i q
    have rg : r ^ 6 * otherCount P.val i q ≤ 1 := by
      have e : r ^ 2 * otherCount P.val i q = 1 := by
        rw [inv_pow, Real.sq_sqrt hg.le, inv_mul_cancel₀ hg.ne']
      calc _ = r ^ 4 * (r ^ 2 * otherCount P.val i q) := by ring
        _ = r ^ 4 := by rw [e, mul_one]
        _ ≤ 1 := pow_le_one₀ r0 r1
    have term (j) (hj : j ∈ Finset.univ.erase i) :
        ∑ a, (inverseWeightJet Q hP i).d j a q ^ 2 ≤ r ^ 6 * (A * P.val (q j).1) := by
      have g := hP.grad (q j).1
      have r6 : 0 ≤ r ^ 6 := pow_nonneg r0 6
      have g0 : 0 ≤ ∑ a, P.d a (q j).1 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ = Q.val (q i).1 ^ 2 * (1 / 4 * (r ^ 6 * ∑ a, P.d a (q j).1 ^ 2)) := by
            simp only [(inverseWeightJet_other hP (Finset.ne_of_mem_erase hj) _ q).1,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ ≤ 1 * (1 / 4 * (r ^ 6 * ∑ a, P.d a (q j).1 ^ 2)) :=
            mul_le_mul_of_nonneg_right hQ2 (by positivity)
        _ ≤ r ^ 6 * ∑ a, P.d a (q j).1 ^ 2 := by nlinarith [mul_nonneg r6 g0]
        _ ≤ _ := mul_le_mul_of_nonneg_left g r6
    refine (Finset.sum_le_sum term).trans ?_
    calc _ = A * (r ^ 6 * ∑ j ∈ Finset.univ.erase i, P.val (q j).1) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ A * (r ^ 6 * otherCount P.val i q) := by
          rw [otherCount_apply]
          have := pow_nonneg r0 6
          gcongr
          linarith
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left rg hA
      _ = A := mul_one A
  · have each (a : Fin 3) : (inverseWeightJet Q hP i).d i a q ^ 2 ≤ B ^ 2 := by
      rw [(inverseWeightJet_self hP i a q).1, mul_pow]
      have h₁ : Q.d a (q i).1 ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (jQ.d_le a _)).1
        (abs_le.1 (jQ.d_le a _)).2
      exact (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ r0 r1)).trans h₁
    refine (Finset.sum_le_sum fun a _ => each a).trans_eq ?_
    simp

/-- The second derivatives of the weight of one spectator are bounded by the count. -/
theorem inverseWeightJet_second_le (hP : ProfileBound P A) (hB : 1 ≤ B)
    (jP : ProfileJetBound P U B) (jQ : ProfileJetBound Q U B) (hQ : ∀ θ, |Q.val θ| ≤ 1)
    (i : Fin n) (q : SectorConfig n) :
    ∑ j, ∑ a, |(inverseWeightJet Q hP i).dd j a q| ≤
      U.indicator (fun _ => (1 : ℝ)) (q i).1 * (6 * B ^ 2 * electronCount U q) := by
  obtain ⟨r0, r1⟩ := invSqrt_mem hP i q
  let r := (√(otherCount P.val i q))⁻¹
  by_cases hi : (q i).1 ∈ U
  swap
  · rw [indicator_of_notMem hi, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ => ?_)
    by_cases h : j = i
    · subst h
      rw [(inverseWeightJet_self hP j a q).2, jQ.dd_zero a _ hi, zero_mul, abs_zero]
    · rw [(inverseWeightJet_other hP h a q).2, jQ.val_zero _ hi, zero_mul, abs_zero]
  rw [indicator_of_mem hi, one_mul, electronCount_eq_sum, Finset.mul_sum]
  have hBB : B ≤ 2 * B ^ 2 := by nlinarith
  refine Finset.sum_le_sum fun j _ => ?_
  have each (a : Fin 3) : |(inverseWeightJet Q hP i).dd j a q| ≤
      2 * B ^ 2 * U.indicator (fun _ => (1 : ℝ)) (q j).1 := by
    by_cases h : j = i
    · subst h
      rw [(inverseWeightJet_self hP j a q).2, indicator_of_mem hi, mul_one, abs_mul,
        abs_of_nonneg r0]
      exact (mul_le_of_le_one_right (abs_nonneg _) r1).trans ((jQ.dd_le a _).trans hBB)
    · rw [(inverseWeightJet_other hP h a q).2, abs_mul]
      by_cases hj : (q j).1 ∈ U
      swap
      · rw [jP.d_zero a _ hj, jP.dd_zero a _ hj, indicator_of_notMem hj]
        simp
      rw [indicator_of_mem hj, mul_one]
      refine (mul_le_of_le_one_left (abs_nonneg _) (hQ _)).trans ?_
      have h₁ : P.d a (q j).1 ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 (jP.d_le a _)).1
        (abs_le.1 (jP.d_le a _)).2
      have h₂ := jP.dd_le a (q j).1
      have h₃ : r ^ 5 ≤ 1 := pow_le_one₀ r0 r1
      have h₄ : r ^ 3 ≤ 1 := pow_le_one₀ r0 r1
      have h₅ : r ^ 5 * P.d a (q j).1 ^ 2 ≤ B ^ 2 :=
        (mul_le_of_le_one_left (sq_nonneg _) h₃).trans h₁
      have h₆ : |r ^ 3 * P.dd a (q j).1| ≤ B := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg r0 3)]
        exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans h₂
      have h₇ : 0 ≤ r ^ 5 * P.d a (q j).1 ^ 2 := mul_nonneg (pow_nonneg r0 5) (sq_nonneg _)
      rw [abs_le] at h₆ ⊢
      constructor <;> nlinarith [h₆.1, h₆.2]
  refine (Finset.sum_le_sum fun a _ => each a).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end ThermalCrystals.Ground.FieldWeightedJets
