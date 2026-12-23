module

public import ThermalCrystals.Ground.SelectedInverseWeight

/-! # Pointwise bounds for one weighted spectator

A vector is multiplied by the cutoff of one spectator over the root of the count of the
others. The operator applied to the product, the weighted gradient of the selected spectator
and the product itself are bounded almost everywhere by a density. The densities of all
spectators add up to the squared norm of the operator applied to the vector and to counts
times the local kinetic energy and the squared norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric

namespace ThermalCrystals.Ground.FieldWeightedJets

open Interacting SmoothMultiplier ForceBalance RadialCountCutoff LocalEnergy

variable {S : Lattice} {n : ℕ} {P Q : WeightedDerivatives.Profile S} {A B : ℝ} {U : Set Cell}

/-- The density of the kinetic energy of the spectators in a set. -/
def localKineticDensity (U : Set Cell) (w : SpaceSpinL2 S n) (q : SectorConfig n) : ℝ :=
  ∑ i, U.indicator (fun _ => (1 : ℝ)) (q i).1 * ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2

theorem localKineticDensity_nonneg (U : Set Cell) (w : SpaceSpinL2 S n) (q : SectorConfig n) :
    0 ≤ localKineticDensity U w q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The commutator of a multiplier with the kinetic operator is bounded by its second
derivatives and by its gradient times the local kinetic energy. -/
theorem correction_sq_le {g : Rep n} (D : Derivatives S g)
    (zero : ∀ i a q, (q i).1 ∉ U → D.d i a q = 0) (w : SpaceSpinL2 S n) :
    ∀ᵐ q ∂fermionConfigMeasure S n, ‖correction S D w q‖ ^ 2 ≤
      (∑ i, ∑ a, |D.dd i a q|) ^ 2 * ‖w q‖ ^ 2 +
        2 * (∑ i, ∑ a, D.d i a q ^ 2) * localKineticDensity U w q := by
  filter_upwards [TaggedHessian.correction_ae S D w] with q hq
  let a₁ := (∑ i, ∑ a, |D.dd i a q|) * ‖w q‖
  let a₂ := ∑ i, ∑ a, |D.d i a q| * ‖hardySectorGradient S w i a q‖
  have h₁ : ‖correction S D w q‖ ≤ 1 / 2 * a₁ + a₂ := by
    have e : (1 / 2 : ℝ) * a₁ + a₂ = 1 / 2 * ∑ i, ∑ a,
        (|D.dd i a q| * ‖w q‖ + 2 * |D.d i a q| * ‖hardySectorGradient S w i a q‖) := by
      simp only [a₁, a₂, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum]
      ring
    rw [hq, e, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (norm_add_le _ _).trans_eq ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    rfl
  have h₂ : a₂ ^ 2 ≤ (∑ i, ∑ a, D.d i a q ^ 2) * localKineticDensity U w q := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin 3))
      (fun p => |D.d p.1 p.2 q|) (fun p => U.indicator (fun _ => (1 : ℝ)) (q p.1).1 *
        ‖hardySectorGradient S w p.1 p.2 q‖)
    simp only [Fintype.sum_prod_type, sq_abs] at cs
    refine (le_of_eq ?_).trans (cs.trans_eq ?_)
    · refine congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_)
      by_cases hi : (q i).1 ∈ U
      · rw [indicator_of_mem hi, one_mul]
      · rw [zero i a q hi, abs_zero, zero_mul, zero_mul]
    · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hi : (q i).1 ∈ U
      · rw [indicator_of_mem hi, one_mul, one_mul]
      · rw [indicator_of_notMem hi]
        ring
  have h₃ : 0 ≤ a₁ := mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _) (norm_nonneg _)
  have h₄ : 0 ≤ a₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [← mul_pow]
  change _ ≤ a₁ ^ 2 + _
  nlinarith [sq_nonneg (1 / 2 * a₁ - a₂)]

/-- The density that bounds the vector of spectator `i`. -/
def selectedDensity (U : Set Cell) (Q : WeightedDerivatives.Profile S) (hP : ProfileBound P A) (K : ℝ)
    (w F : SpaceSpinL2 S n) (i : Fin n) (q : SectorConfig n) : ℝ :=
  2 * inverseWeight Q hP i q ^ 2 * ‖F q‖ ^ 2 +
    K * (U.indicator (fun _ => (1 : ℝ)) (q i).1 *
      ((1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2 + localKineticDensity U w q +
        (1 + electronCount U q) * ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2))

/-- The densities of all spectators add up to local quantities of the vector. -/
theorem sum_selectedDensity_le (hP : ProfileBound P A) (hQP : ∀ θ, Q.val θ ^ 2 ≤ P.val θ)
    {K : ℝ} (hK : 0 ≤ K) (w F : SpaceSpinL2 S n) (q : SectorConfig n) :
    ∑ i, selectedDensity U Q hP K w F i q ≤
      2 * ‖F q‖ ^ 2 + 2 * K * ((1 + electronCount U q) ^ 3 * ‖w q‖ ^ 2 +
        (1 + electronCount U q) * localKineticDensity U w q) := by
  have hN := electronCount_nonneg U q
  have hE := localKineticDensity_nonneg U w q
  have count := electronCount_eq_sum U q
  have res := mul_le_mul_of_nonneg_right (sum_inverseWeight_sq_le hP hQP q) (sq_nonneg ‖F q‖)
  have split : ∑ i, selectedDensity U Q hP K w F i q =
      2 * ((∑ i, inverseWeight Q hP i q ^ 2) * ‖F q‖ ^ 2) +
        K * (electronCount U q * ((1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2 +
          localKineticDensity U w q) + (1 + electronCount U q) * localKineticDensity U w q) := by
    have e : ∑ i, U.indicator (fun _ => (1 : ℝ)) (q i).1 *
        ((1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2 + localKineticDensity U w q +
          (1 + electronCount U q) * ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2) =
        electronCount U q * ((1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2 + localKineticDensity U w q) +
          (1 + electronCount U q) * localKineticDensity U w q := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← count]
      refine congrArg _ ?_
      rw [localKineticDensity, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [selectedDensity, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    rw [← e]
    simp only [← Finset.sum_mul]
  rw [split]
  have h₁ : 0 ≤ (1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2 := by positivity
  have h₂ : 0 ≤ (1 + electronCount U q) ^ 3 * ‖w q‖ ^ 2 := by positivity
  have h₃ : electronCount U q * ((1 + electronCount U q) ^ 2 * ‖w q‖ ^ 2 +
      localKineticDensity U w q) + (1 + electronCount U q) * localKineticDensity U w q ≤
      2 * ((1 + electronCount U q) ^ 3 * ‖w q‖ ^ 2 +
        (1 + electronCount U q) * localKineticDensity U w q) := by
    nlinarith [mul_nonneg hN hE]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hK
  linarith

/-- **Pointwise bounds for one weighted spectator.** The constant depends only on the bounds
for the two profiles. -/
theorem exists_selectedDensity (hA : 0 ≤ A) (hB : 1 ≤ B) :
    ∃ K ≥ (0 : ℝ), ∀ {S : Lattice} {n : ℕ} {P Q : WeightedDerivatives.Profile S} {U : Set Cell}
      (hP : ProfileBound P A), ProfileJetBound P U B → ProfileJetBound Q U B →
      (∀ θ, |Q.val θ| ≤ 1) → ∀ (V : SectorConfig n → ℝ) (w F : SpaceSpinL2 S n)
        (hw : sectorMemH2 S w),
        F =ᵐ[fermionConfigMeasure S n] (fun q => sectorKinOp S w hw q + (V q : ℂ) * w q) →
        ∀ i : Fin n, let v := mult S (inverseWeight Q hP i) w
          ∃ (hv : sectorMemH2 S v) (G : SpaceSpinL2 S n),
            G =ᵐ[fermionConfigMeasure S n] (fun q => sectorKinOp S v hv q + (V q : ℂ) * v q) ∧
            ∀ᵐ q ∂fermionConfigMeasure S n, ‖G q‖ ^ 2 +
              ∑ d, ‖mult S (otherCount P.val i) (hardySectorGradient S v i d) q‖ ^ 2 +
                ‖v q‖ ^ 2 ≤ selectedDensity U Q hP K w F i q := by
  refine ⟨72 * B ^ 4 + 4 * (A + 3 * B ^ 2) + 6 * B ^ 2 + 1, by positivity, ?_⟩
  intro S n P Q U hP jP jQ hQ V w F hw hF i
  let m := inverseWeight Q hP i
  let D := inverseWeightJet Q hP i
  let g := otherCount P.val i
  obtain ⟨hv, kin⟩ := graph_mult S D w hw
  refine ⟨hv, mult S m F + correction S D w, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (mult S m F) (correction S D w), mult_ae S m F, mult_ae S m w,
      mult_ae S m (sectorKinOp S w hw), hF,
      Lp.coeFn_add (mult S m (sectorKinOp S w hw)) (correction S D w)] with q h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.add_apply, h₂, h₅]
    change _ = (sectorKinOp S (mult S m w) hv) q + (V q : ℂ) * (mult S m w) q
    rw [kin, h₆, Pi.add_apply, h₃, h₄]
    ring
  have deriv (d : Fin 3) : hardySectorGradient S (mult S m w) i d =
      mult S (D.d i d) w + mult S m (hardySectorGradient S w i d) :=
    (directional_product S D w hw i d).1
  filter_upwards [Lp.coeFn_add (mult S m F) (correction S D w), mult_ae S m F, mult_ae S m w,
    correction_sq_le D (inverseWeightJet_zero hP jP jQ i) w,
    ae_all_iff.2 fun d => mult_ae S g (hardySectorGradient S (mult S m w) i d),
    ae_all_iff.2 fun d =>
      Lp.coeFn_add (mult S (D.d i d) w) (mult S m (hardySectorGradient S w i d)),
    ae_all_iff.2 fun d => mult_ae S (D.d i d) w,
    ae_all_iff.2 fun d => mult_ae S m (hardySectorGradient S w i d)] with q h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  let χ := U.indicator (fun _ => (1 : ℝ)) (q i).1
  let N := electronCount U q
  let W := ‖w q‖ ^ 2
  let E := localKineticDensity U w q
  let T := ∑ d : Fin 3, ‖hardySectorGradient S w i d q‖ ^ 2
  have hN : 0 ≤ N := electronCount_nonneg U q
  have hW : 0 ≤ W := sq_nonneg _
  have hE : 0 ≤ E := localKineticDensity_nonneg U w q
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 < g q := otherCount_pos hP i q
  have hgN : g q ≤ 1 + N := by
    refine (otherCount_le hP i q).trans (add_le_add le_rfl ?_)
    change _ ≤ electronCount U q
    rw [electronCount_eq_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : (q j).1 ∈ U
    · rw [indicator_of_mem hj]
      exact hP.le_one _
    · rw [indicator_of_notMem hj, jP.val_zero _ hj]
  have χ01 : χ = 0 ∨ χ = 1 := by
    by_cases hi : (q i).1 ∈ U
    · exact Or.inr (indicator_of_mem hi _)
    · exact Or.inl (indicator_of_notMem hi _)
  have hχ : 0 ≤ χ := indicator_nonneg (fun _ _ => zero_le_one) _
  have hQχ : Q.val (q i).1 ^ 2 ≤ χ := by
    by_cases hi : (q i).1 ∈ U
    · rw [show χ = 1 from indicator_of_mem hi _]
      exact (sq_le_one_iff_abs_le_one _).2 (hQ _)
    · rw [jQ.val_zero _ hi, zero_pow two_ne_zero]
      exact hχ
  have hdχ (d : Fin 3) : Q.d d (q i).1 ^ 2 ≤ χ * B ^ 2 := by
    by_cases hi : (q i).1 ∈ U
    · rw [show χ = 1 from indicator_of_mem hi _, one_mul]
      exact sq_le_sq' (abs_le.1 (jQ.d_le d _)).1 (abs_le.1 (jQ.d_le d _)).2
    · rw [jQ.d_zero d _ hi, zero_pow two_ne_zero]
      positivity
  have second : (∑ j, ∑ a, |D.dd j a q|) ^ 2 ≤ χ * (36 * B ^ 4 * (1 + N) ^ 2) := by
    have h := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _) (inverseWeightJet_second_le hP hB jP jQ hQ i q) 2
    refine h.trans ?_
    change (χ * (6 * B ^ 2 * N)) ^ 2 ≤ _
    have e : χ ^ 2 = χ := by rcases χ01 with h | h <;> rw [h] <;> norm_num
    calc _ = χ * (36 * B ^ 4 * N ^ 2) := by rw [mul_pow, e]; ring
      _ ≤ _ := by gcongr; linarith
  have first : ∑ j, ∑ a, D.d j a q ^ 2 ≤ χ * (A + 3 * B ^ 2) :=
    inverseWeightJet_sq_le hP hA jQ hQ i q
  have comm : ‖correction S D w q‖ ^ 2 ≤
      χ * (36 * B ^ 4 * (1 + N) ^ 2) * W + 2 * (χ * (A + 3 * B ^ 2)) * E :=
    h₄.trans (add_le_add (mul_le_mul_of_nonneg_right second hW)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left first zero_le_two) hE))
  have res : ‖(mult S m F + correction S D w) q‖ ^ 2 ≤
      2 * m q ^ 2 * ‖F q‖ ^ 2 + 2 * ‖correction S D w q‖ ^ 2 := by
    have e : ‖mult S m F q‖ ^ 2 = m q ^ 2 * ‖F q‖ ^ 2 := by
      rw [h₂, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h₁, Pi.add_apply]
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (mult S m F q) (correction S D w q)) 2
    nlinarith [sq_nonneg (‖mult S m F q‖ - ‖correction S D w q‖)]
  have mass : ‖mult S m w q‖ ^ 2 ≤ χ * W := by
    rw [h₃, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inverseWeight_sq]
    refine mul_le_mul_of_nonneg_right ((div_le_self (sq_nonneg _) ?_).trans hQχ) hW
    exact hP.otherCount_ge_one i q
  have grad : ∑ d, ‖mult S g (hardySectorGradient S (mult S m w) i d) q‖ ^ 2 ≤
      χ * ((1 + N) * (6 * B ^ 2 * W + 2 * T)) := by
    have each (d : Fin 3) : ‖mult S g (hardySectorGradient S (mult S m w) i d) q‖ ^ 2 ≤
        χ * ((1 + N) * (2 * B ^ 2 * W + 2 * ‖hardySectorGradient S w i d q‖ ^ 2)) := by
      let z := hardySectorGradient S w i d q
      have e₁ : g q ^ 2 * D.d i d q ^ 2 = g q * Q.d d (q i).1 ^ 2 := by
        rw [(inverseWeightJet_self hP i d q).1, mul_pow, inv_pow, Real.sq_sqrt hg.le]
        field_simp
      have e₂ : g q ^ 2 * m q ^ 2 = g q * Q.val (q i).1 ^ 2 := by
        rw [inverseWeight_sq, pow_two, mul_assoc, mul_div_cancel₀ _ hg.ne']
      have b₁ : ‖(D.d i d q : ℂ) * w q + (m q : ℂ) * z‖ ^ 2 ≤
          2 * (D.d i d q ^ 2 * W + m q ^ 2 * ‖z‖ ^ 2) := by
        have h := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le ((D.d i d q : ℂ) * w q) ((m q : ℂ) * z)) 2
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
        have s₁ : D.d i d q ^ 2 * W = (|D.d i d q| * ‖w q‖) ^ 2 := by rw [mul_pow, sq_abs]
        have s₂ : m q ^ 2 * ‖z‖ ^ 2 = (|m q| * ‖z‖) ^ 2 := by rw [mul_pow, sq_abs]
        rw [s₁, s₂]
        nlinarith [sq_nonneg (|D.d i d q| * ‖w q‖ - |m q| * ‖z‖)]
      rw [h₅, deriv, h₆, Pi.add_apply, h₇, h₈, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
      calc _ ≤ g q ^ 2 * (2 * (D.d i d q ^ 2 * W + m q ^ 2 * ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left b₁ (sq_nonneg _)
        _ = g q * (2 * (Q.d d (q i).1 ^ 2 * W + Q.val (q i).1 ^ 2 * ‖z‖ ^ 2)) := by
            linear_combination 2 * W * e₁ + 2 * ‖z‖ ^ 2 * e₂
        _ ≤ (1 + N) * (2 * (χ * B ^ 2 * W + χ * ‖z‖ ^ 2)) := by
            have := hdχ d
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun d _ => each d).trans_eq ?_
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, T]
    push_cast
    ring
  change ‖(mult S m F + correction S D w) q‖ ^ 2 +
    ∑ d, ‖mult S g (hardySectorGradient S (mult S m w) i d) q‖ ^ 2 + ‖mult S m w q‖ ^ 2 ≤
      2 * m q ^ 2 * ‖F q‖ ^ 2 + _ * (χ * ((1 + N) ^ 2 * W + E + (1 + N) * T))
  have total : 2 * ‖correction S D w q‖ ^ 2 +
      ∑ d, ‖mult S g (hardySectorGradient S (mult S m w) i d) q‖ ^ 2 + ‖mult S m w q‖ ^ 2 ≤
      χ * (72 * B ^ 4 * ((1 + N) ^ 2 * W) + 4 * (A + 3 * B ^ 2) * E +
        6 * B ^ 2 * ((1 + N) * W) + 2 * ((1 + N) * T) + W) := by
    linarith
  have h1N : 0 ≤ (1 + N) * T := by positivity
  have hNW : 0 ≤ (1 + N) ^ 2 * W := by positivity
  have le₁ : (1 + N) * W ≤ (1 + N) ^ 2 * W :=
    mul_le_mul_of_nonneg_right (by nlinarith) hW
  have le₂ : W ≤ (1 + N) ^ 2 * W := le_mul_of_one_le_left hW (one_le_pow₀ (by linarith))
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hB4 : 0 ≤ B ^ 4 := by positivity
  have compare : 72 * B ^ 4 * ((1 + N) ^ 2 * W) + 4 * (A + 3 * B ^ 2) * E +
        6 * B ^ 2 * ((1 + N) * W) + 2 * ((1 + N) * T) + W ≤
      (72 * B ^ 4 + 4 * (A + 3 * B ^ 2) + 6 * B ^ 2 + 1) *
        ((1 + N) ^ 2 * W + E + (1 + N) * T) := by
    have c₁ : 6 * B ^ 2 * ((1 + N) * W) ≤ 6 * B ^ 2 * ((1 + N) ^ 2 * W) :=
      mul_le_mul_of_nonneg_left le₁ (by positivity)
    have c₂ : 2 * ((1 + N) * T) ≤ 6 * B ^ 2 * ((1 + N) * T) :=
      mul_le_mul_of_nonneg_right (by linarith) h1N
    have c₃ : 0 ≤ (72 * B ^ 4 + 6 * B ^ 2 + 1) * E := by positivity
    have c₄ : 0 ≤ 4 * (A + 3 * B ^ 2) * ((1 + N) ^ 2 * W) := by positivity
    have c₅ : 0 ≤ (72 * B ^ 4 + 4 * (A + 3 * B ^ 2) + 1) * ((1 + N) * T) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left compare hχ
  linarith

end ThermalCrystals.Ground.FieldWeightedJets
