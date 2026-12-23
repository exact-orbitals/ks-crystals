module

public import ThermalCrystals.Ground.DriftBound
public import ThermalCrystals.Ground.TemperedClass

/-!
# The cusp gauge of the first tag

The gauge `e^(κ ‖x‖)` removes the pole of the first tag from the equation of a single angular
degree. It is not smooth on the axis, but `e^(κ ‖x‖) - 1` raises the order of vanishing by one. So
the gauge keeps `d + 2` derivatives of a function that vanishes on the axis to the order `d + 1`.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

/-- The cusp gauge of the first tag. -/
def gauge (κ : ℝ) (z : Euclid 6) : ℝ := Real.exp (κ * ‖tagX z‖)

theorem continuous_gauge (κ : ℝ) : Continuous (gauge κ) :=
  Real.continuous_exp.comp (continuous_const.mul tagX.continuous.norm)

theorem gauge_sub_one_le (κ : ℝ) {z : Euclid 6} (hz : ‖tagX z‖ ≤ 1) :
    |gauge κ z - 1| ≤ |κ| * Real.exp |κ| * ‖tagX z‖ := by
  set t := κ * ‖tagX z‖ with ht
  have abs_t : |t| = |κ| * ‖tagX z‖ := by rw [ht, abs_mul, abs_norm]
  have small : |t| ≤ |κ| := abs_t ▸ mul_le_of_le_one_right (abs_nonneg κ) hz
  have key : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
    have low := Real.add_one_le_exp t
    have low' := Real.add_one_le_exp (-t)
    have prod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have pos := Real.exp_pos t
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
      nlinarith
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
      have : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith)
      nlinarith
  calc _ ≤ |t| * Real.exp |t| := key
    _ ≤ |t| * Real.exp |κ| :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr small) (abs_nonneg t)
    _ = _ := by rw [abs_t]; ring

/-- The derivative of the gauge along the coordinate `i`. -/
def gaugeSlope (κ : ℝ) (i : Fin 6) (z : Euclid 6) : ℝ :=
  κ * (inner ℝ (tagX z) (tagX (EuclideanSpace.single i (1:ℝ))) / ‖tagX z‖) * gauge κ z

theorem gaugeSlope_letterX (κ : ℝ) (i : Fin 3) (z : Euclid 6) :
    gaugeSlope κ (letterX i) z = κ * (tagX z i / ‖tagX z‖) * gauge κ z := by
  rw [gaugeSlope, tagX_single_letterX, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

theorem gaugeSlope_letterY (κ : ℝ) (i : Fin 3) (z : Euclid 6) : gaugeSlope κ (letterY i) z = 0 := by
  rw [gaugeSlope, tagX_single_letterY, inner_zero_right, zero_div, mul_zero, zero_mul]

theorem hasDerivAt_gauge (κ : ℝ) (i : Fin 6) {z : Euclid 6} (hz : tagX z ≠ 0) :
    HasDerivAt (fun t : ℝ => gauge κ (z + t • EuclideanSpace.single i (1:ℝ)))
      (gaugeSlope κ i z) 0 := by
  set e := tagX (EuclideanSpace.single i (1:ℝ)) with he
  have line : HasDerivAt (fun t : ℝ => tagX (z + t • EuclideanSpace.single i (1:ℝ))) e 0 := by
    simp only [map_add, map_smul, ← he]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add (tagX z)
  have norm : HasDerivAt (fun t : ℝ => ‖tagX (z + t • EuclideanSpace.single i (1:ℝ))‖)
      (inner ℝ (tagX z) e / ‖tagX z‖) 0 := by
    have := line.norm_sq.sqrt (by simpa using hz)
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at this
    convert this using 1
    field_simp
  have := (norm.const_mul κ).exp
  simp only [zero_smul, add_zero] at this
  exact this.congr_deriv (by rw [gaugeSlope, gauge]; ring)

/-- The gauge does not depend on the second tag. -/
theorem gauge_letterY (κ : ℝ) (i : Fin 3) (z : Euclid 6) (t : ℝ) :
    gauge κ (z + t • EuclideanSpace.single (letterY i) (1:ℝ)) = gauge κ z := by
  rw [gauge, map_add, map_smul, tagX_single_letterY, smul_zero, add_zero, gauge]

section Product

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {U : Set (Euclid 6)} {f g : Euclid 6 → H}

theorem continuousOn_gaugeSlope (off : ∀ z ∈ U, tagX z ≠ 0) (κ : ℝ) (i : Fin 6) :
    ContinuousOn (gaugeSlope κ i) U := by
  refine ContinuousOn.mul (continuousOn_const.mul ?_) (continuous_gauge κ).continuousOn
  exact (tagX.continuous.inner continuous_const).continuousOn.div
    tagX.continuous.norm.continuousOn fun z hz => norm_ne_zero_iff.mpr (off z hz)

/-- The product rule for the gauge. -/
theorem HasWeakDerivative.gauge (openU : IsOpen U) (off : ∀ z ∈ U, tagX z ≠ 0) (κ a : ℝ)
    {i : Fin 6} (hf : LocallyL2 U f) (hg : LocallyL2 U g) (weak : HasWeakDerivative U {i} f g) :
    HasWeakDerivative U {i} (fun z => (LiftRegularity.gauge κ z - a) • f z) fun z =>
      gaugeSlope κ i z • f z + (LiftRegularity.gauge κ z - a) • g z :=
  weak.field (m := fun z => (LiftRegularity.gauge κ z - a) • ContinuousLinearMap.id ℝ H)
    (m' := fun z => gaugeSlope κ i z • ContinuousLinearMap.id ℝ H) openU
    (((continuous_gauge κ).sub continuous_const).smul continuous_const).continuousOn
    ((continuousOn_gaugeSlope off κ i).smul continuousOn_const)
    (fun z hz => ((hasDerivAt_gauge κ i (off z hz)).sub_const a).smul_const
      (ContinuousLinearMap.id ℝ H)) hf hg

end Product

/-- The gauge minus one, without derivatives in the first tag. -/
private theorem Weighted.gauge_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ρ σ B : ℝ} {q : ℤ} {s : ℕ} {f : Euclid 6 → H} (κ : ℝ) (hρ : ρ ≤ 1)
    (h : Weighted ρ σ q 0 s B f) :
    Weighted ρ σ (q + 1) 0 s (2 ^ s * (|κ| * Real.exp |κ|) * B) fun z =>
      (gauge κ z - 1) • f z := by
  classical
  have := h.field (a := 1) (C := |κ| * Real.exp |κ|)
    (m := fun c z => (if c = 0 then gauge κ z - 1 else 0) • ContinuousLinearMap.id ℝ H)
    (by positivity) (fun c _ => by
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte]
        exact (((continuous_gauge κ).sub continuous_const).smul continuous_const).continuousOn
      · simp only [hc, ↓reduceIte]
        exact continuousOn_const)
    (fun i c hc z _ => by
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := letter_cases i
      · have := hc.1
        rw [orderX_cons_letterX] at this
        omega
      · simpa only [gauge_letterY, Multiset.cons_ne_zero, ↓reduceIte, zero_smul] using
          hasDerivAt_const (0:ℝ) _)
    fun c hc z hz => by
      rw [norm_smul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
      by_cases h : c = 0
      · subst h
        simp only [↓reduceIte, orderX_zero, Nat.cast_zero, sub_zero, zpow_one]
        exact gauge_sub_one_le κ (hz.1.1.le.trans hρ)
      · simp only [h, ↓reduceIte, norm_zero]
        have := norm_tagX_pos hz
        positivity
  refine (this.congr (.of_forall fun z _ => ?_)).mono le_rfl le_rfl le_rfl le_rfl
    (le_of_eq (by rw [zero_add]; ring))
  simp

/-- **The gauge minus one raises the order of vanishing by one.** -/
theorem exists_gauge_bound.{u} (κ : ℝ) (p s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ρ σ B : ℝ} {q : ℤ} {f : Euclid 6 → H}, ρ ≤ 1 → Weighted ρ σ q p s B f →
        Weighted ρ σ (q + 1) p s (C * B) fun z => (gauge κ z - 1) • f z := by
  induction p with
  | zero => exact ⟨2 ^ s * (|κ| * Real.exp |κ|), by positivity, fun hρ h => h.gauge_zero κ hρ⟩
  | succ p ih =>
    obtain ⟨C, hC, bound⟩ := ih
    choose D hD direction using fun i => exists_homogeneous_bound.{u} (contDiffOn_direction i)
      (a := 0) (fun t ht x _ => by
        rw [zpow_zero, one_mul, norm_smul, Real.norm_of_nonneg ht.le, PiLp.smul_apply, smul_eq_mul,
          mul_div_mul_left _ _ ht.ne']) p s
    have hD₀ := hD 0; have hD₁ := hD 1; have hD₂ := hD 2
    refine ⟨2 ^ s * (|κ| * Real.exp |κ|) + (|κ| * ((D 0 + D 1 + D 2) * (C + 1)) + C),
      by positivity, ?_⟩
    intro H _ _ _ ρ σ B q f hρ h
    have hB := h.nonneg
    have openU := isOpen_punctured ρ σ
    refine Weighted.integrate (((h.mono le_rfl le_rfl (Nat.zero_le _) le_rfl le_rfl).gauge_zero κ
      hρ).mono le_rfl le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) hB)) fun i => ?_
    obtain ⟨g, weak, hg⟩ := h.gradient i
    refine ⟨_, HasWeakDerivative.gauge openU (fun z hz => hz.2) κ 1 h.locallyL2 hg.locallyL2 weak,
      ?_⟩
    have low := h.mono (p' := p) le_rfl le_rfl p.le_succ le_rfl le_rfl
    have one := (direction i (((bound hρ low).lower hρ (q' := q) (by omega)).add low)).fibre
      (κ • ContinuousLinearMap.id ℝ H) (abs_nonneg κ) (by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg κ) ContinuousLinearMap.norm_id_le)
    have two := bound hρ hg
    rw [show q - 1 + 1 = q + 0 by ring] at two
    rw [show q + 1 - 1 = q + 0 by ring]
    refine ((one.add two).congr (.of_forall fun z _ => ?_)).mono le_rfl le_rfl le_rfl le_rfl ?_
    · simp only [_root_.smul_apply, ContinuousLinearMap.id_apply]
      have : (gauge κ z - 1) • f z + f z = gauge κ z • f z := by
        rw [sub_smul, one_smul, sub_add_cancel]
      rw [this, smul_smul, smul_smul, gaugeSlope_letterX]
    · have : D i ≤ D 0 + D 1 + D 2 := by fin_cases i <;> simp <;> linarith
      have step : |κ| * (D i * (C * B + B)) ≤ |κ| * ((D 0 + D 1 + D 2) * (C + 1)) * B := by
        have : D i * (C * B + B) ≤ (D 0 + D 1 + D 2) * (C * B + B) :=
          mul_le_mul_of_nonneg_right this (by positivity)
        have := mul_le_mul_of_nonneg_left this (abs_nonneg κ)
        linarith
      have : 0 ≤ 2 ^ s * (|κ| * Real.exp |κ|) * B := by positivity
      linarith

/-- **The gauge keeps `p` derivatives in the first tag** of a function that vanishes on the axis to
the order `p - 1`. -/
theorem exists_gauge_jetBound.{u} (κ : ℝ) (p s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {ρ σ B : ℝ} {q : ℤ} {f : Euclid 6 → H}, ρ ≤ 1 → (p : ℤ) ≤ q + 1 → Weighted ρ σ q p s B f →
        JetBound (tagBall ρ σ) (tagOrder p s) B f →
          JetBound (tagBall ρ σ) (tagOrder p s) (C * B) fun z => gauge κ z • f z := by
  obtain ⟨C, hC, bound⟩ := exists_gauge_bound.{u} κ p s
  refine ⟨C + 1, by positivity, ?_⟩
  intro H _ _ _ ρ σ B q f hρ hq h jet
  have openU := isOpen_tagBall ρ σ
  have := ((bound hρ h).jetBound hρ le_rfl hq).add jet
  refine (this.congr (zero_mem_tagOrder p s) openU (.of_forall fun z _ => ?_)).mono subset_rfl
    (isLowerSet_tagOrder p s) subset_rfl (le_of_eq (by ring))
  rw [sub_smul, one_smul, sub_add_cancel]

end ThermalCrystals.Ground.LiftRegularity
