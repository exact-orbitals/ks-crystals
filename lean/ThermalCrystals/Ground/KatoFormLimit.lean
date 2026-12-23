module

public import ThermalCrystals.Uniqueness.KatoPolynomial
public import ThermalCrystals.LatticeSums
public import ThermalCrystals.Uniqueness.FourierApprox
public import ThermalCrystals.Uniqueness.Fatou
public import ThermalCrystals.H1Embedding
public import ThermalCrystals.FDSpectralTail

/-! # From small tails of the potential to the form bound

The part of the potential above a height `T` is first bounded in height and tested with
trigonometric polynomials. Fatou's lemma removes the bound on the height, and a second time it
extends the estimate to `H¹`. The part below `T` costs only the squared norm. -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace ThermalCrystals.Ground
open Uniqueness

private theorem real_row_bound {F : Cell → ℝ} (hm : AEStronglyMeasurable F μcell)
    (h0 : ∀ x, 0 ≤ F x) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∫⁻ x, ENNReal.ofReal (F x) ∂μcell ≤ ENNReal.ofReal δ) :
    Integrable F μcell ∧ ∫ x, F x ∂μcell ≤ δ := by
  have hn := ae_of_all μcell h0
  have hi : Integrable F μcell := ⟨hm, (hasFiniteIntegral_iff_ofReal hn).2
    (h.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hδ).mp h⟩

/-- A finite, uniform estimate on every bounded subweight of an integrable
tail gives the same estimate for the entire tail. -/
theorem polynomial_tail_of_bounded_subweights {V : Cell → ℝ} (hV : Measurable V)
    (h0 : ∀ x, 0 ≤ V x) (p : C(Cell, ℂ)) (B : ℝ)
    (cut : ∀ (u : Cell → ℝ), Measurable u → (∀ x, 0 ≤ u x) → (∀ x, u x ≤ V x) →
      (∃ C : ℝ, ∀ x, u x ≤ C) → (∫ x, u x * ‖p x‖ ^ 2 ∂μcell) ≤ B) :
    Integrable (fun x => V x * ‖p x‖ ^ 2) μcell ∧ ∫ x, V x * ‖p x‖ ^ 2 ∂μcell ≤ B := by
  let u (k : ℕ) (x : Cell) := min (V x) (k : ℝ)
  have hm k : Measurable (u k) := hV.min measurable_const
  have hn k x : 0 ≤ u k x := le_min (h0 x) (Nat.cast_nonneg k)
  have hkp k x : u k x ≤ (k : ℝ) := min_le_right _ _
  have hI (k : ℕ) : Integrable (fun x => u k x * ‖p x‖ ^ 2) μcell := by
    refine (integrable_const (μ := μcell) ((k : ℝ) * ‖p‖ ^ 2)).mono' ?_ ?_
    · exact ((hm k).mul (p.continuous.norm.pow 2).measurable).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [Real.norm_of_nonneg (mul_nonneg (hn k x) (sq_nonneg _))]
      exact mul_le_mul (hkp k x) (pow_le_pow_left₀ (norm_nonneg _) (p.norm_coe_le_norm x) 2)
        (sq_nonneg _) (Nat.cast_nonneg _)
  refine integrable_nonneg_ae_limit_le μcell hI (fun k x => mul_nonneg (hn k x) (sq_nonneg _))
    (ae_of_all μcell fun x => ?_) (fun k => cut (u k) (hm k) (hn k) (fun _ => min_le_left _ _)
      ⟨k, hkp k⟩)
  obtain ⟨j, hj⟩ := exists_nat_ge (V x)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop j] with k hk
  have hkj : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  simp only [u, min_eq_left (hj.trans hkj)]

/-- A form bound for trigonometric polynomials extends to `H¹`. -/
theorem torus_form_bound_of_polynomials (L : Lattice) (w : Cell → ℝ) {ε C : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (poly : ∀ (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ),
      let p := cellFourierPolynomial s a
      Integrable (fun x => |w x| * ‖p x‖ ^ 2) μcell ∧
        (∫ x, |w x| * ‖p x‖ ^ 2 ∂μcell) ≤
          ε * (∑ n ∈ s, L.kin 0 n * ‖a n‖ ^ 2) + C * (∑ n ∈ s, ‖a n‖ ^ 2)) :
    ∀ f : Cell → ℂ, MemH1 f → Integrable (fun x => |w x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |w x| * ‖f x‖ ^ 2 ∂μcell) ≤
        ε * (kinForm L 0 f f).re + C * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  intro f hf
  obtain ⟨s, conv⟩ := exists_fourier_polynomials_ae hf.1
  let p k := cellFourierPolynomial (s k) (coeff f)
  have kinetic := FDSpectralTail.kinetic_fourier_hasSum L 0 hf
  have mass := parseval hf.1
  refine integrable_nonneg_ae_limit_le μcell (fun k => (poly (s k) (coeff f)).1)
    (fun k x => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_ (fun k => ?_)
  · filter_upwards [conv] with x hx
    have hp : Tendsto (fun k => p k x) atTop (𝓝 (f x)) := by
      simpa only [p, cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul] using hx
    exact (hp.norm.pow 2).const_mul _
  · refine (poly (s k) (coeff f)).2.trans ?_
    have ek := kinetic.summable.sum_le_tsum (s k) (fun n _ => mul_nonneg (kin_nonneg L 0 n) (sq_nonneg _))
    have mk := mass.summable.sum_le_tsum (s k) (fun _ _ => sq_nonneg _)
    rw [kinetic.tsum_eq] at ek
    rw [mass.tsum_eq] at mk
    exact add_le_add (mul_le_mul_of_nonneg_left ek hε) (mul_le_mul_of_nonneg_left mk hC)

/-- If the convolution of the high part of `|w|` with the Green function is uniformly small, and a
small convolution bounds the form of a bounded weight, then `w` is infinitesimally form bounded. -/
theorem torus_form_bound_of_small_green_tails (L : Lattice) (w G : Cell → ℝ)
    (hw : Measurable w) (hG : Measurable G) {A : ℝ} (hA : 0 ≤ A)
    (small : ∀ δ > (0 : ℝ), ∃ T ≥ (0 : ℝ),
      let V := fun x => if T < |w x| then |w x| else 0
      (∫⁻ x, ENNReal.ofReal (V x) ∂μcell) ≤ ENNReal.ofReal δ ∧
        ∀ z, (∫⁻ x, ENNReal.ofReal (|G (z-x)| * V x) ∂μcell) ≤ ENNReal.ofReal δ)
    (schur : ∀ {δ : ℝ}, 0 < δ → ∀ (u : Cell → ℝ), Measurable u →
      (∀ x, 0 ≤ u x) → (∃ D, ∀ x, u x ≤ D) → (∫ x, u x ∂μcell) ≤ δ →
      (∀ z, (∫ x, |G (z-x)| * u x ∂μcell) ≤ δ) →
      ∀ (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ),
        (∫ x, u x * ‖cellFourierPolynomial s a x‖ ^ 2 ∂μcell) ≤
          2 * δ * ∑ n ∈ s, (1 + A * L.kin 0 n) * ‖a n‖ ^ 2) :
    ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Cell → ℂ, MemH1 f →
      Integrable (fun x => |w x| * ‖f x‖ ^ 2) μcell ∧
      (∫ x, |w x| * ‖f x‖ ^ 2 ∂μcell) ≤ ε * (kinForm L 0 f f).re +
        C * (∫ x, ‖f x‖ ^ 2 ∂μcell) := by
  intro ε hε
  let δ := ε / (2 * (1+A))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have coeff : 2*δ*A ≤ ε := by
    have heq : δ * (2*(1+A)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨T,hT,hs⟩ := small δ hδ
  let V (x : Cell) := if T < |w x| then |w x| else 0
  have hV : Measurable V := hw.abs.ite (measurableSet_lt measurable_const hw.abs) measurable_const
  have hV0 (x) : 0 ≤ V x := by dsimp [V]; split <;> positivity
  have mass : (∫⁻ x, ENNReal.ofReal (V x) ∂μcell) ≤ ENNReal.ofReal δ := hs.1
  refine ⟨T + 2*δ, by positivity, torus_form_bound_of_polynomials L w hε.le (by positivity) ?_⟩
  intro s a
  let p := cellFourierPolynomial s a
  obtain ⟨hi, hb⟩ := polynomial_tail_of_bounded_subweights hV hV0 p _ (fun u hm hn hdom bounded =>
    schur hδ u hm hn bounded (real_row_bound hm.aestronglyMeasurable hn hδ.le
      ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hdom x)).trans mass)).2
      (fun z => (real_row_bound (((hG.comp (measurable_const.sub measurable_id)).abs.mul hm).aestronglyMeasurable)
        (fun x => mul_nonneg (abs_nonneg _) (hn x)) hδ.le
        ((lintegral_mono fun x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (hdom x) (abs_nonneg (G (z-x))))).trans (hs.2 z))).2) s a)
  have hp : Integrable (fun x => ‖p x‖ ^ 2) μcell :=
    (p.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmass : (∫ x, ‖p x‖ ^ 2 ∂μcell) = ∑ n ∈ s, ‖a n‖ ^ 2 := by
    simpa only [p, cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul] using integral_norm_fourier_sum s a
  have high (x : Cell) : |w x| ≤ T + V x := by
    dsimp [V]; split <;> linarith
  have major (x : Cell) : |w x| * ‖p x‖^2 ≤ T * ‖p x‖^2 + V x * ‖p x‖^2 := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (high x) (sq_nonneg _)
  have hsum := (hp.const_mul T).add hi
  have hI : Integrable (fun x => |w x| * ‖p x‖^2) μcell := by
    apply Integrable.mono' hsum (hw.abs.mul (p.continuous.norm.pow 2).measurable).aestronglyMeasurable
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))).le.trans (major x)
  refine ⟨hI, (integral_mono hI hsum major).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hp.const_mul T) hi, integral_const_mul, hmass]
  refine (add_le_add le_rfl hb).trans ?_
  have total : (∑ n ∈ s, (1 + A * L.kin 0 n) * ‖a n‖ ^ 2) =
      (∑ n ∈ s, ‖a n‖^2) + A * (∑ n ∈ s, L.kin 0 n * ‖a n‖^2) := by
    simp only [add_mul, one_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [total]
  have hk : 0 ≤ ∑ n ∈ s, L.kin 0 n * ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => mul_nonneg (kin_nonneg L 0 n) (sq_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right coeff hk]

end ThermalCrystals.Ground
