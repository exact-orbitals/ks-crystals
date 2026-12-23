module

public import ThermalCrystals.H1Embedding
public import ThermalCrystals.QuotientCovGradient
public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.GridH1Translation
public import ThermalCrystals.KineticPoincare
public import ThermalCrystals.FourierCoefficients

/-!
# A form bound from the convolution with the Green function

Let `V` be a bounded nonnegative function on the torus. If its integral and its convolution with the
absolute value of the periodic Green function `G` are at most `δ`, then the quadratic form of `V` on
trigonometric polynomials is at most a constant times `δ` times the kinetic energy plus the squared
norm (`periodicGreen_form`). The proof is Schur's test for the kernel `1 + G`, whose Fourier
coefficients are positive.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set Topology Complex
open scoped ENNReal ComplexConjugate Convolution

namespace ThermalCrystals.Ground.KatoGreen
local notation "Modes" => Fin 3 → ℤ
local notation "Πμ" => μcell.prod μcell

/-- The Fourier coefficients of a trigonometric polynomial. -/
theorem coeff_polynomial (S : Finset Modes) (a : Modes → ℂ) (k : Modes) :
    coeff (cellFourierPolynomial S a) k = if k ∈ S then a k else 0 := by
  classical
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  unfold coeff
  simp only [cellFourierPolynomial, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_left_comm (UnitAddTorus.mFourier (-k) _)]
  rw [integral_finsetSum S]
  · simp_rw [integral_const_mul]
    change (∑ n ∈ S, a n * coeff (UnitAddTorus.mFourier n) k) = _
    simp [coeff_mFourier]
  · intro i hi
    exact (continuous_const.mul ((UnitAddTorus.mFourier (-k)).continuous.mul
      (UnitAddTorus.mFourier i).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The Cauchy-Schwarz inequality with weights for the inner product of a trigonometric polynomial
with an `L²` function. -/
theorem dual_polynomial (S : Finset Modes) (a : Modes → ℂ) (b : Modes → ℝ)
    (hb : ∀ n, 0 < b n) {u : Cell → ℂ} (hu : MemLp u 2 μcell) :
    ‖inner2 (cellFourierPolynomial S a) u‖ ^ 2 ≤
      (∑ n ∈ S, ‖a n‖ ^ 2 / b n) * ∑ n ∈ S, b n * ‖coeff u n‖ ^ 2 := by
  classical
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have p := ContinuousMap.memLp (p:=2) μcell ℂ (cellFourierPolynomial S a)
  have hr : inner2 (cellFourierPolynomial S a) u = ∑ n ∈ S, conj (a n) * coeff u n := by
    rw [← (ThermalCrystals.Quotient.hasSum_coeff_pair p hu).tsum_eq, tsum_eq_sum (s:=S) (fun n hn => by
      simp [coeff_polynomial, hn])]
    apply Finset.sum_congr rfl
    intro n hn
    simp [coeff_polynomial,hn]
  rw [hr]
  calc
    _ ≤ (∑ n ∈ S, ‖a n‖ * ‖coeff u n‖)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      simpa using (norm_sum_le S (fun n => conj (a n) * coeff u n))
    _ ≤ _ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (fun n _ => div_nonneg (sq_nonneg _) (hb n).le)
      (fun n _ => mul_nonneg (hb n).le (sq_nonneg _))
      (fun n _ => by field_simp [(hb n).ne']; ring_nf; rfl)

/-- The convolution on the torus. -/
def convolve (K u : Cell → ℂ) (x : Cell) : ℂ := ∫ y, K (x-y) * u y ∂μcell

/-- The Fourier coefficient of a complex convolution is the product of the two coefficients. -/
theorem convolution_coeff {K u : Cell → ℂ} (hK : Integrable K μcell) (hu : Integrable u μcell)
    (n : Modes) : coeff (convolve K u) n = coeff K n * coeff u n := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let χ := UnitAddTorus.mFourier (-n)
  have charB (x : Cell) : ‖χ x‖ ≤ 1 := (norm_mFourier_apply (-n) x).le
  let P (x : Cell) := χ x * K x
  let Q (x : Cell) := χ x * u x
  have hP : Integrable P μcell := hK.bdd_mul χ.continuous.aestronglyMeasurable
    (ae_of_all _ charB)
  have hQ : Integrable Q μcell := hu.bdd_mul χ.continuous.aestronglyMeasurable
    (ae_of_all _ charB)
  have h (x : Cell) : χ x * convolve K u x = (Q ⋆[ContinuousLinearMap.mul ℂ ℂ, μcell] P) x := by
    rw [convolve, ← integral_const_mul]
    unfold convolution
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    have hc := mFourier_add (-n) (x-y) y
    rw [sub_add_cancel] at hc
    change χ x * (K (x-y) * u y) = (χ y * u y) * (χ (x-y) * K (x-y))
    change χ x = χ (x-y)*χ y at hc
    rw [hc]
    ring
  change (∫ x, χ x * convolve K u x ∂μcell) = _
  simp_rw [h]
  rw [integral_convolution _ hQ hP, ContinuousLinearMap.mul_apply']
  exact mul_comm _ _

/-- If the Fourier coefficients of `K` are nonnegative, then each finite part of the form
`⟨u, K * u⟩` is at most the whole. -/
theorem multiplier_partial (b : Modes → ℝ) (hb : ∀ n, 0 ≤ b n)
    {K u : Cell → ℂ} (hK : Integrable K μcell) (hu : MemLp u 2 μcell)
    (hKu : MemLp (convolve K u) 2 μcell) (hm : ∀ n, coeff K n = (b n : ℂ))
    (S : Finset Modes) :
    ∑ n ∈ S, b n * ‖coeff u n‖ ^ 2 ≤ (inner2 u (convolve K u)).re := by
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  have pair := Complex.hasSum_re (ThermalCrystals.Quotient.hasSum_coeff_pair hu hKu)
  have hsum : HasSum (fun n => b n * ‖coeff u n‖^2) (inner2 u (convolve K u)).re := by
    apply pair.congr_fun
    intro n
    symm
    rw [convolution_coeff hK (hu.integrable (by norm_num)) n, hm]
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact sum_le_hasSum S (fun i _ => mul_nonneg (hb i) (sq_nonneg _)) hsum

private theorem integrable_mul_cont {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [CompactSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {k f : X → ℝ} (hk : Integrable k μ) (hf : Continuous f) :
    Integrable (fun x => k x*f x) μ :=
  hk.mul_bdd hf.aestronglyMeasurable (ae_of_all _ (fun x => (ContinuousMap.mk f hf).norm_coe_le_norm x))

/-- **Schur's test** for a symmetric nonnegative kernel. -/
theorem schur_positive {H : Cell × Cell → ℝ} {w : Cell → ℝ}
    (hi : Integrable H Πμ) (hn : ∀ z, 0 ≤ H z) (symm : ∀ x y, H (x,y)=H (y,x))
    (hw : Integrable w μcell) (row : ∀ x, (∫ y, H (x,y) ∂μcell) ≤ w x)
    (q : C(Cell, ℝ)) :
    ∫ z, H z * (q z.1*q z.2) ∂Πμ ≤ ∫ x, w x*(q x)^2 ∂μcell := by
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  let L (z : Cell × Cell) := H z * (q z.1)^2
  let R (z : Cell × Cell) := H z * (q z.2)^2
  let F (z : Cell × Cell) := H z * (q z.1*q z.2)
  have il : Integrable L Πμ := integrable_mul_cont hi ((q.continuous.comp continuous_fst).pow 2)
  have ir : Integrable R Πμ := integrable_mul_cont hi ((q.continuous.comp continuous_snd).pow 2)
  have iff' : Integrable F Πμ := integrable_mul_cont hi
    ((q.continuous.comp continuous_fst).mul (q.continuous.comp continuous_snd))
  have rl : (∫ z, R z ∂Πμ) = ∫ z, L z ∂Πμ := by
    rw [← integral_prod_swap L]
    exact integral_congr_ae (ae_of_all _ fun z => by rcases z with ⟨x,y⟩; change H (x,y) * (q y)^2 = H (y,x) * (q y)^2; rw [symm x y])
  have hsum : (∫ z, 2*F z ∂Πμ) ≤ ∫ z, L z + R z ∂Πμ := by
    apply integral_mono (iff'.const_mul _) (il.add ir)
    intro z
    change 2 * (H z * (q z.1*q z.2)) ≤ H z * (q z.1)^2 + H z * (q z.2)^2
    nlinarith [mul_nonneg (hn z) (sq_nonneg (q z.1-q z.2))]
  rw [integral_const_mul, integral_add il ir, rl] at hsum
  have hl : (∫ z, L z ∂Πμ) ≤ ∫ x, w x*(q x)^2 ∂μcell := by
    rw [integral_prod _ il]
    apply integral_mono il.integral_prod_left (integrable_mul_cont hw (q.continuous.pow 2))
    intro x
    change (∫ y, H (x,y)*(q x)^2 ∂μcell) ≤ w x*(q x)^2
    simpa only [integral_mul_const] using mul_le_mul_of_nonneg_right (row x) (sq_nonneg (q x))
  change (∫ z, F z ∂Πμ) ≤ _
  linarith

/-- If the convolution of `V` with `|K|` is at most `δ`, then `⟨V p, K * (V p)⟩ ≤ δ ∫ V |p|²`. -/
theorem convolution_schur {K : Cell → ℂ} (hK : Integrable K μcell)
    (heven : ∀ x, ‖K (-x)‖=‖K x‖) (V : Cell → ℝ) (hm : Measurable V)
    (hn : ∀ x, 0 ≤ V x) {B δ : ℝ} (hb : ∀ x, V x ≤ B)
    (row : ∀ x, (∫ y, ‖K (x-y)‖ * V y ∂μcell) ≤ δ) (p : C(Cell,ℂ)) :
    let u := fun x : Cell => (V x : ℂ)*p x
    MemLp u 2 μcell ∧ MemLp (convolve K u) 2 μcell ∧
      (inner2 u (convolve K u)).re ≤ δ*(∫ x, V x*‖p x‖^2 ∂μcell) := by
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let u (x : Cell) := (V x : ℂ)*p x
  let H (z : Cell × Cell) := ‖K (z.1-z.2)‖ * V z.2 * V z.1
  have wmeas : Measurable u := (Complex.measurable_ofReal.comp hm).mul p.continuous.measurable
  have uNorm (x : Cell) : ‖u x‖ = V x*‖p x‖ := by simp [u,abs_of_nonneg (hn x)]
  have vb (x : Cell) : ‖V x‖ ≤ B := by simpa [Real.norm_eq_abs,abs_of_nonneg (hn x)] using hb x
  have ub (x : Cell) : ‖u x‖ ≤ B*‖p‖ := by rw [uNorm]; exact mul_le_mul (hb x) (p.norm_coe_le_norm x) (norm_nonneg _) ((hn x).trans (hb x))
  have hu : MemLp u 2 μcell := MemLp.of_bound wmeas.aestronglyMeasurable _ (ae_of_all _ ub)
  have vi : Integrable V μcell := (MemLp.of_bound (p:=1) hm.aestronglyMeasurable _ (ae_of_all _ vb)).integrable le_rfl
  have ki : Integrable (fun z : Cell × Cell => K (z.1-z.2)) Πμ :=
    (measurePreserving_sub_prod μcell μcell).integrable_comp_of_integrable (hK.comp_fst μcell)
  let _ : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩
  have kslice (x : Cell) : Integrable (fun y => K (x-y)) μcell := by
    have neg : Integrable (fun y => K (-y)) μcell := (Measure.measurePreserving_neg μcell).integrable_comp_of_integrable hK
    simpa only [neg_sub] using neg.comp_sub_right x
  have Hv : Integrable (fun z : Cell × Cell => ‖K (z.1-z.2)‖ * V z.2) Πμ :=
    ki.norm.mul_bdd (hm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ (fun z => vb z.2))
  have hi : Integrable H Πμ := Hv.mul_bdd (hm.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ (fun z => vb z.1))
  have Hrow (x : Cell) : ∫ y, H (x,y) ∂μcell ≤ δ * V x := by
    simpa only [H, integral_mul_const] using mul_le_mul_of_nonneg_right (row x) (hn x)
  have sym (x y : Cell) : H (x,y)=H (y,x) := by
    have e := heven (x-y)
    rw [neg_sub] at e
    simp only [H, ←e]
    ring
  have hs := schur_positive hi (fun z => mul_nonneg (mul_nonneg (norm_nonneg _) (hn _)) (hn _))
    sym (vi.const_mul δ) Hrow (ContinuousMap.mk (fun x => ‖p x‖) p.continuous.norm)
  have kiu : Integrable (fun z : Cell × Cell => K (z.1-z.2) * u z.2) Πμ :=
    ki.mul_bdd (wmeas.comp measurable_snd).aestronglyMeasurable (ae_of_all _ (fun z => ub z.2))
  have graph : MemLp (convolve K u) 2 μcell := by
    refine MemLp.of_bound kiu.integral_prod_left.aestronglyMeasurable (δ*‖p‖) (ae_of_all _ fun x => ?_)
    calc
      ‖convolve K u x‖ ≤ ∫ y, ‖K (x-y) * u y‖ ∂μcell := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (‖K (x-y)‖ * V y) * ‖p‖ ∂μcell := by
        apply integral_mono ((kslice x).mul_bdd wmeas.aestronglyMeasurable (ae_of_all _ ub)).norm
          (((kslice x).norm.mul_bdd hm.aestronglyMeasurable (ae_of_all _ vb)).mul_const _)
        intro y
        change ‖K (x-y)*u y‖ ≤ (‖K (x-y)‖*V y)*‖p‖
        rw [norm_mul,uNorm,mul_assoc]
        gcongr
        all_goals first | exact p.norm_coe_le_norm y | exact hn y
      _ ≤ _ := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (row x) (norm_nonneg _)
  refine ⟨hu, graph, ?_⟩
  let F (z : Cell × Cell) := conj (u z.1) * (K (z.1-z.2) * u z.2)
  have Fi : Integrable F Πμ := kiu.bdd_mul ((Complex.continuous_conj.measurable.comp wmeas).comp
    measurable_fst).aestronglyMeasurable (ae_of_all _ (fun z => by simpa using ub z.1))
  have e : inner2 u (convolve K u) = ∫ z, F z ∂Πμ := by
    rw [integral_prod _ Fi]
    simp only [F, integral_const_mul, inner2, convolve]
  change (inner2 u (convolve K u)).re ≤ _
  rw [e]
  calc
    _ ≤ ‖∫ z, F z ∂Πμ‖ := (Complex.re_le_norm _)
    _ ≤ ∫ z, ‖F z‖ ∂Πμ := norm_integral_le_integral_norm _
    _ = ∫ z, H z * (‖p z.1‖*‖p z.2‖) ∂Πμ := by
      apply integral_congr_ae (ae_of_all _ (fun z => ?_))
      simp only [F, H, norm_mul, Complex.norm_conj, uNorm]
      ring
    _ ≤ _ := by
      simpa only [ContinuousMap.coe_mk,mul_assoc,integral_const_mul] using hs

/-- The form bound for a kernel `K` with positive Fourier coefficients `b`. -/
theorem polynomial_form_of_symbol (b : Modes → ℝ) (hb : ∀ n, 0 < b n)
    {K : Cell → ℂ} (hK : Integrable K μcell) (hmult : ∀ n, coeff K n = (b n : ℂ))
    (heven : ∀ x, ‖K (-x)‖=‖K x‖) (V : Cell → ℝ) (hm : Measurable V)
    (hn : ∀ x, 0 ≤ V x) {B δ : ℝ} (hbdd : ∀ x, V x ≤ B) (hδ : 0 ≤ δ)
    (row : ∀ x, (∫ y, ‖K (x-y)‖ * V y ∂μcell) ≤ δ)
    (S : Finset Modes) (a : Modes → ℂ) :
    (∫ x, V x*‖cellFourierPolynomial S a x‖^2 ∂μcell) ≤ δ*(∑ n ∈ S, ‖a n‖^2 / b n) := by
  let p := cellFourierPolynomial S a
  let u (x : Cell) := (V x : ℂ)*p x
  let X := ∫ x, V x*‖p x‖^2 ∂μcell
  let A := ∑ n ∈ S, ‖a n‖^2 / b n
  have hx : 0 ≤ X := integral_nonneg (fun x => mul_nonneg (hn x) (sq_nonneg _))
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hb i).le
  obtain ⟨hu,hKu,hSchur⟩ := convolution_schur hK heven V hm hn hbdd row p
  have ep : inner2 p u = (X : ℂ) := by
    unfold inner2 X
    rw [← integral_complex_ofReal]
    apply integral_congr_ae (ae_of_all _ (fun x => ?_))
    change conj (p x) * ((V x : ℂ) * p x) = ↑(V x * ‖p x‖^2)
    rw [mul_left_comm,Complex.conj_mul',Complex.ofReal_mul,Complex.ofReal_pow]
  have d := dual_polynomial S a b hb hu
  change ‖inner2 p u‖^2 ≤ A * _ at d
  rw [ep,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx] at d
  have spec := multiplier_partial b (fun n => (hb n).le) hK hu hKu hmult S
  have bound : X^2 ≤ A * (δ*X) := d.trans (mul_le_mul_of_nonneg_left (spec.trans hSchur) ha)
  change X ≤ δ*A
  rcases hx.eq_or_lt with hz|hz
  · rw [←hz]; exact mul_nonneg hδ ha
  · apply le_of_mul_le_mul_right _ hz
    nlinarith only [bound]

/-- The Fourier coefficients of `1 + G`. -/
private def greenSymbol (Λ : Lattice) (n : Modes) : ℝ :=
  if n=0 then 1 else 4*Real.pi/(Λ.vol*(-Λ.lapSymbol n))

private theorem posKin (Λ : Lattice) {n : Modes} (hn : n ≠ 0) : 0 < Λ.kin 0 n := by
  refine lt_of_le_of_ne (kin_nonneg _ _ _) ?_
  intro h
  have g := BottomLower.kinetic_gap Λ hn
  rw [←h,mul_zero] at g
  linarith

private theorem positiveGreenSymbol (Λ : Lattice) (n : Modes) : 0 < greenSymbol Λ n := by
  by_cases hn : n=0
  · simp [greenSymbol,hn]
  · simp only [greenSymbol,ite_eq_right hn,Lattice.lapSymbol, neg_neg]
    have hp := posKin Λ hn
    have hv := vol_pos Λ
    positivity

/-- **The form bound.** If the integral of `V` and its convolution with `|G|` are at most `δ`, then
the form of `V` is at most `2 δ` times a multiple of the kinetic energy plus the squared norm. -/
theorem periodicGreen_form (Λ : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G)
    (heven : ∀ x, G (-x) = G x) (V : Cell → ℝ) (hm : Measurable V)
    (hn : ∀ x, 0 ≤ V x) {B δ : ℝ} (hb : ∀ x, V x ≤ B)
    (mass : (∫ x, V x ∂μcell) ≤ δ)
    (potential : ∀ x, (∫ y, |G (x-y)| * V y ∂μcell) ≤ δ)
    (S : Finset Modes) (a : Modes → ℂ) :
    (∫ x, V x*‖cellFourierPolynomial S a x‖^2 ∂μcell) ≤
      2*δ*(∑ n ∈ S, (1 + Λ.vol/(2*Real.pi)*Λ.kin 0 n) * ‖a n‖^2) := by
  classical
  let _ : IsProbabilityMeasure μcell := by unfold μcell; infer_instance
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let K (x : Cell) : ℂ := ((1 + G x : ℝ) : ℂ)
  let b := greenSymbol Λ
  have kI : Integrable K μcell := ((integrable_const (1:ℝ)).add hG.1).ofReal
  have kcoeff (n : Modes) : coeff K n = (b n : ℂ) := by
    let χ := UnitAddTorus.mFourier (-n)
    have one : coeff (fun _ : Cell => (1:ℂ)) n = if n=0 then 1 else 0 := by
      simpa only [UnitAddTorus.mFourier_zero,Pi.one_apply,ContinuousMap.one_apply] using
        (coeff_mFourier 0 n)
    have e : coeff K n = coeff (fun _ : Cell => (1:ℂ)) n + coeff (fun x => (G x : ℂ)) n := by
      simp only [coeff,K,Complex.ofReal_add,Complex.ofReal_one,mul_add]
      apply integral_add
      · simp only [mul_one]; exact χ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      · exact hG.1.ofReal.bdd_mul χ.continuous.aestronglyMeasurable
          (ae_of_all _ (fun x => (norm_mFourier_apply (-n) x).le))
    rw [e,one,periodicGreen_coeff hG]
    by_cases hz : n=0 <;> simp [b,greenSymbol,hz]
  have evenK (x : Cell) : ‖K (-x)‖ = ‖K x‖ := by simp only [K,heven]
  have vb (x : Cell) : ‖V x‖ ≤ B := by simpa [abs_of_nonneg (hn x),Real.norm_eq_abs] using hb x
  have vi : Integrable V μcell := (MemLp.of_bound (p:=1) hm.aestronglyMeasurable _ (ae_of_all _ vb)).integrable le_rfl
  have GI (x : Cell) : Integrable (fun y => G (x-y)) μcell := by
    have eq (y : Cell) : G (x-y)=G (y-x) := by rw [←heven (x-y),neg_sub]
    simpa only [eq] using hG.1.comp_sub_right x
  have row (x : Cell) : (∫ y, ‖K (x-y)‖*V y ∂μcell) ≤ 2*δ := by
    have ii := (GI x).norm.mul_bdd hm.aestronglyMeasurable (ae_of_all _ vb)
    have ik := ((integrable_const (1:ℝ)).add (GI x)).norm.mul_bdd hm.aestronglyMeasurable
      (ae_of_all _ vb)
    have kn (z : Cell) : ‖K z‖ = |1 + G z| := by simp only [K, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ∫ y, V y + |G (x-y)| *V y ∂μcell := by
        apply integral_mono (by simpa only [kn,Pi.add_apply,Real.norm_eq_abs] using ik) ((vi.add ii).congr (ae_of_all _ (fun y => by simp only [Pi.add_apply, Real.norm_eq_abs])))
        intro y
        change ‖K (x-y)‖*V y ≤ V y + |G (x-y)| *V y
        have kk : ‖K (x-y)‖ ≤ 1 + |G (x-y)| := by
          rw [kn]; simpa only [abs_one] using abs_add_le (1:ℝ) (G (x-y))
        simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right kk (hn y)
      _ ≤ _ := by
        rw [integral_add vi (by simpa [Real.norm_eq_abs] using ii)]
        linarith [potential x, mass]
  have δ0 := (integral_nonneg hn).trans mass
  apply (polynomial_form_of_symbol b (positiveGreenSymbol Λ) kI kcoeff evenK V hm hn hb
    (mul_nonneg two_pos.le δ0) row S a).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg two_pos.le δ0)
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : n=0
  · have h := mul_nonneg (div_nonneg (vol_pos Λ).le (by positivity : 0 ≤ 2*Real.pi)) (kin_nonneg Λ 0 n)
    simp only [b,greenSymbol,ite_eq_left hn,div_one]
    nlinarith [mul_nonneg h (sq_nonneg ‖a n‖)]
  · simp only [b,greenSymbol,ite_eq_right hn,Lattice.lapSymbol,neg_neg]
    have hp := posKin Λ hn
    have hv := vol_pos Λ
    have eq : ‖a n‖^2 / (4*Real.pi/(Λ.vol*(2*Λ.kin 0 n))) =
        (Λ.vol/(2*Real.pi)*Λ.kin 0 n)*‖a n‖^2 := by
      field_simp [Real.pi_ne_zero,hv.ne',hp.ne']
      ring
    rw [eq]
    nlinarith [sq_nonneg ‖a n‖]

end ThermalCrystals.Ground.KatoGreen
