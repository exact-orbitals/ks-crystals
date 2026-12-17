import ThermalCrystals.GammaDiamagnetic
import ThermalCrystals.GridH1Translation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate InnerProductSpace

noncomputable section
namespace ThermalCrystals.NearbyTruncation
open ThermalCrystals.Quotient

/-- The magnitude and complex-valued test for a superlevel of the resolvent error. -/
def height (l : ℝ) (u : ℂ) : ℝ := max (‖u‖ - l) 0

def radial (l : ℝ) (u : ℂ) : ℂ :=
  if l < ‖u‖ then (1 - l / ‖u‖) • u else 0

lemma norm_radial {l : ℝ} (hl : 0 ≤ l) (u : ℂ) : ‖radial l u‖ = height l u := by
  by_cases h : l < ‖u‖
  · have hp := hl.trans_lt h
    rw [radial, ite_eq_left h, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h.le hp.le)),
      height, max_eq_left (sub_nonneg.mpr h.le)]
    field_simp
  · simp [radial, height, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

private lemma clip_eq {l : ℝ} {u : ℂ} (h : l < ‖u‖) :
    u - radial l u = (l / ‖u‖) • u := by
  rw [radial, ite_eq_left h, sub_smul, one_smul]
  abel

private lemma norm_clip_le {l : ℝ} (hl : 0 ≤ l) (u : ℂ) : ‖u-radial l u‖ ≤ l := by
  by_cases h : l < ‖u‖
  · rw [clip_eq h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (hl.trans_lt h).ne']
  · simpa [radial, h] using le_of_not_gt h

lemma radial_clip_inner {l : ℝ} (hl : 0 ≤ l) (u : ℂ) :
    ⟪radial l u, u-radial l u⟫_ℝ = ‖radial l u‖ * l := by
  by_cases h : l < ‖u‖
  · rw [clip_eq h, norm_radial hl, radial, ite_eq_left h, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, height,
      max_eq_left (sub_nonneg.mpr h.le)]
    field_simp [(hl.trans_lt h).ne']
  · simp [radial, h]

/-- Firm nonexpansivity, including both the zero and threshold cases. -/
theorem radial_firm {l : ℝ} (hl : 0 ≤ l) (u v : ℂ) :
    ‖radial l u-radial l v‖^2 ≤ ⟪u-v,radial l u-radial l v⟫_ℝ := by
  have h (a b : ℂ) : ⟪radial l a,b-radial l b⟫_ℝ ≤ ‖radial l a‖ * l :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_clip_le hl b) (norm_nonneg _))
  have hp : 0 ≤ ⟪radial l u-radial l v, (u-radial l u)-(v-radial l v)⟫_ℝ := by
    have hid (a b c d : ℂ) : ⟪a-b,c-d⟫_ℝ =
        (⟪a,c⟫_ℝ-⟪a,d⟫_ℝ)-(⟪b,c⟫_ℝ-⟪b,d⟫_ℝ) := by
      simp only [inner_sub_left, inner_sub_right]
      ring
    rw [hid, radial_clip_inner hl, radial_clip_inner hl]
    linarith [h u v, h v u]
  rw [← real_inner_comm (u-v), show u-v = (radial l u-radial l v) +
      ((u-radial l u)-(v-radial l v)) by abel, inner_add_right, real_inner_self_eq_norm_sq]
  linarith

lemma radial_dist {l : ℝ} (hl : 0 ≤ l) (u v : ℂ) : ‖radial l u-radial l v‖ ≤ ‖u-v‖ := by
  by_contra! h
  have hpos := (norm_nonneg (u-v)).trans_lt h
  have hbd := (radial_firm hl u v).trans (real_inner_le_norm _ _)
  nlinarith [mul_lt_mul_of_pos_right h hpos]

lemma radial_memH1 {l : ℝ} (hl : 0 ≤ l) {w : Cell → ℂ} (hw : MemH1 w) :
    MemH1 (fun x => radial l (w x)) := by
  have hc : LipschitzWith 1 (radial l) := by
    apply LipschitzWith.of_dist_le_mul
    simpa [dist_eq_norm] using radial_dist hl
  have hm := hc.continuous.comp_aestronglyMeasurable hw.1.aestronglyMeasurable
  have hmem : MemLp (fun x => radial l (w x)) 2 μcell := by
    apply hw.1.norm.mono' hm
    filter_upwards with x
    simpa [radial, not_lt.mpr hl] using radial_dist hl (w x) 0
  apply memH1_of_translation_bound (g := w) (K := 1) hmem hw
  intro y
  filter_upwards with x
  simpa using radial_dist hl (w (x-y)) (w x)

lemma height_memH1 {l : ℝ} (hl : 0 ≤ l) {w : Cell → ℂ} (hw : MemH1 w) :
    MemH1 (fun x => (height l (w x) : ℂ)) := by
  simpa only [norm_radial hl] using GammaGround.modulus_memH1 (radial_memH1 hl hw)

lemma radial_phase (l : ℝ) {p : ℂ} (hp : ‖p‖ = 1) (u : ℂ) :
    radial l (p*u) = p * radial l u := by
  simp only [radial, norm_mul, hp, one_mul]
  split_ifs <;> simp [Complex.real_smul, mul_left_comm]

lemma mass_pair {l : ℝ} (hl : 0 ≤ l) (u : ℂ) :
    (height l u)^2 ≤ ⟪u,radial l u⟫_ℝ := by
  have h0 : radial l 0 = 0 := by simp [radial, not_lt.mpr hl]
  simpa only [h0, sub_zero, norm_radial hl] using radial_firm hl u 0

/-- The exact mass surplus from the complex test, including threshold and zero. -/
theorem mass_pair_exact {l : ℝ} (hl : 0 ≤ l) (u : ℂ) :
    (conj u * radial l u).re = (height l u)^2 + l * height l u := by
  have h := radial_clip_inner hl u
  rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u, norm_radial hl,
    real_inner_eq_re_inner ℂ, RCLike.inner_apply', RCLike.re_to_complex] at h
  linarith

/-- Twisted increments for the physical Bloch translation, with arbitrary step scale. -/
theorem magnetic_increment {l : ℝ} (hl : 0 ≤ l) {p : ℂ} (hp : ‖p‖ = 1)
    (a : ℝ) (u v : ℂ) :
    let d := a • (p*u-v)
    let h := a • (p*radial l u-radial l v)
    (a * (height l u-height l v))^2 ≤ ‖h‖^2 ∧ ‖h‖^2 ≤ ⟪d,h⟫_ℝ := by
  dsimp only
  have he := abs_norm_sub_norm_le (radial l (p*u)) (radial l v)
  have he' : |height l u-height l v| ≤ ‖p*radial l u-radial l v‖ := by
    simpa only [radial_phase l hp, norm_mul, hp, one_mul, norm_radial hl] using he
  have hf := radial_firm hl (p*u) v
  rw [radial_phase l hp] at hf
  rw [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, mul_pow,
    mul_pow, sq_abs]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) he' 2
  · nlinarith [mul_le_mul_of_nonneg_left hf (sq_nonneg a)]

open GridMinimizer

private def phase (b t : ℝ) : ℂ := exp (I * ((b*t : ℝ) : ℂ))
private lemma phase_norm (b t : ℝ) : ‖phase b t‖ = 1 := by
  rw [phase, mul_comm, Complex.norm_exp_ofReal_mul_I]
private def symbol (b t : ℝ) : ℂ := (t : ℂ)⁻¹ * (phase b t - 1)
private lemma symbol_bound (b t : ℝ) : ‖symbol b t‖ ≤ ‖b‖ := by
  by_cases ht : t = 0
  · simp [symbol, ht]
  rw [symbol, norm_mul, norm_inv, Complex.norm_real]
  calc
    _ ≤ ‖t‖⁻¹ * ‖b*t‖ := mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (by positivity)
    _ = _ := by rw [norm_mul]; field_simp [norm_ne_zero_iff.mpr ht]
private lemma symbol_limit (b : ℝ) :
    Tendsto (symbol b) (𝓝[≠] 0) (𝓝 (I*(b:ℂ))) := by
  let z : ℂ := I * (b : ℂ)
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t • z)) z 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const z).cexp
  change Tendsto (fun t => symbol b t) _ _
  simpa [slope_def_module, symbol, phase, z, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc]
    using (show Tendsto (fun t => slope (fun t : ℝ => Complex.exp (t • z)) 0 t) _ _ from hd.tendsto_slope)

private def step (L : Lattice) (i : Fin 3) (t : ℝ) : Cell := fun j => (L.A⁻¹ j i * t : ℝ)

private lemma character_step (L : Lattice) (i : Fin 3) (t : ℝ) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourier n (step L i t) = phase (L.momentum 0 n i) t := by
  change (∏ j, fourier (n j) ((L.A⁻¹ j i * t : ℝ) : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum, phase]
  congr 1
  simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.zero_apply, add_zero, Fin.sum_univ_three]
  push_cast
  ring

/-- Forward magnetic difference quotient along the physical Cartesian coordinate i. -/
private def dq (L : Lattice) (κ : Fin 3 → ℝ) (w : Cell → ℂ) (i : Fin 3) (t : ℝ) : Cell → ℂ :=
  (t:ℂ)⁻¹ • (phase (L.momentum κ 0 i) t • cellTranslate (step L i t) w - w)
private lemma dq_mem (L : Lattice) (κ : Fin 3 → ℝ) {w : Cell → ℂ} (hw : MemLp w 2 μcell)
    (i : Fin 3) (t : ℝ) : MemLp (dq L κ w i t) 2 μcell :=
  (((cellTranslate_memLp hw _).const_smul _).sub hw).const_smul _
private lemma dq_coeff (L : Lattice) (κ : Fin 3 → ℝ) {w : Cell → ℂ} (hw : MemLp w 2 μcell)
    (i : Fin 3) (t : ℝ) (n : Fin 3 → ℤ) :
    coeff (dq L κ w i t) n = symbol (L.momentum κ n i) t * coeff w n := by
  let p := phase (L.momentum κ 0 i) t
  have hsum : p * phase (L.momentum 0 n i) t = phase (L.momentum κ n i) t := by
    unfold p phase
    rw [← exp_add]
    congr 1
    simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Pi.zero_apply, Int.cast_zero, add_zero, zero_add, Fin.sum_univ_three]
    push_cast
    ring
  rw [dq, coeff_smul (((cellTranslate_memLp hw _).const_smul _).sub hw),
    coeff_sub_l2 ((cellTranslate_memLp hw _).const_smul _) hw, coeff_smul (cellTranslate_memLp hw _),
    coeff_cellTranslate, character_step, symbol, ← hsum]
  dsimp only [p]
  ring

private lemma dq_tendsto (L : Lattice) (κ : Fin 3 → ℝ) {w : Cell → ℂ} (hw : MemH1 w)
    (i : Fin 3) : TendstoInMeasure μcell (dq L κ w i) (𝓝[≠] 0) (covGrad L κ hw i) := by
  let d := covGrad L κ hw i
  let b := fun n => L.momentum κ n i
  let err := fun t : ℝ => dq L κ w i t - (d : Cell → ℂ)
  have he (t : ℝ) : MemLp (err t) 2 μcell := (dq_mem L κ hw.1 i t).sub (Lp.memLp d)
  have hec (t : ℝ) (n : Fin 3 → ℤ) :
      coeff (err t) n = (symbol (b n) t - I*(b n : ℂ))*coeff w n := by
    rw [show err t = _ - (d : Cell → ℂ) from rfl, coeff_sub_l2 (dq_mem L κ hw.1 i t) (Lp.memLp d),
      dq_coeff L κ hw.1, show coeff (d:Cell → ℂ) n = _ from coeff_covGrad L κ hw i n]
    dsimp only [b]
    ring
  have htime : Tendsto (fun t => ∫ x, ‖err t x‖^2 ∂μcell) (𝓝[≠] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≠] (0:ℝ)) (f := fun t n => ‖coeff (err t) n‖^2)
      (g := fun _ : Fin 3 → ℤ => (0:ℝ)) ((parseval (Lp.memLp d)).summable.mul_left 4)
    have hz (n : Fin 3 → ℤ) : Tendsto (fun t => ‖coeff (err t) n‖^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [hec, sub_self, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((((symbol_limit (b n)).sub_const (I*(b n : ℂ))).mul_const (coeff w n)).norm.pow 2)
    have hb (t : ℝ) (n : Fin 3 → ℤ) : ‖‖coeff (err t) n‖^2‖ ≤ 4 * ‖coeff (d:Cell → ℂ) n‖^2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hec,
        show coeff (d:Cell → ℂ) n = _ from coeff_covGrad L κ hw i n, norm_mul, mul_pow,
        norm_mul (I * _), mul_pow]
      have hz' : ‖symbol (b n) t-I*(b n : ℂ)‖ ≤ 2*‖I*(b n : ℂ)‖ := by
        apply (norm_sub_le _ _).trans
        simpa only [norm_mul, norm_I, one_mul, Complex.norm_real, two_mul, add_le_add_iff_right]
          using symbol_bound (b n) t
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' 2) (sq_nonneg ‖coeff w n‖)
      dsimp only [b] at hh
      nlinarith only [hh]
    simpa only [← (parseval (he _)).tsum_eq, tsum_zero] using h hz (.of_forall hb)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
  have hn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_sqrt.continuousAt.tendsto.comp htime)
  simpa only [Real.sqrt_zero, ENNReal.ofReal_zero] using hn.congr (fun t => by
    change ENNReal.ofReal (Real.sqrt _) = eLpNorm (err t) 2 μcell
    rw [← ofReal_lpNorm (he t), lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (he t).aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num)

private lemma dq_apply (L : Lattice) (κ : Fin 3 → ℝ) (w : Cell → ℂ) (i : Fin 3) (t : ℝ) (x : Cell) :
    dq L κ w i t x = t⁻¹ • (phase (L.momentum κ 0 i) t * w (step L i t+x) - w x) := by
  simp [dq, cellTranslate, Complex.real_smul]

private theorem dq_inequalities (L : Lattice) (κ : Fin 3 → ℝ) (w : Cell → ℂ)
    {l : ℝ} (hl : 0 ≤ l) (i : Fin 3) (t : ℝ) (x : Cell) :
    let d := dq L κ w i t x
    let h := dq L κ (fun y => radial l (w y)) i t x
    let z := dq L 0 (fun y => (height l (w y) : ℂ)) i t x
    ‖z‖^2 ≤ ‖h‖^2 ∧ ‖h‖^2 ≤ ⟪d,h⟫_ℝ := by
  dsimp only
  simp only [dq_apply]
  have hz : L.momentum 0 0 i = 0 := by simp [Lattice.momentum, Matrix.mulVec, dotProduct]
  rw [hz, show phase 0 t = 1 by simp [phase], one_mul, ← Complex.ofReal_sub,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.norm_eq_abs, sq_abs, ← mul_pow]
  exact magnetic_increment hl (phase_norm _ _) _ _ _

/-- For every physical coordinate the real covariant pairing controls both the complex test and
the ordinary gradient of the superlevel height. The complex test gradient vanishes on the open
sublevel. No regularity of the level surface is required. -/
theorem covGrad_truncation (L : Lattice) (κ : Fin 3 → ℝ) {w : Cell → ℂ} (hw : MemH1 w)
    {l : ℝ} (hl : 0 ≤ l) (i : Fin 3) :
    ∀ᵐ x ∂μcell,
    let d := covGrad L κ hw i x
    let h := covGrad L κ (radial_memH1 hl hw) i x
    let z := covGrad L 0 (height_memH1 hl hw) i x
    ‖z‖^2 ≤ ‖h‖^2 ∧ ‖h‖^2 ≤ (conj d * h).re ∧ (‖w x‖ < l → h = 0) := by
  let η := fun x => radial l (w x)
  let z := fun x => (height l (w x) : ℂ)
  obtain ⟨s, hs, hd⟩ := (dq_tendsto L κ hw i).exists_seq_tendsto_ae'
  obtain ⟨b, hb, hη⟩ := ((dq_tendsto L κ (radial_memH1 hl hw) i).comp hs).exists_seq_tendsto_ae
  obtain ⟨c, hc, hz⟩ := ((dq_tendsto L 0 (height_memH1 hl hw) i).comp
    (hs.comp hb.tendsto_atTop)).exists_seq_tendsto_ae
  let t := s ∘ b ∘ c
  have ht : Tendsto t atTop (𝓝[≠] 0) := hs.comp (hb.tendsto_atTop.comp hc.tendsto_atTop)
  filter_upwards [hd,hη,hz] with x hx hy hz'
  have hd' := hx.comp (hb.tendsto_atTop.comp hc.tendsto_atTop)
  have hη' := hy.comp hc.tendsto_atTop
  change Tendsto (fun n => dq L κ w i (t n) x) atTop _ at hd'
  change Tendsto (fun n => dq L κ η i (t n) x) atTop _ at hη'
  change Tendsto (fun n => dq L 0 z i (t n) x) atTop _ at hz'
  refine ⟨le_of_tendsto_of_tendsto' (hz'.norm.pow 2) (hη'.norm.pow 2)
    (fun n => (dq_inequalities L κ w hl i (t n) x).1), ?_, ?_⟩
  · have hreal : ‖covGrad L κ (radial_memH1 hl hw) i x‖^2 ≤
        ⟪covGrad L κ hw i x,covGrad L κ (radial_memH1 hl hw) i x⟫_ℝ :=
      le_of_tendsto_of_tendsto' (hη'.norm.pow 2) (hd'.inner (𝕜 := ℝ) hη')
        (fun n => (dq_inequalities L κ w hl i (t n) x).2)
    simpa only [real_inner_eq_re_inner ℂ, RCLike.inner_apply', RCLike.re_to_complex] using hreal
  · intro hlow
    let p := fun n => phase (L.momentum κ 0 i) (t n)
    have hshift : Tendsto (fun n => p n * w (step L i (t n)+x)) atTop (𝓝 (w x)) := by
      have ha := (((tendsto_nhdsWithin_iff.mp ht).1).smul hd').add_const (w x)
      have htn : ∀ᶠ n in atTop, t n ≠ 0 := ht.eventually self_mem_nhdsWithin
      apply Tendsto.congr' _ (by simpa using ha)
      filter_upwards [htn] with n hn
      simp [dq_apply, hn, p]
    have hsub : ∀ᶠ n in atTop, ‖w (step L i (t n)+x)‖ < l := by
      simpa [p, norm_mul, phase_norm] using hshift.norm.eventually_lt_const hlow
    have hzero : (fun n => dq L κ η i (t n) x) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hsub] with n hn
      simp [dq_apply, η, radial, not_lt.mpr hn.le, not_lt.mpr hlow.le]
    exact tendsto_nhds_unique hη' (tendsto_const_nhds.congr' hzero.symm)

end ThermalCrystals.NearbyTruncation
