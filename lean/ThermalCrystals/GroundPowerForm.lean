import ThermalCrystals.CriticalCellSobolev
import ThermalCrystals.PassageLpShift

/-! Quantitative form bounds for the unshifted physical Gamma kinetic form and
the closed-cell power step. All integrals use Haar probability measure. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.BottomLower

/-- The absorption exponent for an Lᵖ potential in three dimensions. -/
def formPower (p : ℝ) := (2*p/3 - 1)⁻¹

private theorem small_power {t k : ℝ} (ht : 1 < t) (hk : 0 < k) (a : ℝ) (ha : 0 ≤ a) :
    a ≤ k ^ (t-1)⁻¹ + k⁻¹ * a^t := by
  have hT := Real.rpow_pos_of_pos hk (t-1)⁻¹
  by_cases h : a ≤ k^(t-1)⁻¹
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hk.le) (Real.rpow_nonneg ha _)))
  have ha' := hT.trans (lt_of_not_ge h)
  have hk' : k ≤ a^(t-1) := by
    have hh := Real.rpow_le_rpow hT.le (le_of_not_ge h) (sub_nonneg.mpr ht.le)
    rwa [← Real.rpow_mul hk.le,inv_mul_cancel₀ (sub_ne_zero.mpr ht.ne'),Real.rpow_one] at hh
  have hh := mul_le_mul_of_nonneg_right hk' ha
  have he : a^(t-1)*a = a^t := by rw [← Real.rpow_add_one ha'.ne']; congr 1; ring
  rw [he] at hh
  have ht' : a ≤ k⁻¹ * a^t := by rw [← div_eq_inv_mul,le_div_iff₀ hk]; linarith
  exact ht'.trans (le_add_of_nonneg_left hT.le)

private theorem critical_pair {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W)
    {c : Cell → ℝ} {f : Cell → ℂ} (hcW : eLpNorm c (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (hf : MemH1 f) (h6 : MemLp f 6 μcell) :
    let t := 2*p/3
    Integrable (fun x => ‖c x‖^t * ‖f x‖^2) μcell ∧
      (∫ x, ‖c x‖^t * ‖f x‖^2 ∂μcell) ≤ W^t * lpNorm f 6 μcell ^ 2 := by
  let t := 2*p/3
  have ht : 0 < t := by dsimp [t]; linarith
  have hc : MemLp c (ENNReal.ofReal p) μcell := hcW.trans_lt ENNReal.ofReal_lt_top
  let A (x : Cell) := ‖c x‖^t
  let B (x : Cell) := ‖f x‖^2
  have hA : eLpNorm A (ENNReal.ofReal (3/2:ℝ)) μcell ≤ ENNReal.ofReal (W^t) := by
    dsimp only [A]
    rw [eLpNorm_norm_rpow _ hc.aestronglyMeasurable ht,← ENNReal.ofReal_mul (by norm_num),
      show (3/2:ℝ)*t = p by dsimp [t]; ring,← ENNReal.ofReal_rpow_of_nonneg hW ht.le]
    exact ENNReal.rpow_le_rpow hcW ht.le
  have hB : eLpNorm B (ENNReal.ofReal (3:ℝ)) μcell = ENNReal.ofReal (lpNorm f 6 μcell ^ 2) := by
    dsimp only [B]
    simp_rw [← Real.rpow_two]
    rw [eLpNorm_norm_rpow f hf.1.aestronglyMeasurable (by norm_num : (0:ℝ)<2),
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg (by norm_num),
      ofReal_lpNorm h6]
    norm_num
  have h : (3/2 : ℝ).HolderConjugate 3 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (3/2:ℝ)) (ENNReal.ofReal (3:ℝ)) := h.ennrealOfReal
  have he : eLpNorm (A • B) 1 μcell ≤ ENNReal.ofReal (W^t * lpNorm f 6 μcell ^ 2) := by
    refine (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := ENNReal.ofReal (3/2:ℝ))
      (q := ENNReal.ofReal (3:ℝ)) zero_lt_one).trans ((mul_le_mul' hA hB.le).trans_eq ?_)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hW _)]
  have hi : Integrable (A • B) μcell := memLp_one_iff_integrable.mp (he.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hi,?_⟩
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [toReal_eLpNorm,lpNorm_one_eq_integral_norm hi.aestronglyMeasurable,ENNReal.toReal_ofReal
    (mul_nonneg (Real.rpow_nonneg hW _) (sq_nonneg _))] at hr
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,A,B,Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))] using hr

private theorem cutoff_pair {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W)
    {c : Cell → ℝ} {f : Cell → ℂ} (hc : eLpNorm c (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W)
    (hf : MemH1 f) (h6 : MemLp f 6 μcell) {k : ℝ} (hk : 0 < k) :
    (∫ x, |c x| * ‖f x‖^2 ∂μcell) ≤
      k ^ formPower p * (∫ x, ‖f x‖^2 ∂μcell) + k⁻¹ * (W^(2*p/3) * lpNorm f 6 μcell ^ 2) := by
  obtain ⟨hi,hb⟩ := critical_pair hp hW hc hf h6
  let t := 2*p/3
  have ht : 1 < t := by dsimp [t]; linarith
  have hm := hf.1.integrable_norm_pow (p := 2) (by decide : 2 ≠ 0)
  obtain ⟨_,_,hdom⟩ := Passage.lp_ball_infinitesimal hp hW zero_lt_one
  have hfun (x : Cell) : |c x| * ‖f x‖^2 ≤
      (k^formPower p) * ‖f x‖^2 + k⁻¹ * (‖c x‖^t * ‖f x‖^2) := by
    simpa only [Real.norm_eq_abs,add_mul,mul_assoc,t,formPower] using
      mul_le_mul_of_nonneg_right (small_power ht hk |c x| (abs_nonneg _)) (sq_nonneg ‖f x‖)
  have hu := integral_mono (hdom c hc f hf).1.2 ((hm.const_mul _).add (hi.const_mul _)) hfun
  simp only [Pi.add_apply] at hu
  rw [integral_add (hm.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul] at hu
  exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hk.le)) _)

private theorem physical_sobolev (L : Lattice) :
    ∃ S > (0:ℝ), ∀ (f : Cell → ℂ), MemH1 f → MemLp f 6 μcell ∧
      lpNorm f 6 μcell ^ 2 ≤ S * ((kinForm L 0 f f).re + ∫ x, ‖f x‖^2 ∂μcell) := by
  obtain ⟨K,hK,hSob⟩ := fourier_h1_lpNorm_six
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  refine ⟨K^2 * (c⁻¹ + 7),by positivity,?_⟩
  intro f hf
  obtain ⟨h6,hf6⟩ := hSob f hf
  refine ⟨h6,?_⟩
  let E := Passage.cellEnergy f
  let T := (kinForm L 0 f f).re
  let M := ∫ x, ‖f x‖^2 ∂μcell
  have hE : 0 ≤ E := tsum_nonneg fun _ => by positivity
  have hT : 0 ≤ T := (kinForm_self_nonneg L 0 hf).2
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have h := Uniqueness.kinetic_h1_coercive L (κ := 0) (by simp [BZ,Set.mem_pi]) hf
  change c * E ≤ T + 7*c*M at h
  have h' : E ≤ c⁻¹*T+7*M := by
    apply (mul_le_mul_iff_right₀ hc).mp
    simpa [mul_add,← mul_assoc,hc.ne',mul_comm c 7] using h
  change lpNorm f 6 μcell ≤ K*Real.sqrt E at hf6
  calc
    _ ≤ (K*Real.sqrt E)^2 := pow_le_pow_left₀ lpNorm_nonneg hf6 2
    _ = K^2*E := by rw [mul_pow,Real.sq_sqrt hE]
    _ ≤ _ := by
      rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
      change E ≤ (c⁻¹+7)*(T+M)
      nlinarith only [h',hT,mul_nonneg (inv_nonneg.mpr hc.le) hM]

/-- Uniform quantitative form estimate in the physical kinetic energy. The coefficient
of the mass grows at most as ε^(-3/(2p-3)), including at p=2. -/
theorem closed_torus_form_bound (L : Lattice) {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W) :
    ∃ C > (0:ℝ), ∀ {ε : ℝ}, 0 < ε → ∀ {c : Cell → ℝ} {f : Cell → ℂ},
    eLpNorm c (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W → MemH1 f →
    (∫ x, |c x| * ‖f x‖^2 ∂μcell) ≤ ε * (kinForm L 0 f f).re +
      C * (1 + ε ^ (-formPower p)) * (∫ x, ‖f x‖^2 ∂μcell) := by
  obtain ⟨S,hS,hSob⟩ := physical_sobolev L
  let m := formPower p
  have hm : 0 < m := by dsimp [m,formPower]; apply inv_pos.mpr; linarith
  let B := W^(2*p/3) * S
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hW _) hS.le
  let D := B+1
  have hD : 0 < D := by dsimp [D]; linarith
  have hCD : 0 < D^m := Real.rpow_pos_of_pos hD _
  refine ⟨D^m+1,by positivity,?_⟩
  intro ε hε c f hc hf
  let k := max D (D / ε)
  have hk : 0 < k := hD.trans_le (le_max_left _ _)
  have hkB : k⁻¹*B ≤ 1 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hk,one_mul]
    exact (by dsimp [D]; linarith : B ≤ D).trans (le_max_left _ _)
  have hεB : k⁻¹*B ≤ ε := by
    rw [← div_eq_inv_mul,div_le_iff₀ hk]
    have hl := (div_le_iff₀ hε).mp (le_max_right D (D/ε))
    dsimp [k,D] at *; linarith
  have hn : 0 ≤ ε ^ (-m) := Real.rpow_nonneg hε.le _
  have hkm : k^m ≤ D^m * (1+ε^(-m)) := by
    by_cases h : D/ε ≤ D
    · rw [show k = D from max_eq_left h]
      nlinarith only [mul_nonneg hCD.le hn]
    · rw [show k = D/ε from max_eq_right (le_of_not_ge h), div_eq_mul_inv,
        Real.mul_rpow hD.le (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le, Real.rpow_neg hε.le]
      linarith only [hCD.le]
  let T := (kinForm L 0 f f).re
  let M := ∫ x, ‖f x‖^2 ∂μcell
  have hT : 0 ≤ T := (kinForm_self_nonneg L 0 hf).2
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨h6,h6b⟩ := hSob f hf
  have h := cutoff_pair hp hW hc hf h6 hk
  have hb := mul_le_mul_of_nonneg_left h6b (mul_nonneg (inv_nonneg.mpr hk.le) (Real.rpow_nonneg hW (2*p/3)))
  change _ ≤ k^m*M+k⁻¹*(W^(2*p/3)*lpNorm f 6 μcell^2) at h
  change _ ≤ ε*T+(D^m+1)*(1+ε^(-m))*M
  change (k⁻¹*W^(2*p/3))*_ ≤ (k⁻¹*W^(2*p/3))*(S*(T+M)) at hb
  have htrans : (∫ x, |c x| * ‖f x‖^2 ∂μcell) ≤ k^m*M+(k⁻¹*B)*T+(k⁻¹*B)*M := by
    dsimp only [B]; linarith only [h,hb]
  nlinarith only [htrans, mul_le_mul_of_nonneg_right hεB hT, mul_le_mul_of_nonneg_right hkB hM,
    mul_le_mul_of_nonneg_right hkm hM, mul_nonneg hn hM]

/-- A Caccioppoli bound with factor a gives the closed-torus reverse Hölder step.
Constants are shared by all cell functions and all potentials in the same Lᵖ ball. -/
theorem closed_torus_reverse_holder (L : Lattice) {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W) :
    ∃ C > (0:ℝ), ∀ {a : ℝ}, 0 ≤ a → ∀ {c : Cell → ℝ} {f : Cell → ℂ},
    eLpNorm c (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W → MemH1 f →
    (kinForm L 0 f f).re ≤ a * (∫ x, |c x| * ‖f x‖^2 ∂μcell) →
    MemLp f 6 μcell ∧ lpNorm f 6 μcell ^ 2 ≤
      C * (1+a) ^ (formPower p + 1) * (∫ x, ‖f x‖^2 ∂μcell) := by
  obtain ⟨D,hD,hform⟩ := closed_torus_form_bound L hp hW
  obtain ⟨S,hS,hsob⟩ := physical_sobolev L
  let m := formPower p
  have hm : 0 < m := by dsimp [m,formPower]; apply inv_pos.mpr; linarith
  let Q := D*(1+(2:ℝ)^m)
  have hQ : 0 ≤ Q := mul_nonneg hD.le (by positivity)
  refine ⟨S*(2*Q+1),by positivity,?_⟩
  intro a ha c f hc hf hT
  let M := ∫ x, ‖f x‖^2 ∂μcell
  let T := (kinForm L 0 f f).re
  let r := 1+a
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  have hT0 : 0 ≤ T := (kinForm_self_nonneg L 0 hf).2
  let ε := (2*r)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hal : a*ε ≤ 1/2 := by
    change a*(2*r)⁻¹ ≤ 1/2
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    dsimp [r]; linarith
  have he : ε^(-m) = (2:ℝ)^m*r^m := by
    dsimp only [ε]; rw [Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
      Real.mul_rpow (by norm_num) hr0.le]
  have h1 : 1 ≤ r^m := Real.one_le_rpow hr hm.le
  have hcoeff : D*(1+ε^(-m)) ≤ Q*r^m := by rw [he]; dsimp [Q]; nlinarith only [mul_le_mul_of_nonneg_left h1 hD.le]
  have hf' := mul_le_mul_of_nonneg_left (hform hε hc hf) ha
  have hpow : r^m*r = r^(m+1) := (Real.rpow_add_one hr0.ne' m).symm
  have hag : a ≤ r := by dsimp [r]; linarith
  have hh : T ≤ a*ε*T + a*(Q*r^m)*M := by
    change T ≤ a*(∫ x, |c x| * ‖f x‖^2 ∂μcell) at hT
    change a*_ ≤ a*(ε*T+D*(1+ε^(-m))*M) at hf'
    nlinarith only [hT,hf',mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ha hM)]
  have hTM : T ≤ 2*Q*r^(m+1)*M := by
    rw [← hpow]
    nlinarith only [hh,mul_le_mul_of_nonneg_right hal hT0,mul_le_mul_of_nonneg_right hag
      (mul_nonneg (mul_nonneg hQ (Real.rpow_nonneg hr0.le m)) hM)]
  obtain ⟨h6,h6b⟩ := hsob f hf
  refine ⟨h6,h6b.trans ?_⟩
  change S*(T+M) ≤ S*(2*Q+1)*r^(m+1)*M
  have h1' : 1 ≤ r^(m+1) := Real.one_le_rpow hr (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left hTM hS.le,mul_le_mul_of_nonneg_right h1' (mul_nonneg hS.le hM)]


/-- The actual power step used on z = g+δ. It covers all negative powers and
positive s ≤ 2/3. The output is a moment at 3s with a polynomial loss uniform
in s, z, c and the mesh. -/
theorem closed_torus_power_step (L : Lattice) {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W) :
    ∃ C > (0:ℝ), ∀ {s : ℝ}, s ≤ 2/3 → ∀ {c z : Cell → ℝ},
      eLpNorm c (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      (∀ᵐ x ∂μcell, 0 ≤ c x) → (∀ᵐ x ∂μcell, 0 < z x) →
      let f : Cell → ℂ := fun x => ((z x ^ (s/2) : ℝ) : ℂ)
      MemH1 f →
      8*(1-s)*(kinForm L 0 f f).re ≤ s^2 * (∫ x, c x * z x ^ s ∂μcell) →
      Integrable (fun x => z x ^ (3*s)) μcell ∧
        (∫ x, z x ^ (3*s) ∂μcell) ^ (1/3 : ℝ) ≤
          C * (1+|s|) ^ (2*(formPower p+1)) * (∫ x, z x^s ∂μcell) := by
  obtain ⟨C,hC,hstep⟩ := closed_torus_reverse_holder L hp hW
  refine ⟨C,hC,?_⟩
  intro s hs c z hc hc0 hz f hf hgrad
  have he2 : (fun x => ‖f x‖^2) =ᵐ[μcell] (fun x => z x ^ s) := by
    filter_upwards [hz] with x hx
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  have he6 : (fun x => ‖f x‖^6) =ᵐ[μcell] (fun x => z x ^ (3*s)) := by
    filter_upwards [hz] with x hx
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  have hpint : (∫ x, |c x| * ‖f x‖^2 ∂μcell) = ∫ x, c x * z x^s ∂μcell := by
    apply integral_congr_ae
    filter_upwards [hc0,he2] with x hx hy; rw [abs_of_nonneg hx,hy]
  let a := s^2 / (8*(1-s))
  have hd : 0 < 8*(1-s) := by linarith
  have ha : 0 ≤ a := div_nonneg (sq_nonneg s) hd.le
  have hh : (kinForm L 0 f f).re ≤ a * ∫ x, |c x| * ‖f x‖^2 ∂μcell := by
    rw [hpint]
    dsimp only [a]
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [hgrad]
  obtain ⟨h6,hr⟩ := hstep ha hc hf hh
  refine ⟨(h6.integrable_norm_pow (p := 6) (by decide : 6 ≠ 0)).congr he6,?_⟩
  have hl : lpNorm f 6 μcell ^ 2 = (∫ x, z x^(3*s) ∂μcell) ^ (1/3 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h6.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity),integral_congr_ae he6]
    norm_num
  rw [← hl]
  have ha2 : a ≤ s^2 := by
    apply (div_le_iff₀ hd).mpr
    have hden : 1 ≤ 8*(1-s) := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hden (sq_nonneg s)
  have hbase : 1+a ≤ (1+|s|)^2 := by nlinarith [sq_abs s,abs_nonneg s]
  have hm : 0 ≤ formPower p + 1 := by
    have : 0 < 2*p/3-1 := by linarith
    unfold formPower
    positivity
  have hfct := Real.rpow_le_rpow (add_nonneg zero_le_one ha) hbase hm
  rw [← Real.rpow_natCast,← Real.rpow_mul (show 0 ≤ 1+|s| by positivity)] at hfct
  rw [integral_congr_ae he2] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfct hC.le)
    (integral_nonneg_of_ae (hz.mono fun x hx => Real.rpow_nonneg hx.le _)))


/-- The kinetic factor tends quadratically to zero at s=0. The lattice Poincaré
estimate can therefore be applied to either regularized sign of the power. -/
theorem closed_torus_small_power_energy (L : Lattice) {p W : ℝ} (hp : 3/2 < p) (hW : 0 ≤ W) :
    ∃ K > (0:ℝ), ∀ {s : ℝ}, |s| ≤ 1/2 → ∀ {c z : Cell → ℝ},
      eLpNorm c (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal W →
      (∀ᵐ x ∂μcell, 0 ≤ c x) → (∀ᵐ x ∂μcell, 0 < z x) →
      let f : Cell → ℂ := fun x => ((z x ^ (s/2) : ℝ) : ℂ)
      MemH1 f →
      8*(1-s)*(kinForm L 0 f f).re ≤ s^2 * (∫ x, c x * z x ^ s ∂μcell) →
      (kinForm L 0 f f).re ≤ K * s^2 * (∫ x, z x^s ∂μcell) := by
  obtain ⟨K,hK,hform⟩ := closed_torus_form_bound L hp hW
  refine ⟨2*K,by positivity,?_⟩
  intro s hs c z hc hc0 hz f hf hgrad
  have he2 : (fun x => ‖f x‖^2) =ᵐ[μcell] (fun x => z x ^ s) := by
    filter_upwards [hz] with x hx
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    congr 1; push_cast; ring
  have hint : (∫ x, |c x| * ‖f x‖^2 ∂μcell) = ∫ x, c x*z x^s ∂μcell := by
    apply integral_congr_ae
    filter_upwards [he2,hc0] with x hx hy; rw [abs_of_nonneg hy,hx]
  have he := hform (ε := 1) zero_lt_one hc hf
  rw [hint,integral_congr_ae he2,Real.one_rpow,one_mul] at he
  have ht := (kinForm_self_nonneg L 0 hf).2
  have hs' : s^2 ≤ 1 := by
    rw [← sq_abs s]
    exact (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans (by norm_num)
  have hlo : 4 ≤ 8*(1-s) := by linarith [le_abs_self s]
  nlinarith only [hgrad,mul_le_mul_of_nonneg_right hlo ht,mul_le_mul_of_nonneg_right hs' ht,
    mul_le_mul_of_nonneg_left he (sq_nonneg s),ht]

end ThermalCrystals.BottomLower
