module

public import ThermalCrystals.Ground.NormalizedEnergy
public import ThermalCrystals.Ground.NormalizedFamily

/-!
# The potential of a finite family of orbitals

For finitely many eigenfunctions of `h_v`, in any Bloch fibres, with density `d`, the `L³` norm of
`v - Δd / (4d)` is bounded by a constant that depends only on the lower and upper bounds of `d`,
on `‖Δd‖₂`, on the third moment of the eigenvalues and on a lower bound of `h_v(0)`.
-/

open MeasureTheory Filter Set
open scoped ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient

private theorem holder_double (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
  rw [← two_mul, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]⟩

private theorem cube_sum_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 9 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg hb hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg ha hc) (sq_nonneg (a - c)), mul_nonneg ha (sq_nonneg (b - c)),
    mul_nonneg hb (sq_nonneg (a - c)), mul_nonneg hc (sq_nonneg (a - b))]

private theorem sq_memLp {E : Type*} [NormedAddCommGroup E] {f : Cell → E} {p q : ℝ≥0∞}
    (hq : q = 2 * p) (hf : MemLp f q μcell) : MemLp (fun x => ‖f x‖ ^ 2) p μcell := by
  subst hq
  have := holder_double p
  simpa only [sq] using hf.norm.fun_mul (r := p) hf.norm

/-- The energy inequality for a real function in the fibre zero, written with integrals. -/
theorem form_bound_real {L : Lattice} {v A : Cell → ℝ} {e₀ : ℝ}
    (hE : ∀ f, MemH1 f → -e₀ * (inner2 f f).re ≤ (form L v 0 f f).re)
    (hA : MemH1 fun x => (A x : ℂ)) :
    -e₀ * ∫ x, A x ^ 2 ∂μcell ≤
      1 / 2 * ∫ x, ∑ j, ‖covGrad L 0 hA j x‖ ^ 2 ∂μcell + ∫ x, v x * A x ^ 2 ∂μcell := by
  have h := hE _ hA
  have h1 : ∫ x, (v x : ℂ) * (conj (A x : ℂ) * (A x : ℂ)) ∂μcell =
      ((∫ x, v x * A x ^ 2 ∂μcell : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  rw [form, h1, kinForm_eq_covGrad L 0 hA hA, Uniqueness.inner2_self_re hA.1] at h
  rw [integral_finsetSum _ fun j _ => (Lp.memLp _).integrable_norm_pow two_ne_zero]
  simp only [Complex.add_re, Complex.ofReal_re, Fin.sum_univ_three, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, one_div, Complex.mul_re, Complex.inv_re, Complex.inv_im,
    Uniqueness.inner2_self_re (Lp.memLp _)] at h ⊢
  norm_num at h ⊢
  linarith

/-- The cubic bound for a family of unit vectors in terms of its potential equation. -/
theorem unit_family_residual (L : Lattice) : ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] {v : Cell → ℝ}
    {κ : ι → Fin 3 → ℝ} {ε : ι → ℝ} {u : ι → Cell → ℂ} {ρ : Fin 3 → Cell → ℝ} {s : Cell → ℝ}
    {e₀ J : ℝ} (_ : MemLp v 2 μcell) (_ : MemLp s 2 μcell) (_ : ∀ i, MemLp (ρ i) 6 μcell)
    (_ : ∀ f, MemH1 f → -e₀ * (inner2 f f).re ≤ (form L v 0 f f).re)
    (hu : ∀ c, MemH1 (u c)) (hΨ : ∀ c i, MemH1 (covGrad L (κ c) (hu c) i))
    (_ : ∀ᵐ x ∂μcell, ∑ c, ‖u c x‖ ^ 2 = 1)
    (_ : ∀ c, ∀ᵐ x ∂μcell, ∑ i, covGrad L (κ c) (hΨ c i) i x =
      (2 * (v x + (∑ i, ρ i x ^ 2) / 2 - s x / 2) : ℝ) * u c x - 2 * ((ε c : ℂ) * u c x) -
        2 * ∑ i, (ρ i x : ℂ) * covGrad L (κ c) (hu c) i x)
    (_ : ∫ x, (1 + ∑ c, (1 + |ε c|) ^ 3 * ‖u c x‖ ^ 2 + (∑ i, ρ i x ^ 2) ^ 3 + s x ^ 2) ∂μcell ≤ J),
    Integrable (fun x => |v x - s x / 2| ^ 3) μcell ∧
      ∫ x, |v x - s x / 2| ^ 3 ∂μcell ≤ C * ((1 + e₀ ^ 2) * J) ^ 3 := by
  obtain ⟨S, hS, hs6⟩ := modulus_sobolev L
  refine ⟨9 * (1 + S * 29002 ^ 3), by positivity, ?_⟩
  intro ι _ v κ ε u ρ s e₀ J hv hs hρ hE hu hΨ h1 hL hJ
  let ψ (p : ι × Fin 3) : Cell → ℂ := covGrad L (κ p.1) (hu p.1) p.2
  have hψ (p) : MemH1 (ψ p) := hΨ p.1 p.2
  let A := familyModulus 1 ψ
  have hA : MemH1 fun x => (A x : ℂ) := familyModulus_memH1 hψ
  let a (x : Cell) := ∑ i, ∑ c, ‖covGrad L (κ c) (hu c) i x‖ ^ 2
  let r (x : Cell) := ∑ i, ρ i x ^ 2
  let w (x : Cell) := ∑ c, ε c ^ 2 * ‖u c x‖ ^ 2
  let Y (x : Cell) := ∑ c, (1 + |ε c|) ^ 3 * ‖u c x‖ ^ 2
  let e (x : Cell) := ∑ c, ε c * ‖u c x‖ ^ 2
  let g (x : Cell) := ∑ j, ‖covGrad L 0 hA j x‖ ^ 2
  let h (x : Cell) := ∑ i, ∑ j, ∑ c, ‖covGrad L (κ c) (hΨ c i) j x‖ ^ 2
  let t (x : Cell) := ∑ c, ‖∑ i, covGrad L (κ c) (hΨ c i) i x‖ ^ 2
  have hAa (x) : A x ^ 2 = 1 + a x := by
    rw [familyModulus_sq, one_pow, Fintype.sum_prod_type_right]
  -- integrability
  have ha2 : MemLp a 2 μcell := memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun c _ =>
    sq_memLp (by norm_num) (memLp_four_of_memH1 (hΨ c i))
  have hu2 (c) : Integrable (fun x => ‖u c x‖ ^ 2) μcell := (hu c).1.integrable_norm_pow two_ne_zero
  have iw : Integrable w μcell := integrable_finsetSum _ fun c _ => (hu2 c).const_mul _
  have iY : Integrable Y μcell := integrable_finsetSum _ fun c _ => (hu2 c).const_mul _
  have ig : Integrable g μcell := integrable_finsetSum _ fun j _ =>
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  have ih : Integrable h μcell := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun c _ => (Lp.memLp _).integrable_norm_pow two_ne_zero
  have it : Integrable t μcell := integrable_finsetSum _ fun c _ =>
    (memLp_finsetSum Finset.univ fun i _ => Lp.memLp (covGrad L (κ c) (hΨ c i) i)).integrable_norm_pow
      two_ne_zero
  have hr3 : MemLp r 3 μcell := memLp_finsetSum _ fun i _ => by
    simpa only [Real.norm_eq_abs, sq_abs] using sq_memLp (p := 3) (by norm_num) (hρ i)
  have ir3 : Integrable (fun x => r x ^ 3) μcell :=
    (hr3.integrable_norm_pow three_ne_zero).congr (.of_forall fun x => by
      dsimp only
      rw [Real.norm_of_nonneg (by positivity)])
  have ir2 : Integrable (fun x => r x ^ 2) μcell :=
    (hr3.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
  have hA1 : MemLp (fun x => 1 + a x) 2 μcell := (memLp_const 1).add ha2
  have key : ∀ᵐ x ∂μcell, e x ^ 2 ≤ w x ∧ w x ≤ Y x ∧ |e x| ^ 3 ≤ Y x ∧
      2 * v x = 2 * e x - a x + s x - r x ∧ t x ≤ a x ^ 2 + 8 * w x + 8 * (r x * a x) ∧
      g x + a x ^ 2 / 3 ≤ h x := by
    have hg := ae_all_iff.mpr (familyModulus_grad (δ := 1) L (fun p : ι × Fin 3 => κ p.1) hψ)
    filter_upwards [h1, unit_family_derivatives hu hΨ h1, ae_all_iff.mpr hL, hg] with
      x x1 x2 x3 x4
    have hw := weighted_moments (e := ε) (fun c => sq_nonneg ‖u c x‖) x1
    have hf := family_pointwise (W := fun c => (ε c : ℂ) * u c x) x1 x2.1 x2.2 x3
    have he : ∑ c, (conj (u c x) * ((ε c : ℂ) * u c x)).re = e x := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hW : ∑ c, ‖(ε c : ℂ) * u c x‖ ^ 2 = w x := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [he, hW] at hf
    have hp : 0 < A x := familyModulus_pos one_pos x
    have hG (j) : covGrad L 0 hA j x = ((covGrad L 0 hA j x).re : ℂ) ∧
        A x * (covGrad L 0 hA j x).re =
          ∑ i, ∑ c, (conj (covGrad L (κ c) (hu c) i x) * covGrad L (κ c) (hΨ c i) j x).re := by
      have h4 : (A x : ℂ) * covGrad L 0 hA j x = _ := x4 j
      have h5 := congrArg Complex.re h4
      have h6 := congrArg Complex.im h4
      rw [Complex.re_ofReal_mul, Complex.ofReal_re, Fintype.sum_prod_type_right] at h5
      rw [Complex.im_ofReal_mul, Complex.ofReal_im] at h6
      refine ⟨Complex.ext rfl ?_, h5⟩
      rw [Complex.ofReal_im]
      exact (mul_eq_zero.mp h6).resolve_left hp.ne'
    have h7 := hf.2.2 hp (by rw [hAa]; exact le_add_of_nonneg_left zero_le_one) fun j => (hG j).2
    have h8 : g x = ∑ j, (covGrad L 0 hA j x).re ^ 2 := Finset.sum_congr rfl fun j _ => by
      conv_lhs => rw [(hG j).1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine ⟨hw.1, hw.2.1, hw.2.2, ?_, hf.2.1, h8 ▸ h7⟩
    have := hf.1
    dsimp only [a, r]
    linarith
  have hE' := form_bound_real hE hA
  simp only [hAa] at hE'
  have hht : ∫ x, h x ∂μcell = ∫ x, t x ∂μcell := by
    have i1 (c i j) : Integrable (fun x => ‖covGrad L (κ c) (hΨ c i) j x‖ ^ 2) μcell :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    have i2 (c) : Integrable (fun x => ‖∑ i, covGrad L (κ c) (hΨ c i) i x‖ ^ 2) μcell :=
      (memLp_finsetSum Finset.univ fun i _ => Lp.memLp (covGrad L (κ c) (hΨ c i) i)).integrable_norm_pow
        two_ne_zero
    simp only [h, t]
    rw [integral_finsetSum _ fun c _ => i2 c]
    simp only [← integral_hessian_sq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun c _ => i1 c i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun c _ => i1 c i j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun c _ => i1 c i j]
  have hn := normalized_energy (ha2.integrable one_le_two) ha2.integrable_sq ig ih it iw ir2
    hs.integrable_sq (hv.integrable_mul hA1) (.of_forall fun x => by positivity)
    (key.mono fun x hx => hx.1) (key.mono fun x hx => hx.2.2.2.1)
    (key.mono fun x hx => hx.2.2.2.2.1) (key.mono fun x hx => hx.2.2.2.2.2) hht hE'
  have hY0 (x) : 0 ≤ Y x := by positivity
  have hr0 (x) : 0 ≤ r x := by positivity
  have ha0 (x) : 0 ≤ a x := by positivity
  have iB : Integrable (fun x => 1 + Y x + r x ^ 3 + s x ^ 2) μcell :=
    (((integrable_const 1).add iY).add ir3).add hs.integrable_sq
  have hJ1 : 1 ≤ J := by
    refine le_trans ?_ hJ
    have h2 : ∫ _, (1 : ℝ) ∂μcell = 1 := by simp
    refine h2.symm.trans_le (integral_mono (integrable_const 1) iB fun x => ?_)
    change 1 ≤ 1 + Y x + r x ^ 3 + s x ^ 2
    linarith [hY0 x, sq_nonneg (s x), pow_nonneg (hr0 x) 3]
  have hI : ∫ x, (1 + w x + r x ^ 2 + s x ^ 2) ∂μcell ≤ 2 * J := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ zero_le_two)
    rw [← integral_const_mul]
    refine integral_mono_ae ((((integrable_const 1).add iw).add ir2).add hs.integrable_sq)
      (iB.const_mul 2) ?_
    filter_upwards [key] with x hx
    have h2 : r x ^ 2 ≤ 1 + r x ^ 3 := by
      nlinarith [hr0 x, mul_nonneg (hr0 x) (sq_nonneg (r x - 1)), sq_nonneg (r x - 1)]
    have := hx.2.1
    change 1 + w x + r x ^ 2 + s x ^ 2 ≤ 2 * (1 + Y x + r x ^ 3 + s x ^ 2)
    linarith [hY0 x, pow_nonneg (hr0 x) 3, sq_nonneg (s x)]
  have hE0 : 0 ≤ 1 + e₀ ^ 2 := by positivity
  have hA2 : ∫ x, ‖(A x : ℂ)‖ ^ 2 ∂μcell ≤ 2 + ∫ x, a x ^ 2 ∂μcell := by
    have h2 : ∫ x, (2 + a x ^ 2) ∂μcell = 2 + ∫ x, a x ^ 2 ∂μcell := by
      rw [integral_add (integrable_const 2) ha2.integrable_sq]
      simp
    rw [← h2]
    refine integral_mono (hA.1.integrable_norm_pow two_ne_zero)
      ((integrable_const 2).add ha2.integrable_sq) fun x => ?_
    dsimp only
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hAa]
    nlinarith [sq_nonneg (a x - 1)]
  have h6 := hs6 hA
  have hT : ∫ x, ‖(A x : ℂ)‖ ^ 6 ∂μcell ≤ S * (29002 * ((1 + e₀ ^ 2) * J)) ^ 3 := by
    refine h6.2.trans ?_
    gcongr
    have h7 : ∫ x, g x ∂μcell = ∑ i, ∫ x, ‖covGrad L 0 hA i x‖ ^ 2 ∂μcell :=
      integral_finsetSum _ fun j _ => (Lp.memLp _).integrable_norm_pow two_ne_zero
    rw [← h7]
    have h8 := mul_le_mul_of_nonneg_left hI hE0
    have h9 : 1 ≤ (1 + e₀ ^ 2) * J := one_le_mul_of_one_le_of_one_le (by nlinarith) hJ1
    linarith [hn.1, hn.2]
  have i6 : Integrable (fun x => ‖(A x : ℂ)‖ ^ 6) μcell :=
    MemLp.integrable_norm_pow (p := 6) h6.1 (by norm_num)
  have hYr : ∫ x, (Y x + r x ^ 3) ∂μcell ≤ J := by
    refine le_trans (integral_mono (iY.add ir3) iB fun x => ?_) hJ
    change Y x + r x ^ 3 ≤ 1 + Y x + r x ^ 3 + s x ^ 2
    linarith [sq_nonneg (s x)]
  have i7 : Integrable (fun x => 9 * (Y x + r x ^ 3 + ‖(A x : ℂ)‖ ^ 6)) μcell :=
    ((iY.add ir3).add i6).const_mul 9
  have hmaj : ∀ᵐ x ∂μcell, |v x - s x / 2| ^ 3 ≤ 9 * (Y x + r x ^ 3 + ‖(A x : ℂ)‖ ^ 6) := by
    filter_upwards [key] with x hx
    have h1 : v x - s x / 2 = e x - a x / 2 - r x / 2 := by linarith [hx.2.2.2.1]
    have h2 : |e x - a x / 2 - r x / 2| ≤ |e x| + a x / 2 + r x / 2 := by
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ?_)
      · rw [abs_of_nonneg (by linarith [ha0 x])]
      · rw [abs_of_nonneg (by linarith [hr0 x])]
    have h3 : ‖(A x : ℂ)‖ ^ 6 = (1 + a x) ^ 3 := by
      rw [Complex.norm_real, Real.norm_eq_abs, ← hAa, ← sq_abs (A x)]
      ring
    have h4 := cube_sum_le (abs_nonneg (e x)) (div_nonneg (ha0 x) zero_le_two)
      (div_nonneg (hr0 x) zero_le_two)
    have h5 : a x ^ 3 ≤ (1 + a x) ^ 3 := by
      have := ha0 x
      gcongr
      linarith
    rw [h1]
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 3).trans (h4.trans ?_)
    change _ ≤ 9 * (Y x + r x ^ 3 + ‖(A x : ℂ)‖ ^ 6)
    rw [h3]
    linarith [hx.2.2.1, pow_nonneg (ha0 x) 3, pow_nonneg (hr0 x) 3]
  have hm3 : AEStronglyMeasurable (fun x => |v x - s x / 2| ^ 3) μcell :=
    (hv.sub (hs.mul_const (1 / 2))).aestronglyMeasurable.norm.pow 3 |>.congr
      (.of_forall fun x => by simp [Real.norm_eq_abs, div_eq_mul_inv])
  refine ⟨i7.mono' hm3 (hmaj.mono fun x hx => ?_), ?_⟩
  · rwa [Real.norm_of_nonneg (by positivity)]
  calc ∫ x, |v x - s x / 2| ^ 3 ∂μcell
      ≤ ∫ x, 9 * (Y x + r x ^ 3 + ‖(A x : ℂ)‖ ^ 6) ∂μcell :=
        integral_mono_of_nonneg (.of_forall fun x => by positivity) i7 hmaj
    _ = 9 * (∫ x, (Y x + r x ^ 3) ∂μcell + ∫ x, ‖(A x : ℂ)‖ ^ 6 ∂μcell) := by
        have i8 : Integrable (fun x => Y x + r x ^ 3) μcell := iY.add ir3
        rw [integral_const_mul, ← integral_add i8 i6]
    _ ≤ 9 * (((1 + e₀ ^ 2) * J) ^ 3 + S * (29002 * ((1 + e₀ ^ 2) * J)) ^ 3) := by
        have h1 : J ≤ (1 + e₀ ^ 2) * J := le_mul_of_one_le_left (by linarith) (by nlinarith)
        have h2 : (1 + e₀ ^ 2) * J ≤ ((1 + e₀ ^ 2) * J) ^ 3 :=
          le_self_pow₀ (hJ1.trans h1) three_ne_zero
        gcongr
        linarith
    _ = 9 * (1 + S * 29002 ^ 3) * ((1 + e₀ ^ 2) * J) ^ 3 := by ring
private theorem integral_norm_pow {E : Type*} [NormedAddCommGroup E] {f : Cell → E} {p : ℕ}
    (hp : p ≠ 0) (hf : AEStronglyMeasurable f μcell) :
    ∫ x, ‖f x‖ ^ p ∂μcell = lpNorm f p μcell ^ p := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hp) (by simp) hf]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μcell := by positivity
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, inv_mul_cancel₀ (by exact_mod_cast hp), Real.rpow_one]

private theorem div_density {d f : Cell → ℝ} {m M : ℝ} {p : ℝ≥0∞} (dm : AEStronglyMeasurable d μcell)
    (hm : 0 < m) (hr : ∀ᵐ x ∂μcell, d x ∈ Icc m M) (hf : MemLp f p μcell) :
    MemLp (fun x => f x / (2 * d x)) p μcell ∧
      ∀ᵐ x ∂μcell, |f x / (2 * d x)| ≤ |f x| / (2 * m) := by
  have h : ∀ᵐ x ∂μcell, |f x / (2 * d x)| ≤ |f x| / (2 * m) := hr.mono fun x hx => by
    rw [abs_div, abs_of_pos (show 0 < 2 * d x by linarith [hx.1])]
    gcongr
    exact hx.1
  have hc : AEStronglyMeasurable (fun x => f x / (2 * d x)) μcell :=
    (hf.aestronglyMeasurable.aemeasurable.div (dm.aemeasurable.const_mul 2)).aestronglyMeasurable
  refine ⟨hf.of_le_mul (c := (2 * m)⁻¹) hc (h.mono fun x hx => ?_), h⟩
  simpa only [div_eq_inv_mul, Real.norm_eq_abs] using hx

private theorem family_majorant {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ c, 0 ≤ w c)
    {φ u : ι → Cell → ℂ} {D ρ : Fin 3 → Cell → ℝ} {l s : Cell → ℝ} {m T R K : ℝ} (hm : 0 < m)
    (hφ : ∀ c, MemLp (φ c) 2 μcell) (hu : ∀ᵐ x ∂μcell, ∀ c, ‖u c x‖ ^ 2 ≤ ‖φ c x‖ ^ 2 / m)
    (hT : ∑ c, w c * ∫ x, ‖φ c x‖ ^ 2 ∂μcell ≤ T) (hD : ∀ i, MemLp (D i) 6 μcell)
    (hR : ∀ i, lpNorm (D i) 6 μcell ≤ R) (hρ : ∀ i, ∀ᵐ x ∂μcell, |ρ i x| ≤ |D i x| / (2 * m))
    (hl : MemLp l 2 μcell) (hK : lpNorm l 2 μcell ≤ K)
    (hs : ∀ᵐ x ∂μcell, |s x| ≤ |l x| / (2 * m)) :
    ∫ x, (1 + ∑ c, w c * ‖u c x‖ ^ 2 + (∑ i, ρ i x ^ 2) ^ 3 + s x ^ 2) ∂μcell ≤
      1 + T / m + 9 * (3 * (R ^ 6 / (2 * m) ^ 6)) + K ^ 2 / (2 * m) ^ 2 := by
  have i1 (c) : Integrable (fun x => w c * ‖φ c x‖ ^ 2) μcell :=
    ((hφ c).integrable_norm_pow two_ne_zero).const_mul _
  have i2 : Integrable (fun x => ∑ c, w c * ‖φ c x‖ ^ 2) μcell := integrable_finsetSum _ fun c _ => i1 c
  have i3 (i) : Integrable (fun x => ‖D i x‖ ^ 6) μcell :=
    MemLp.integrable_norm_pow (p := 6) (hD i) (by norm_num)
  have i4 : Integrable (fun x => ∑ i, ‖D i x‖ ^ 6) μcell := integrable_finsetSum _ fun i _ => i3 i
  have i5 : Integrable (fun x => ‖l x‖ ^ 2) μcell := hl.integrable_norm_pow two_ne_zero
  have i6 : Integrable (fun x => 1 + (∑ c, w c * ‖φ c x‖ ^ 2) / m) μcell :=
    (integrable_const 1).add (i2.div_const m)
  have i7 : Integrable (fun x => 1 + (∑ c, w c * ‖φ c x‖ ^ 2) / m +
      9 * ((∑ i, ‖D i x‖ ^ 6) / (2 * m) ^ 6)) μcell := i6.add ((i4.div_const _).const_mul 9)
  calc ∫ x, (1 + ∑ c, w c * ‖u c x‖ ^ 2 + (∑ i, ρ i x ^ 2) ^ 3 + s x ^ 2) ∂μcell
      ≤ ∫ x, (1 + (∑ c, w c * ‖φ c x‖ ^ 2) / m + 9 * ((∑ i, ‖D i x‖ ^ 6) / (2 * m) ^ 6) +
          ‖l x‖ ^ 2 / (2 * m) ^ 2) ∂μcell := by
        refine integral_mono_of_nonneg (.of_forall fun x => ?_) (i7.add (i5.div_const _)) ?_
        · have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) =>
            mul_nonneg (hw c) (sq_nonneg ‖u c x‖)
          dsimp only [Pi.zero_apply]
          positivity
        filter_upwards [hu, ae_all_iff.mpr hρ, hs] with x xu xρ xs
        have h1 : ∑ c, w c * ‖u c x‖ ^ 2 ≤ (∑ c, w c * ‖φ c x‖ ^ 2) / m := by
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun c _ => ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (xu c) (hw c)
        have h2 : (∑ i, ρ i x ^ 2) ^ 3 ≤ 9 * ((∑ i, ‖D i x‖ ^ 6) / (2 * m) ^ 6) := by
          have h (i) : (ρ i x ^ 2) ^ 3 ≤ ‖D i x‖ ^ 6 / (2 * m) ^ 6 := by
            rw [← sq_abs, ← pow_mul, ← div_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (xρ i) 6
          rw [Finset.sum_div, Fin.sum_univ_three, Fin.sum_univ_three]
          refine (cube_sum_le (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)).trans ?_
          linarith [h 0, h 1, h 2]
        have h3 : s x ^ 2 ≤ ‖l x‖ ^ 2 / (2 * m) ^ 2 := by
          rw [← sq_abs, ← div_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) xs 2
        linarith
    _ = 1 + (∑ c, w c * ∫ x, ‖φ c x‖ ^ 2 ∂μcell) / m +
          9 * ((∑ i, ∫ x, ‖D i x‖ ^ 6 ∂μcell) / (2 * m) ^ 6) +
          (∫ x, ‖l x‖ ^ 2 ∂μcell) / (2 * m) ^ 2 := by
        rw [integral_add i7 (i5.div_const _), integral_add i6 ((i4.div_const _).const_mul 9),
          integral_add (integrable_const 1) (i2.div_const m)]
        simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
        rw [integral_finsetSum _ fun c _ => i1 c, integral_finsetSum _ fun i _ => i3 i]
        simp only [integral_const_mul]
    _ ≤ _ := by
        have h (i) : ∫ x, ‖D i x‖ ^ 6 ∂μcell ≤ R ^ 6 := by
          rw [integral_norm_pow (by norm_num) (hD i).aestronglyMeasurable]
          exact pow_le_pow_left₀ lpNorm_nonneg (hR i) 6
        have h' : ∑ i, ∫ x, ‖D i x‖ ^ 6 ∂μcell ≤ 3 * R ^ 6 := by
          rw [Fin.sum_univ_three]
          linarith [h 0, h 1, h 2]
        have h2 : ∫ x, ‖l x‖ ^ 2 ∂μcell ≤ K ^ 2 := by
          rw [integral_norm_pow (by norm_num) hl.aestronglyMeasurable]
          exact pow_le_pow_left₀ lpNorm_nonneg hK 2
        rw [← mul_div_assoc 3]
        gcongr

private theorem inv_sqrt_scale {ι : Type*} [Fintype ι] {φ : ι → Cell → ℂ} {d : Cell → ℝ} {m M : ℝ}
    (hm : 0 < m) (hd : ∀ᵐ x ∂μcell, ∑ c, ‖φ c x‖ ^ 2 = d x) (hr : ∀ᵐ x ∂μcell, d x ∈ Icc m M) :
    ∀ᵐ x ∂μcell, ∑ c, ‖φ c x * ((d x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2 = 1 ∧
      ∀ c, ‖φ c x * ((d x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤ ‖φ c x‖ ^ 2 / m := by
  filter_upwards [hd, hr] with x xd xr
  have h0 : 0 < d x := hm.trans_le xr.1
  have h (c) : ‖φ c x * ((d x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2 = ‖φ c x‖ ^ 2 / d x := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul h0.le, div_eq_mul_inv, ← Real.rpow_neg_one]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  refine ⟨?_, fun c => ?_⟩
  · simp only [h, ← Finset.sum_div, xd, div_self h0.ne']
  · rw [h]
    gcongr
    exact xr.1

/-- The cubic bound for the potential of a finite family of orbitals. -/
theorem finite_family_residual (L : Lattice) {m : ℝ} (hm : 0 < m) (M K T e₀ : ℝ) :
    ∃ C : ℝ, ∀ {ι : Type*} [Fintype ι] {v : Cell → ℝ} {κ : ι → Fin 3 → ℝ} {ε : ι → ℝ}
      {φ : ι → Cell → ℂ} {d l : Cell → ℝ}, MemLp v 2 μcell →
      (∀ f, MemH1 f → -e₀ * (inner2 f f).re ≤ (form L v 0 f f).re) →
      (∀ c, IsWeakEigen L v (κ c) (φ c) (ε c)) → (∀ c, MemLp (φ c) ∞ μcell) →
      IsLaplacian L d l → MemLp l 2 μcell → lpNorm l 2 μcell ≤ K →
      (∀ᵐ x ∂μcell, ∑ c, ‖φ c x‖ ^ 2 = d x) → (∀ᵐ x ∂μcell, d x ∈ Icc m M) →
      ∑ c, (1 + |ε c|) ^ 3 * ∫ x, ‖φ c x‖ ^ 2 ∂μcell ≤ T →
      Integrable (fun x => |v x - l x / (4 * d x)| ^ 3) μcell ∧
        ∫ x, |v x - l x / (4 * d x)| ^ 3 ∂μcell ≤ C := by
  obtain ⟨C, hC, hc⟩ := unit_family_residual L
  obtain ⟨H, hH, hh⟩ := density_hessian L
  let J := 1 + T / m + 9 * (3 * ((H * (M + K)) ^ 6 / (2 * m) ^ 6)) + K ^ 2 / (2 * m) ^ 2
  refine ⟨C * ((1 + e₀ ^ 2) * J) ^ 3, ?_⟩
  intro ι _ v κ ε φ d l hv hE he hb hl l2 hK hd hr hT
  have dm : AEStronglyMeasurable d μcell := hl.1.aestronglyMeasurable
  have db : ∀ᵐ x ∂μcell, ‖d x‖ ≤ M := hr.mono fun x hx => by
    rw [Real.norm_of_nonneg (hm.le.trans hx.1)]
    exact hx.2
  have d2 : MemLp d 2 μcell := MemLp.of_bound dm M db
  have dM : lpNorm d 2 μcell ≤ M := by
    have h := eLpNorm_le_of_ae_bound (p := 2) dm db
    rw [measure_univ, ENNReal.one_rpow, one_mul, ← ofReal_lpNorm d2] at h
    obtain ⟨x, hx⟩ := hr.exists
    exact (ENNReal.ofReal_le_ofReal_iff (hm.le.trans (hx.1.trans hx.2))).mp h
  obtain ⟨D, Q, hD, hQ, w₁, w₂, tr⟩ := hh hl d2 l2
  choose hu hΨ hL using fun c => normalized_orbital hv (he c) (hb c) d2 (fun i => (hD i).1) hQ w₁ w₂ tr
    hm hr
  have hs := div_density dm hm hr l2
  have hρ (i) := div_density dm hm hr (hD i).1
  have hone := inv_sqrt_scale hm hd hr
  have hJ := family_majorant (w := fun c => (1 + |ε c|) ^ 3) (fun c => by positivity) hm
    (fun c => (he c).1.1.1) (hone.mono fun x hx => hx.2) hT (fun i => (hD i).1)
    (fun i => (hD i).2.trans (mul_le_mul_of_nonneg_left (add_le_add dM hK) hH.le)) (fun i => (hρ i).2) l2 hK hs.2
  have h4 (x) : l x / (4 * d x) = l x / (2 * d x) / 2 := by
    rw [div_div]
    ring_nf
  have := hc hv hs.1 (fun i => (hρ i).1) hE hu hΨ (hone.mono fun x hx => hx.1)
    (fun c => (hL c).mono fun x hx => ?_) hJ
  · simpa only [h4] using this
  · simpa only [h4] using hx

end ThermalCrystals.Ground
