import ThermalCrystals.QuotientCovProducts
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A scalar C¹ chain rule for bounded real Fourier H¹ functions on the cell. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Polynomial
namespace ThermalCrystals.BottomLower
open ThermalCrystals.Quotient

private lemma primitive (p : ℝ[X]) : ∃ q : ℝ[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by rw [Polynomial.derivative_add,ha,hb]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n+1) (a/(n+1)),?_⟩
    rw [Polynomial.derivative_monomial_succ]
    congr 1
    field_simp

private lemma approx_C1 {a b : ℝ} (hab : a ≤ b) {F F' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt F (F' x) (Icc a b) x)
    (hc : ContinuousOn F' (Icc a b)) {e : ℝ} (he : 0 < e) :
    ∃ p : ℝ[X], ∀ x ∈ Icc a b, |p.eval x - F x| ≤ e * (b-a) ∧
      |p.derivative.eval x - F' x| ≤ e := by
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn a b F' hc e he
  obtain ⟨q,hq⟩ := primitive p
  let r := q + Polynomial.C (F a - q.eval a)
  have hr : r.derivative = p := by simp [r,hq]
  have hbase : r.eval a = F a := by simp [r]
  have hder (x) (hx : x ∈ Icc a b) : HasDerivWithinAt (fun t => r.eval t - F t)
      (p.eval x - F' x) (Icc a b) x := by
    rw [←hr]
    exact (r.hasDerivAt x).hasDerivWithinAt.sub (hd x hx)
  refine ⟨r,fun x hx => ⟨?_,by simpa [hr] using (hp x hx).le⟩⟩
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder (fun t ht => (hp t ht).le) (left_mem_Icc.mpr hab) hx
  simp only [hbase,sub_self,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) he.le)

private abbrev val (p : ℝ[X]) (f : Cell → ℝ) (x : Cell) : ℂ := Complex.ofReal (p.eval (f x))
private abbrev mode (L : Lattice) (n : Fin 3 → ℤ) (i : Fin 3) := Complex.I * (L.momentum 0 n i : ℂ)

private lemma mode_add (L : Lattice) (i : Fin 3) (n k : Fin 3 → ℤ) :
    mode L n i = mode L k i + mode L (n-k) i := by
  have h : (fun j : Fin 3 => (n j : ℝ)) =
      (fun j => (k j : ℝ)) + (fun j => ((n-k) j : ℝ)) := by ext; simp
  unfold mode Lattice.momentum
  simp only [Pi.zero_apply,add_zero]
  conv_lhs => rw [h,Matrix.mulVec_add,smul_add]
  simp [mul_add]

private lemma polyBound {a b : ℝ} {f : Cell → ℝ} (hf : AEStronglyMeasurable f μcell)
    (hr : ∀ᵐ x ∂μcell, f x ∈ Icc a b) (p : ℝ[X]) : MemLp (val p f) ∞ μcell := by
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp p.continuous).continuousOn
  refine MemLp.of_bound ((Complex.continuous_ofReal.comp p.continuous).comp_aestronglyMeasurable hf) M ?_
  filter_upwards [hr] with x hx
  change ‖Complex.ofReal (p.eval (f x))‖ ≤ M
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hM ⟨f x,hx,rfl⟩

private lemma coeff_const (z : ℂ) (n : Fin 3 → ℤ) :
    coeff (fun _ => z) n = if n = 0 then z else 0 := by
  have he : (fun _ : Cell => z) = z • (fun x => UnitAddTorus.mFourier (0 : Fin 3 → ℤ) x) := by
    funext x
    simp [UnitAddTorus.mFourier_zero]
  rw [he,coeff_smul (memH1_mFourier 0).1,coeff_mFourier]
  split_ifs <;> simp

private lemma polyLaw {a b : ℝ} {f : Cell → ℝ} (hf : MemH1 (fun x => (f x : ℂ)))
    (hm : AEStronglyMeasurable f μcell) (hr : ∀ᵐ x ∂μcell, f x ∈ Icc a b)
    (L : Lattice) (i : Fin 3) (p : ℝ[X]) (n : Fin 3 → ℤ) :
    coeff (fun x => val p.derivative f x * covGrad L 0 hf i x) n = mode L n i * coeff (val p f) n := by
  let d := covGrad L 0 hf i
  let law (q : ℝ[X]) := ∀ m : Fin 3 → ℤ,
    coeff (fun x => val q.derivative f x * d x) m = mode L m i * coeff (val q f) m
  have hB := polyBound hm hr
  have hv (q : ℝ[X]) : MemLp (val q f) 2 μcell := (hB q).mono_exponent le_top
  have hd (q : ℝ[X]) : MemLp (fun x => val q.derivative f x * d x) 2 μcell :=
    (hB q.derivative).fun_mul (r := 2) (Lp.memLp d)
  have hX : law Polynomial.X := by
    intro m
    change coeff (fun x => val Polynomial.X.derivative f x * d x) m = _ * coeff (fun x => val Polynomial.X f x) m
    simpa only [val,Polynomial.derivative_X,Polynomial.eval_one,Polynomial.eval_X,
      Complex.ofReal_one,one_mul] using (coeff_covGrad L 0 hf i m)
  have hmul (p q : ℝ[X]) (hp : law p) (hq : law q) : law (p*q) := by
    intro m
    have h := coeff_mul_rule_L1 (hv p) (hv q) (hd p) (hd q) hp hq
      (c := fun k => mode L k i) (mode_add L i) m
    convert h using 2
    · funext x
      simp only [val,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
        Complex.ofReal_add,Complex.ofReal_mul]
      ring
    · apply coeff_congr_ae
      filter_upwards with x
      simp only [val,Polynomial.eval_mul,Complex.ofReal_mul]
  suffices H : law p from H n
  induction p using Polynomial.induction_on with
  | C z =>
    intro m
    change coeff (fun x => val (Polynomial.C z).derivative f x * d x) m = _ * coeff (fun x => val (Polynomial.C z) f x) m
    simp only [val,Polynomial.derivative_C,Polynomial.eval_zero,Polynomial.eval_C,Complex.ofReal_zero,zero_mul]
    rw [coeff_const,coeff_const]
    split_ifs with h
    · subst m; simp [mode,Lattice.momentum,Matrix.mulVec,dotProduct]
    · simp
  | add p q hp hq =>
    intro m
    have h1 : (fun x => val (p+q).derivative f x * d x) =
        ((fun x => val p.derivative f x * d x) + (fun x => val q.derivative f x * d x)) := by
      funext x; simp [val,add_mul]
    have h2 : val (p+q) f = val p f + val q f := by funext x; simp [val]
    rw [h1,h2,coeff_add (hd _) (hd _),coeff_add (hv _) (hv _),hp,hq,mul_add]
  | monomial n z ih =>
    simpa only [pow_succ,mul_assoc] using hmul _ Polynomial.X ih hX

private lemma coeff_limit {a b : ℝ} {f : Cell → ℝ} (hm : AEStronglyMeasurable f μcell)
    (hr : ∀ᵐ x ∂μcell, f x ∈ Icc a b) (p : ℕ → ℝ[X]) (F : ℝ → ℝ) (M : ℝ)
    (hb : ∀ k t, t ∈ Icc a b → |(p k).eval t| ≤ M)
    (ht : ∀ t ∈ Icc a b, Tendsto (fun k => (p k).eval t) atTop (𝓝 (F t)))
    {v : Cell → ℂ} (hv : MemLp v 2 μcell) (n : Fin 3 → ℤ) :
    Tendsto (fun k => coeff (fun x => val (p k) f x * v x) n) atTop
      (𝓝 (coeff (fun x => (F (f x) : ℂ) * v x) n)) := by
  unfold coeff
  apply tendsto_integral_of_dominated_convergence (fun x => M * ‖v x‖)
  · intro k
    exact (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable.mul
      (((Complex.continuous_ofReal.comp (p k).continuous).comp_aestronglyMeasurable hm).mul hv.aestronglyMeasurable)
  · exact (hv.integrable (by norm_num)).norm.const_mul _
  · intro k
    filter_upwards [hr] with x hx
    simp only [norm_mul,norm_mFourier_apply,one_mul,val,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb k (f x) hx) (norm_nonneg _)
  · filter_upwards [hr] with x hx
    exact tendsto_const_nhds.mul (((Complex.continuous_ofReal.tendsto _).comp (ht _ hx)).mul tendsto_const_nhds)

/-- Functional calculus on a compact real interval, for the physical weak
Fourier gradient of the actual normalized cell. Endpoint derivatives need
only hold within that interval. -/
theorem covGrad_compact_chain (L : Lattice) {a b : ℝ} (hab : a ≤ b) {f : Cell → ℝ}
    (hf : MemH1 (fun x => (f x : ℂ))) (hr : ∀ᵐ x ∂μcell, f x ∈ Icc a b)
    (F F' : ℝ → ℝ) (hFm : Measurable F) (hDm : Measurable F')
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t) (hc : ContinuousOn F' (Icc a b)) :
    ∃ h : MemH1 (fun x => (F (f x) : ℂ)), ∀ i, (covGrad L 0 h i : Cell → ℂ) =ᵐ[μcell]
      fun x => (F' (f x) : ℂ) * covGrad L 0 hf i x := by
  have hfm : AEStronglyMeasurable f μcell :=
    Complex.continuous_re.comp_aestronglyMeasurable hf.1.aestronglyMeasurable
  let e (k : ℕ) : ℝ := 1/(k+1)
  have he (k) : 0 < e k := by dsimp [e]; positivity
  have he1 (k) : e k ≤ 1 := by
    dsimp [e]
    apply (div_le_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun k => approx_C1 hab hd hc (he k)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (show ContinuousOn F (Icc a b) from fun t ht => (hd t ht).continuousWithinAt))
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image (continuous_abs.comp_continuousOn hc)
  have hmG (G : ℝ → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ t ∈ Icc a b, |G t| ≤ M) :
      MemLp (fun x => (G (f x) : ℂ)) ∞ μcell := by
    refine MemLp.of_bound ((Complex.continuous_ofReal.measurable.comp hG).comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable M ?_
    filter_upwards [hr] with x hx
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hM _ hx
  have hF := hmG F hFm B (fun t ht => hB ⟨t,ht,rfl⟩)
  have hD' := hmG F' hDm D (fun t ht => hD ⟨t,ht,rfl⟩)
  have bp (k) (t) (ht : t ∈ Icc a b) : |(p k).eval t| ≤ (b-a)+B := by
    have h := abs_sub_abs_le_abs_sub ((p k).eval t) (F t)
    have hb : |F t| ≤ B := hB ⟨t,ht,rfl⟩
    linarith [(hp k t ht).1,mul_le_mul_of_nonneg_right (he1 k) (sub_nonneg.mpr hab)]
  have bd (k) (t) (ht : t ∈ Icc a b) : |(p k).derivative.eval t| ≤ 1+D := by
    have hb : |F' t| ≤ D := hD ⟨t,ht,rfl⟩
    linarith [abs_sub_abs_le_abs_sub ((p k).derivative.eval t) (F' t),(hp k t ht).2,he1 k]
  have tp (t) (ht : t ∈ Icc a b) : Tendsto (fun k => (p k).eval t) atTop (𝓝 (F t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun k => (hp k t ht).1)
    simpa using het.mul_const (b-a)
  have td (t) (ht : t ∈ Icc a b) : Tendsto (fun k => (p k).derivative.eval t) atTop (𝓝 (F' t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hp k t ht).2) het
  let d (i : Fin 3) (x : Cell) := (F' (f x) : ℂ) * covGrad L 0 hf i x
  have m (i) : MemLp (d i) 2 μcell := hD'.fun_mul (r := 2) (Lp.memLp _)
  let Dp (i : Fin 3) := (m i).toLp (d i)
  have H (i n) : coeff (Dp i) n = mode L n i * coeff (fun x => (F (f x):ℂ)) n := by
    rw [coeff_congr_ae (show (Dp i : Cell → ℂ) =ᵐ[μcell] d i from (m i).coeFn_toLp)]
    have hpL := coeff_limit hfm hr p F _ bp tp (v := fun _ => 1) (memLp_const (1:ℂ)) n
    simp only [mul_one] at hpL
    have hdL := coeff_limit hfm hr (fun k => (p k).derivative) F' _ bd td (Lp.memLp (covGrad L 0 hf i)) n
    have hseq := (tendsto_const_nhds (x := mode L n i)).mul hpL
    exact tendsto_nhds_unique hdL (hseq.congr (fun k => (polyLaw hf hfm hr L i (p k) n).symm))
  let h := memH1_of_gradient_coeff L (hF.mono_exponent (p := 2) le_top) Dp H
  refine ⟨h,fun i => ?_⟩
  rw [covGrad_eq_of_coeff L 0 h i (Dp i) (H i)]
  exact (m i).coeFn_toLp

/-- Shifted real powers, including negative and fractional powers, act on
bounded nonnegative Fourier H¹ functions with the true physical derivative. -/
theorem shifted_power_chain (L : Lattice) {g : Cell → ℝ} (hg : MemH1 (fun x => (g x:ℂ)))
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hr : ∀ᵐ x ∂μcell, g x ∈ Icc 0 M) (s : ℝ) :
    ∃ h : MemH1 (fun x => (((g x+δ)^s : ℝ) : ℂ)),
      MemLp (fun x => (g x+δ)^s) ∞ μcell ∧
      ∀ i, (covGrad L 0 h i : Cell → ℂ) =ᵐ[μcell] fun x =>
        ((s*(g x+δ)^(s-1) : ℝ):ℂ) * covGrad L 0 hg i x := by
  let F (t : ℝ) := (t+δ)^s
  let D (t : ℝ) := s*(t+δ)^(s-1)
  have hpos (t) (ht : t ∈ Icc 0 M) : 0 < t+δ := add_pos_of_nonneg_of_pos ht.1 hδ
  have hder (t) (ht : t ∈ Icc 0 M) : HasDerivWithinAt F (D t) (Icc 0 M) t := by
    have h := (Real.hasDerivAt_rpow_const (p := s) (.inl (hpos t ht).ne')).comp t ((hasDerivAt_id t).add_const δ)
    simpa only [F,D,mul_one,Function.comp_def,id_eq] using h.hasDerivWithinAt
  have hc : ContinuousOn D (Icc 0 M) := fun t ht => (continuousAt_const.mul
    ((continuousAt_id.add_const δ).rpow_const (.inl (hpos t ht).ne'))).continuousWithinAt
  have hFm : Measurable F := by dsimp [F]; fun_prop
  have hDm : Measurable D := by dsimp [D]; fun_prop
  obtain ⟨h,hd⟩ := covGrad_compact_chain L hM hg hr F D hFm hDm hder hc
  refine ⟨h,?_,hd⟩
  have hm : AEStronglyMeasurable g μcell :=
    Complex.continuous_re.comp_aestronglyMeasurable hg.1.aestronglyMeasurable
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image
    (continuous_abs.comp_continuousOn (show ContinuousOn F (Icc 0 M) from fun t ht => (hder t ht).continuousWithinAt))
  refine MemLp.of_bound (hFm.comp_aemeasurable hm.aemeasurable).aestronglyMeasurable B ?_
  filter_upwards [hr] with x hx
  exact hB ⟨g x,hx,rfl⟩

end ThermalCrystals.BottomLower
