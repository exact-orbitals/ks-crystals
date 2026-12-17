import ThermalCrystals.NearbyMagneticTruncation

/-! Bounded weak derivatives and Lipschitz bounds along a physical direction.

For `f ∈ H¹` of the cell and a physical Cartesian direction `i`, an essential bound `Γ` on the
weak derivative `covGrad L 0 hf i` is equivalent to the bound `Γ |t|` on every increment of `f`
along that direction. Both implications use the convergence in `L²` of the difference
quotients, which is a computation on Fourier coefficients. -/

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Ground
open ThermalCrystals.Quotient GridMinimizer

/-- Translation by `t` along the physical Cartesian direction `i`, in reduced coordinates. -/
def physStep (L : Lattice) (i : Fin 3) (t : ℝ) : Cell :=
  fun j => ((L.A⁻¹ j i * t : ℝ) : UnitAddCircle)

theorem physStep_zero (L : Lattice) (i : Fin 3) : physStep L i 0 = 0 := by
  funext j
  simp [physStep]

theorem physStep_add (L : Lattice) (i : Fin 3) (a b : ℝ) :
    physStep L i (a + b) = physStep L i a + physStep L i b := by
  funext j
  simp [physStep, mul_add]

private def stepPhase (b t : ℝ) : ℂ := exp (I * ((b*t : ℝ) : ℂ))

private def stepSymbol (b t : ℝ) : ℂ := (t : ℂ)⁻¹ * (stepPhase b t - 1)

private lemma stepSymbol_bound (b t : ℝ) : ‖stepSymbol b t‖ ≤ ‖b‖ := by
  by_cases ht : t = 0
  · simp [stepSymbol, ht]
  rw [stepSymbol, stepPhase, norm_mul, norm_inv, Complex.norm_real]
  calc
    _ ≤ ‖t‖⁻¹ * ‖b*t‖ :=
      mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (by positivity)
    _ = _ := by rw [norm_mul]; field_simp [norm_ne_zero_iff.mpr ht]

private lemma stepSymbol_limit (b : ℝ) :
    Tendsto (stepSymbol b) (𝓝[≠] 0) (𝓝 (I*(b:ℂ))) := by
  let z : ℂ := I * (b : ℂ)
  have hd : HasDerivAt (fun t : ℝ => Complex.exp (t • z)) z 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const z).cexp
  change Tendsto (fun t => stepSymbol b t) _ _
  simpa [slope_def_module, stepSymbol, stepPhase, z, Complex.real_smul, mul_comm, mul_left_comm,
    mul_assoc] using
    (show Tendsto (fun t => slope (fun t : ℝ => Complex.exp (t • z)) 0 t) _ _ from
      hd.tendsto_slope)

private lemma mFourier_physStep (L : Lattice) (i : Fin 3) (t : ℝ) (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourier n (physStep L i t) = stepPhase (L.momentum 0 n i) t := by
  change (∏ j, fourier (n j) ((L.A⁻¹ j i * t : ℝ) : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply]
  rw [← Complex.exp_sum, stepPhase]
  congr 1
  simp only [Lattice.momentum, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.zero_apply, add_zero, Fin.sum_univ_three]
  push_cast
  ring

/-- Forward difference quotient along the physical Cartesian direction `i`. -/
private def dq0 (L : Lattice) (w : Cell → ℂ) (i : Fin 3) (t : ℝ) : Cell → ℂ :=
  (t:ℂ)⁻¹ • (cellTranslate (physStep L i t) w - w)

private lemma dq0_mem (L : Lattice) {w : Cell → ℂ} (hw : MemLp w 2 μcell) (i : Fin 3) (t : ℝ) :
    MemLp (dq0 L w i t) 2 μcell :=
  ((cellTranslate_memLp hw _).sub hw).const_smul _

private lemma dq0_coeff (L : Lattice) {w : Cell → ℂ} (hw : MemLp w 2 μcell) (i : Fin 3)
    (t : ℝ) (n : Fin 3 → ℤ) :
    coeff (dq0 L w i t) n = stepSymbol (L.momentum 0 n i) t * coeff w n := by
  rw [dq0, coeff_smul ((cellTranslate_memLp hw _).sub hw),
    coeff_sub_l2 (cellTranslate_memLp hw _) hw, coeff_cellTranslate, mFourier_physStep,
    stepSymbol]
  ring

private lemma dq0_apply (L : Lattice) (w : Cell → ℂ) (i : Fin 3) (t : ℝ) (x : Cell) :
    dq0 L w i t x = (t:ℂ)⁻¹ * (w (physStep L i t + x) - w x) := by
  simp [dq0, cellTranslate]

/-- The difference quotients of an `H¹` function converge in `L²` to its weak derivative. -/
private lemma dq0_tendsto (L : Lattice) {w : Cell → ℂ} (hw : MemH1 w) (i : Fin 3) :
    Tendsto (fun t => eLpNorm (dq0 L w i t - (covGrad L 0 hw i : Cell → ℂ)) 2 μcell)
      (𝓝[≠] 0) (𝓝 0) := by
  let d := covGrad L 0 hw i
  let b := fun n => L.momentum 0 n i
  let err := fun t : ℝ => dq0 L w i t - (d : Cell → ℂ)
  have he (t : ℝ) : MemLp (err t) 2 μcell := (dq0_mem L hw.1 i t).sub (Lp.memLp d)
  have hec (t : ℝ) (n : Fin 3 → ℤ) :
      coeff (err t) n = (stepSymbol (b n) t - I*(b n : ℂ))*coeff w n := by
    rw [show err t = _ - (d : Cell → ℂ) from rfl,
      coeff_sub_l2 (dq0_mem L hw.1 i t) (Lp.memLp d), dq0_coeff L hw.1,
      show coeff (d:Cell → ℂ) n = _ from coeff_covGrad L 0 hw i n]
    dsimp only [b]
    ring
  have htime : Tendsto (fun t => ∫ x, ‖err t x‖^2 ∂μcell) (𝓝[≠] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≠] (0:ℝ))
      (f := fun t n => ‖coeff (err t) n‖^2) (g := fun _ : Fin 3 → ℤ => (0:ℝ))
      ((parseval (Lp.memLp d)).summable.mul_left 4)
    have hz (n : Fin 3 → ℤ) : Tendsto (fun t => ‖coeff (err t) n‖^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [hec, sub_self, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
        ((((stepSymbol_limit (b n)).sub_const (I*(b n : ℂ))).mul_const (coeff w n)).norm.pow 2)
    have hb (t : ℝ) (n : Fin 3 → ℤ) :
        ‖‖coeff (err t) n‖^2‖ ≤ 4 * ‖coeff (d:Cell → ℂ) n‖^2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hec,
        show coeff (d:Cell → ℂ) n = _ from coeff_covGrad L 0 hw i n, norm_mul, mul_pow,
        norm_mul (I * _), mul_pow]
      have hz' : ‖stepSymbol (b n) t-I*(b n : ℂ)‖ ≤ 2*‖I*(b n : ℂ)‖ := by
        apply (norm_sub_le _ _).trans
        simpa only [norm_mul, norm_I, one_mul, Complex.norm_real, two_mul,
          add_le_add_iff_right] using stepSymbol_bound (b n) t
      have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz' 2)
        (sq_nonneg ‖coeff w n‖)
      dsimp only [b] at hh
      nlinarith only [hh]
    simpa only [← (parseval (he _)).tsum_eq, tsum_zero] using h hz (.of_forall hb)
  have hn := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_sqrt.continuousAt.tendsto.comp htime)
  simpa only [Real.sqrt_zero, ENNReal.ofReal_zero] using hn.congr (fun t => by
    change ENNReal.ofReal (Real.sqrt _) = eLpNorm (err t) 2 μcell
    rw [← ofReal_lpNorm (he t), lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
      (he t).aestronglyMeasurable, Real.sqrt_eq_rpow]
    norm_num)

/-- A Lipschitz bound along a physical direction bounds the weak derivative in that
direction. -/
theorem gradient_le_of_translation (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f) (i : Fin 3)
    {Γ : ℝ} (hb : ∀ t : ℝ, ∀ᵐ x ∂μcell, ‖f (physStep L i t + x) - f x‖ ≤ Γ * |t|) :
    ∀ᵐ x ∂μcell, ‖covGrad L 0 hf i x‖ ≤ Γ := by
  have hmeas : TendstoInMeasure μcell (dq0 L f i) (𝓝[≠] 0) (covGrad L 0 hf i) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (dq0_tendsto L hf i)
  obtain ⟨s, hs, hd⟩ := hmeas.exists_seq_tendsto_ae'
  have hne : ∀ᶠ n in atTop, s n ≠ 0 := hs.eventually self_mem_nhdsWithin
  have hbn : ∀ᵐ x ∂μcell, ∀ n, ‖f (physStep L i (s n) + x) - f x‖ ≤ Γ * |s n| :=
    ae_all_iff.2 fun n => hb (s n)
  filter_upwards [hd, hbn] with x hx hbx
  refine le_of_tendsto hx.norm ?_
  filter_upwards [hne] with n hn
  rw [dq0_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact (inv_mul_le_iff₀ (abs_pos.mpr hn)).mpr (by rw [mul_comm]; exact hbx n)

/-- An essential bound on the weak derivative in a physical direction gives a Lipschitz bound
along that direction: the increment over `t` is a sum of `N` increments over `t / N`, each of
which is the derivative up to an error that is small in `L²`. -/
theorem translation_le_of_gradient (L : Lattice) {f : Cell → ℂ} (hf : MemH1 f) (i : Fin 3)
    {Γ : ℝ} (hΓ : ∀ᵐ x ∂μcell, ‖covGrad L 0 hf i x‖ ≤ Γ) (t : ℝ) :
    ∀ᵐ x ∂μcell, ‖f (physStep L i t + x) - f x‖ ≤ Γ * |t| := by
  by_cases ht : t = 0
  · subst ht
    exact .of_forall fun x => by simp [physStep_zero]
  let D : Cell → ℂ := covGrad L 0 hf i
  have hDm : AEStronglyMeasurable D μcell :=
    (Lp.memLp (covGrad L 0 hf i)).aestronglyMeasurable
  -- the remainder of one step of size `h`
  let E (h : ℝ) : Cell → ℂ := fun x => f (physStep L i h + x) - f x - (h : ℂ) * D x
  have hEeq (h : ℝ) (hh : h ≠ 0) : E h = (h : ℂ) • (dq0 L f i h - D) := by
    funext x
    have hc : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
    simp only [E, Pi.smul_apply, Pi.sub_apply, dq0_apply, smul_eq_mul]
    field_simp
  have hEm (h : ℝ) : AEStronglyMeasurable (E h) μcell :=
    ((cellTranslate_memLp hf.1 (physStep L i h)).aestronglyMeasurable.sub
      hf.1.aestronglyMeasurable).sub (hDm.const_mul _)
  have htel (h : ℝ) (N : ℕ) (x : Cell) :
      f (physStep L i (N * h) + x) - f x
          - (h : ℂ) * ∑ m ∈ Finset.range N, D (physStep L i (m * h) + x)
        = ∑ m ∈ Finset.range N, E h (physStep L i (m * h) + x) := by
    induction N with
    | zero => simp [physStep_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have hs : physStep L i ((N+1 : ℕ) * h) + x =
          physStep L i h + (physStep L i (N * h) + x) := by
        rw [← add_assoc, ← physStep_add]
        congr 2
        push_cast
        ring
      rw [hs]
      simp only [E]
      ring
  let h (N : ℕ) : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh0 (N : ℕ) : h N ≠ 0 := div_ne_zero ht (by positivity)
  have hNh (N : ℕ) : ((N + 1 : ℕ) : ℝ) * h N = t := by
    simp only [h]
    field_simp
  let R (N : ℕ) : Cell → ℂ :=
    ∑ m ∈ Finset.range (N+1), fun x => E (h N) (physStep L i (m * h N) + x)
  have hR (N : ℕ) : eLpNorm (R N) 2 μcell ≤
      ENNReal.ofReal |t| * eLpNorm (dq0 L f i (h N) - D) 2 μcell := by
    refine (eLpNorm_sum_le (by norm_num)).trans (le_of_eq ?_)
    have hterm (m : ℕ) : eLpNorm (fun x => E (h N) (physStep L i (m * h N) + x)) 2 μcell
        = ENNReal.ofReal |h N| * eLpNorm (dq0 L f i (h N) - D) 2 μcell := by
      have h1 := eLpNorm_comp_measurePreserving (p := 2) (hEm (h N))
        (cell_add_preserving (physStep L i (m * h N)))
      rw [show (fun x => E (h N) (physStep L i (m * h N) + x)) =
          E (h N) ∘ (fun x => physStep L i (m * h N) + x) from rfl, h1, hEeq (h N) (hh0 N),
        eLpNorm_const_smul]
      congr 1
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    rw [Finset.sum_congr rfl fun m _ => hterm m, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← mul_assoc]
    congr 1
    calc ((N + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal |h N|
        = ENNReal.ofReal ((N + 1 : ℕ) : ℝ) * ENNReal.ofReal |h N| := by
          rw [ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal (((N + 1 : ℕ) : ℝ) * |h N|) :=
          (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
      _ = ENNReal.ofReal |t| := by
          congr 1
          rw [show |t| = |((N + 1 : ℕ) : ℝ) * h N| by rw [hNh N], abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (N + 1) : (0:ℝ) ≤ ((N + 1 : ℕ) : ℝ))]
  have hlim : Tendsto (fun N => eLpNorm (R N) 2 μcell) atTop (𝓝 0) := by
    have hh : Tendsto h atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨(tendsto_const_div_atTop_nhds_zero_nat t).comp
        (tendsto_add_atTop_nat 1), .of_forall hh0⟩
    have h1 := (dq0_tendsto L hf i).comp hh
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal |t|) h1
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) hR
  have hmeas : TendstoInMeasure μcell R atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    simpa only [sub_zero] using hlim
  obtain ⟨ns, -, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hDall : ∀ᵐ x ∂μcell, ∀ N m : ℕ, ‖D (physStep L i (m * h N) + x)‖ ≤ Γ :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun m =>
      (cell_add_preserving (physStep L i (m * h N))).quasiMeasurePreserving.ae hΓ
  filter_upwards [hae, hDall] with x hx hD
  have hbound (N : ℕ) : ‖f (physStep L i t + x) - f x‖ ≤ Γ * |t| + ‖R N x‖ := by
    have h1 := htel (h N) (N+1) x
    rw [hNh N] at h1
    have h2 : R N x = ∑ m ∈ Finset.range (N+1), E (h N) (physStep L i (m * h N) + x) := by
      simp only [R, Finset.sum_apply]
    have h3 : f (physStep L i t + x) - f x =
        (h N : ℂ) * ∑ m ∈ Finset.range (N+1), D (physStep L i (m * h N) + x) + R N x := by
      rw [h2, ← h1]
      ring
    rw [h3]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |h N| * ‖∑ m ∈ Finset.range (N+1), D (physStep L i (m * h N) + x)‖
        ≤ |h N| * ∑ m ∈ Finset.range (N+1), ‖D (physStep L i (m * h N) + x)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ ≤ |h N| * ∑ _m ∈ Finset.range (N+1), Γ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hD N m) (abs_nonneg _)
      _ = Γ * |t| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show |t| = |((N + 1 : ℕ) : ℝ) * h N| by rw [hNh N], abs_mul,
            abs_of_nonneg (Nat.cast_nonneg (N + 1) : (0:ℝ) ≤ ((N + 1 : ℕ) : ℝ))]
          ring
  have hx' : Tendsto (fun k => ‖R (ns k) x‖) atTop (𝓝 0) := by simpa using hx.norm
  have hx0 : Tendsto (fun k => Γ * |t| + ‖R (ns k) x‖) atTop (𝓝 (Γ * |t|)) := by
    simpa using hx'.const_add (Γ * |t|)
  exact ge_of_tendsto' hx0 fun k => hbound (ns k)

end ThermalCrystals.Ground
