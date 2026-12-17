import ThermalCrystals.Ground.TwoHoleLeafStatements
import ThermalCrystals.Ground.DyadicAssembly
import ThermalCrystals.Ground.DyadicAssemblyLogNorm
import ThermalCrystals.Ground.LogShellRadialNorm

/-! # Shell rates: quantitative dyadic assembly

`quant_dyadic_assembly` sums window rates `γ > 1/2` of a radial log tower, plus a constant, over
dyadic shells. The result is a local Sobolev jet on `ball 0 R` whose `H^p` jet norm is bounded, with a
constant chosen before the Hilbert space.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal Topology

universe u

namespace ThermalCrystals.Ground

namespace ShellRates
open DyadicAssembly

private theorem window_eq {R : ℝ} (hR : 0 < R) (m : ℕ) :
    dyadicLogInterval R m = Icc (Real.log (dyadicShellRadius R m) - Real.log 2)
      (Real.log (dyadicShellRadius R m)) := by
  rw [dyadicLogInterval, dyadicShellRadius_succ,
    Real.log_div (dyadicShellRadius_pos hR m).ne' two_ne_zero]

private theorem radius_le {R : ℝ} (hR : 0 < R) (m : ℕ) : dyadicShellRadius R m ≤ 2 * R := by
  unfold dyadicShellRadius
  have : (1/2:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

private theorem log_rate {H : Type*} [NormedAddCommGroup H] {R γ K : ℝ} (hR : 0 < R)
    {v : ℝ → H}
    (hv : ∀ t : ℝ, 0 < t → t ≤ 2 * R →
        MemLp v 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t))) ∧
        ∫ s in Icc (Real.log t - Real.log 2) (Real.log t), ‖v s‖ ^ 2 ≤ (K * t ^ γ) ^ 2)
    (m : ℕ) :
    MemLp v 2 (volume.restrict (dyadicLogInterval R m)) ∧
    ∫⁻ s in dyadicLogInterval R m, ‖v s‖ₑ^2 ≤
      ENNReal.ofReal (K^2 * (dyadicShellRadius R m)^(2*γ)) := by
  have ht := dyadicShellRadius_pos hR m
  obtain ⟨hm, hi⟩ := hv _ ht (radius_le hR m)
  rw [window_eq hR m]
  refine ⟨hm, ?_⟩
  have hint := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
  have eq : (∫⁻ s in Icc (Real.log (dyadicShellRadius R m) - Real.log 2)
      (Real.log (dyadicShellRadius R m)), ‖v s‖ₑ^2) =
      ENNReal.ofReal (∫ s in Icc (Real.log (dyadicShellRadius R m) - Real.log 2)
      (Real.log (dyadicShellRadius R m)), ‖v s‖^2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)]
    congr 1
    funext s
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  refine hi.trans_eq ?_
  have : ((dyadicShellRadius R m) ^ γ) ^ 2 = (dyadicShellRadius R m) ^ (2 * γ) := by
    rw [mul_comm 2 γ, Real.rpow_mul ht.le, Real.rpow_two]
  rw [mul_pow, this]

private theorem tower {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n p : ℕ}
    (hn : 0 < n) {R γ K : ℝ} (hR : 0 < R) {u : ℕ → ℝ → H}
    (hw : ∀ j < p, HasLogShellDerivativeOn (Iio (Real.log (2 * R))) (u j) (u (j + 1)))
    (hr : ∀ j ≤ p, ∀ t : ℝ, 0 < t → t ≤ 2 * R →
        MemLp (u j) 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t))) ∧
        ∫ s in Icc (Real.log t - Real.log 2) (Real.log t), ‖u j s‖ ^ 2 ≤ (K * t ^ γ) ^ 2) :
    EulerTower n p R γ u :=
  ⟨fun j hj => shellBound_of_unweighted_log_rate hn hR
      (fun m => (log_rate hR (hr j hj) m).1.aestronglyMeasurable) (sq_nonneg K)
      (fun m => (log_rate hR (hr j hj) m).2),
    fun j hj => (hw j hj).mono (Iio_subset_Iio (Real.log_le_log hR (by linarith)))⟩

private theorem integral_fderiv_zero {n : ℕ} (φ : Space n → ℝ) (hd : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : Space n) : ∫ x, fderiv ℝ φ x v = 0 := by
  have cont : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hd.continuous_fderiv (by simp))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := φ)
    (g := fun _ => (1:ℝ)) (v := v)
    (by simpa using cont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simp) (by simpa using hd.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => hd.differentiable (by simp) x) (fun x _ => differentiableAt_const _)
  simpa using h

private theorem add_const_jet {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {n p : ℕ}
    {R : ℝ} {J : List (Fin n) → Space n → H} (hJ : IsHilbertSobolevJetOn (ball 0 R) p J)
    (g₀ : H) :
    IsHilbertSobolevJetOn (ball 0 R) p (fun w x => (if w = [] then g₀ else 0) + J w x) := by
  have : IsFiniteMeasure (volume.restrict (ball (0:Space n) R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  refine ⟨fun w hw => (memLp_const _).add (hJ.memLp w hw), ?_⟩
  intro w hw φ hd hc hs v
  have cont : Continuous (fun x => fderiv ℝ φ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hd.continuous_fderiv (by simp))
  have i1 : Integrable (fun x => fderiv ℝ φ x v • (if w = [] then g₀ else 0)) :=
    (cont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)).smul_const _
  have i2 : Integrable (fun x => fderiv ℝ φ x v • J w x) :=
    DyadicAssembly.integrable_test_smul measurableSet_ball (hJ.memLp w hw.le) cont (hc.fderiv_apply ℝ v)
      ((tsupport_fderiv_apply_subset ℝ _).trans hs)
  simp only [smul_add]
  rw [integral_add i1 i2, integral_smul_const, integral_fderiv_zero φ hd hc v, zero_smul,
    zero_add, hJ.weak w hw φ hd hc hs v]
  simp

private theorem phys_rate {H : Type*} [NormedAddCommGroup H] {n : ℕ} (hn : 0 < n)
    {R γ M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M) {v : ℝ → H}
    (hv : ∀ m, AEStronglyMeasurable v (volume.restrict (dyadicLogInterval R m)))
    (bound : ∀ m, ∫⁻ s in dyadicLogInterval R m, ‖v s‖ₑ^2 ≤
      ENNReal.ofReal (M*(dyadicShellRadius R m)^(2*γ))) (m : ℕ) :
    ∫⁻ x in dyadicShell n R m, ‖v (Real.log ‖x‖)‖ₑ^2 ≤
      ENNReal.ofReal ((volume : Measure (Space n)).toSphere.real univ * M *
        (dyadicShellRadius R m)^((n:ℝ)+2*γ)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let σ := (volume : Measure (Space n)).toSphere
  let S := σ.real univ
  have hS : 0 ≤ S := measureReal_nonneg
  have qm := logNorm_quasiMeasurePreserving_shell hn hR
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  let w := (hv m).mk v
  have vB : Measurable (fun s => ‖w s‖ₑ^2) := ((hv m).stronglyMeasurable_mk.eNorm).pow_const 2
  have ev : v =ᵐ[volume.restrict (dyadicLogInterval R m)] w := (hv m).ae_eq_mk
  have eqlog : (∫⁻ s in dyadicLogInterval R m, ‖w s‖ₑ^2) =
      ∫⁻ s in dyadicLogInterval R m, ‖v s‖ₑ^2 :=
    lintegral_congr_ae (ev.symm.mono (fun _ e => congrArg (fun z : H => ‖z‖ₑ^2) e))
  have eqphys : (∫⁻ x in dyadicShell n R m, ‖v (Real.log ‖x‖)‖ₑ^2) =
      ∫⁻ x in dyadicShell n R m, ‖w (Real.log ‖x‖)‖ₑ^2 :=
    lintegral_congr_ae (((qm m).ae_eq_comp ev).mono (fun _ e => congrArg (fun z : H => ‖z‖ₑ^2) e))
  rw [eqphys]
  have le := Ground.DyadicAssembly.log_shell_upper hn hR m (fun s => ‖w s‖ₑ^2) vB
  rw [eqlog] at le
  refine le.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound m) zero_le)
    zero_le).trans_eq ?_)
  change σ univ * (ENNReal.ofReal (t^n)*ENNReal.ofReal (M*t^(2*γ))) =
    ENNReal.ofReal (S*M*t^((n:ℝ)+2*γ))
  rw [← ofReal_measureReal (measure_ne_top σ univ),← ENNReal.ofReal_mul (pow_nonneg ht.le _),
    ← ENNReal.ofReal_mul hS,Real.rpow_add ht,Real.rpow_natCast]
  congr 1
  ring

private theorem eNorm_sq_add_le' {H : Type*} [NormedAddCommGroup H] (x y : H) :
    ‖x+y‖ₑ^2 ≤ (2:ℝ≥0∞)*(‖x‖ₑ^2+‖y‖ₑ^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have b : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using ENNReal.ofReal_le_ofReal b

private theorem term_bound {n p : ℕ} {R γ : ℝ} (hR : 0 < R) {k : ℕ} (hk : k ≤ p)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (u : ℕ → ℝ → H) (a : Term n k)
    {B M : ℝ} (_hB : 0 ≤ B) (_hM : 0 ≤ M)
    (cap : ∀ m x, x ∈ dyadicShell n R m → |a.factor.val x| ≤ B * (dyadicShellRadius R m)⁻¹^k)
    (base : ∀ j ≤ p, ∀ m, ∫⁻ x in dyadicShell n R m, ‖u j (Real.log ‖x‖)‖ₑ^2 ≤
      ENNReal.ofReal (M * (dyadicShellRadius R m)^((n:ℝ)+2*γ))) (m : ℕ) :
    ∫⁻ x in dyadicShell n R m, ‖a.val u x‖ₑ^2 ≤
      ENNReal.ofReal (B^2 * M * (dyadicShellRadius R m)^(((n:ℝ)+2*γ) - 2*k)) := by
  let t := dyadicShellRadius R m
  have ht : 0 < t := dyadicShellRadius_pos hR m
  have h₁ : (∫⁻ x in dyadicShell n R m, ‖a.val u x‖ₑ^2) ≤
      ∫⁻ x in dyadicShell n R m, ENNReal.ofReal ((B*t⁻¹^k)^2)*‖u a.order (Real.log ‖x‖)‖ₑ^2 := by
    apply setLIntegral_mono' (measurableSet_dyadicShell n R m)
    intro x hx
    rw [Term.val, eNorm_smul,mul_pow,← ofReal_norm (a.factor.val x),Real.norm_eq_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (cap m x hx) 2)) zero_le
  refine h₁.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (base a.order (a.bounded.trans hk) m) zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  change (B*t⁻¹^k)^2*(M*t^((n:ℝ)+2*γ)) = B^2*M*t^(((n:ℝ)+2*γ) - 2*k)
  rw [Real.rpow_sub ht, Real.rpow_mul ht.le, Real.rpow_natCast, Real.rpow_two]
  field_simp
  have e1 : t^(k*2) * t⁻¹^(k*2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
  linear_combination (B^2*M) * e1

private theorem terms_bound {n p : ℕ} {R : ℝ} (γ : ℝ) (hR : 0 < R) {k : ℕ} (hk : k ≤ p)
    (L : List (Term n k)) :
    ∃ c ≥ (0:ℝ), ∀ (H : Type u) [NormedAddCommGroup H] [NormedSpace ℝ H] (u : ℕ → ℝ → H)
      (M : ℝ), 0 ≤ M → EulerTower n p R γ u →
      (∀ j ≤ p, ∀ m, ∫⁻ x in dyadicShell n R m, ‖u j (Real.log ‖x‖)‖ₑ^2 ≤
        ENNReal.ofReal (M * (dyadicShellRadius R m)^((n:ℝ)+2*γ))) →
      ∀ m, ∫⁻ x in dyadicShell n R m, ‖termSum u L x‖ₑ^2 ≤
        ENNReal.ofReal (c * M * (dyadicShellRadius R m)^(((n:ℝ)+2*γ) - 2*k)) := by
  induction L with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    intro H _ _ u M hM tw base m
    simp [termSum]
  | cons a L ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨B, hB, cap⟩ := a.factor.shell_bound
    refine ⟨2*(B^2+c), by positivity, ?_⟩
    intro H _ _ u M hM tw base m
    have ht := dyadicShellRadius_pos hR m
    have hg := term_bound (p := p) (γ := γ) hR hk u a hB hM (fun m x hx => cap hR m x hx) base m
    have hf := h H u M hM tw base m
    have meas : AEMeasurable (fun x => ‖a.val u x‖ₑ^2) (volume.restrict (dyadicShell n R m)) :=
      ((a.shell u tw hR hk).meas.mono_measure
        (Measure.restrict_mono (dyadicShell_subset_closedBall n hR m) le_rfl)).eNorm.pow_const 2
    have eq : termSum u (a :: L) = fun x => a.val u x + termSum u L x := by
      funext x
      simp [termSum]
    rw [eq]
    have hp : 0 ≤ (dyadicShellRadius R m)^(((n:ℝ)+2*γ) - 2*k) := Real.rpow_nonneg ht.le _
    calc _ ≤ ∫⁻ x in dyadicShell n R m, 2*(‖a.val u x‖ₑ^2 + ‖termSum u L x‖ₑ^2) :=
          lintegral_mono fun x => eNorm_sq_add_le' _ _
      _ = 2*((∫⁻ x in dyadicShell n R m, ‖a.val u x‖ₑ^2) +
            ∫⁻ x in dyadicShell n R m, ‖termSum u L x‖ₑ^2) := by
          rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' meas]
      _ ≤ 2*(ENNReal.ofReal (B^2 * M * (dyadicShellRadius R m)^(((n:ℝ)+2*γ) - 2*k)) +
            ENNReal.ofReal (c * M * (dyadicShellRadius R m)^(((n:ℝ)+2*γ) - 2*k))) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring

private def wsum {n : ℕ} (c : List (Fin n) → ℝ) : ℕ → List (Fin n) → ℝ
  | 0, w => c w
  | k + 1, w => ∑ j : Fin n, wsum c k (j :: w)

private theorem jetIntegral_le {n p : ℕ} {H : Type*} [NormedAddCommGroup H]
    (U : Set (Space n)) (J : List (Fin n) → Space n → H) (c : List (Fin n) → ℝ) (X : ℝ)
    (h : ∀ v : List (Fin n), v.length ≤ p → ∫ x in U, ‖J v x‖^2 ≤ c v * X) :
    ∀ k w, k + w.length ≤ p → localJetIntegral U J k w ≤ wsum c k w * X
  | 0, w, hw => by simpa [localJetIntegral, wsum] using h w (by omega)
  | k+1, w, hw => by
      simp only [localJetIntegral, wsum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ =>
        jetIntegral_le U J c X h k (j::w) (by simp only [List.length_cons]; omega)



private theorem word_bound {n p : ℕ} (hn : 0 < n) {R γ : ℝ} (hR : 0 < R)
    (he : 0 < (n : ℝ) - 2 * p + 2 * γ) (w : List (Fin n)) (hw : w.length ≤ p) :
    ∃ c ≥ (0:ℝ), ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (u : ℕ → ℝ → H) (g₀ : H) (K : ℝ), 0 ≤ K →
      (∀ j < p, HasLogShellDerivativeOn (Iio (Real.log (2 * R))) (u j) (u (j + 1))) →
      (∀ j ≤ p, ∀ t : ℝ, 0 < t → t ≤ 2 * R →
        MemLp (u j) 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t))) ∧
        ∫ s in Icc (Real.log t - Real.log 2) (Real.log t), ‖u j s‖ ^ 2 ≤ (K * t ^ γ) ^ 2) →
      ∫ x in ball (0 : Space n) R, ‖(if w = [] then g₀ else 0) + jet u n w x‖ ^ 2 ≤
        c * (‖g₀‖ + K) ^ 2 := by
  obtain ⟨c, hc, h⟩ := terms_bound.{u} (p := p) γ hR hw (terms n w)
  let S := (volume : Measure (Space n)).toSphere.real univ
  have hS : 0 ≤ S := measureReal_nonneg
  let V := (volume : Measure (Space n)).real (ball 0 R)
  have hV : 0 ≤ V := measureReal_nonneg
  let e : ℝ := ((n:ℝ)+2*γ) - 2*(w.length : ℝ)
  have hle : (w.length : ℝ) ≤ p := Nat.cast_le.mpr hw
  have he' : 0 < e := by simp only [e]; linarith
  let T := ∑' m, (dyadicShellRadius R m)^e
  have hT : 0 ≤ T := tsum_nonneg fun m => Real.rpow_nonneg (dyadicShellRadius_pos hR m).le _
  refine ⟨2*V + 2*c*S*T, by positivity, ?_⟩
  intro H _ _ _ u g₀ K hK hwk hr
  have tw : EulerTower n p R γ u := tower hn hR hwk hr
  have base : ∀ j ≤ p, ∀ m, ∫⁻ x in dyadicShell n R m, ‖u j (Real.log ‖x‖)‖ₑ^2 ≤
      ENNReal.ofReal (S * K^2 * (dyadicShellRadius R m)^((n:ℝ)+2*γ)) := fun j hj m =>
    phys_rate hn hR (sq_nonneg K) (fun m => (log_rate hR (hr j hj) m).1.aestronglyMeasurable)
      (fun m => (log_rate hR (hr j hj) m).2) m
  have hj := h H u (S*K^2) (by positivity) tw base
  have closed : ∫⁻ x in closedBall (0:Space n) R, ‖jet u n w x‖ₑ^2 ≤
      ENNReal.ofReal (c*(S*K^2)*T) := by
    have := dyadic_lintegral_bound hn hR he' (by positivity : 0 ≤ c*(S*K^2))
      (fun x => ‖jet u n w x‖ₑ^2) hj
    rwa [tsum_mul_left] at this
  have hball : ∫⁻ x in ball (0:Space n) R, ‖jet u n w x‖ₑ^2 ≤ ENNReal.ofReal (c*(S*K^2)*T) :=
    (lintegral_mono_set ball_subset_closedBall).trans closed
  have jetLp := ((radial_sobolev_jet tw hn hR he).1.memLp w hw)
  have hconst : ‖(if w = [] then g₀ else 0)‖ₑ^2 ≤ ENNReal.ofReal (‖g₀‖^2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    split_ifs <;> simp
  have meas : AEStronglyMeasurable (fun x => ‖(if w = [] then g₀ else 0) + jet u n w x‖ ^ 2)
      (volume.restrict (ball (0:Space n) R)) :=
    (aestronglyMeasurable_const.add jetLp.aestronglyMeasurable).norm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) meas]
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hvol : (volume : Measure (Space n)) (ball 0 R) = ENNReal.ofReal V :=
    (ofReal_measureReal measure_ball_lt_top.ne).symm
  calc _ = ∫⁻ x in ball (0:Space n) R, ‖(if w = [] then g₀ else 0) + jet u n w x‖ₑ^2 := by
        congr 1
        funext x
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ x in ball (0:Space n) R, 2*(ENNReal.ofReal (‖g₀‖^2) + ‖jet u n w x‖ₑ^2) :=
        lintegral_mono fun x => (eNorm_sq_add_le' _ _).trans (by gcongr)
    _ = 2*(ENNReal.ofReal (‖g₀‖^2) * ENNReal.ofReal V +
          ∫⁻ x in ball (0:Space n) R, ‖jet u n w x‖ₑ^2) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
          setLIntegral_const, hvol]
    _ ≤ 2*(ENNReal.ofReal (‖g₀‖^2) * ENNReal.ofReal V + ENNReal.ofReal (c*(S*K^2)*T)) := by
        gcongr
    _ = ENNReal.ofReal (2*(‖g₀‖^2 * V + c*(S*K^2)*T)) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal ((2*V + 2*c*S*T) * (‖g₀‖+K)^2) := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : ‖g₀‖^2 ≤ (‖g₀‖+K)^2 := by nlinarith [norm_nonneg g₀]
        have h2 : K^2 ≤ (‖g₀‖+K)^2 := by nlinarith [norm_nonneg g₀]
        have hcST : 0 ≤ c*S*T := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 hV, mul_le_mul_of_nonneg_left h2 hcST]

/-- Quantitative dyadic assembly of a radial log tower plus a constant. The constant `C`
is chosen before the Hilbert space, the tower, the constant `g₀` and the rate constant `K`. -/
theorem quant_dyadic_assembly (n p : ℕ) (hn : 0 < n) {R γ : ℝ} (hR : 0 < R)
    (he : 0 < (n : ℝ) - 2 * p + 2 * γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (u : ℕ → ℝ → H) (g₀ : H) (K : ℝ), 0 ≤ K →
      (∀ j < p, HasLogShellDerivativeOn (Iio (Real.log (2 * R))) (u j) (u (j + 1))) →
      (∀ j ≤ p, ∀ t : ℝ, 0 < t → t ≤ 2 * R →
        MemLp (u j) 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t))) ∧
        ∫ s in Icc (Real.log t - Real.log 2) (Real.log t), ‖u j s‖ ^ 2 ≤ (K * t ^ γ) ^ 2) →
      IsHilbertSobolevJetOn (ball (0 : EuclideanSpace ℝ (Fin n)) R) p
          (fun w x => (if w = [] then g₀ else 0) + DyadicAssembly.jet u n w x) ∧
        localJetNormSq (ball (0 : EuclideanSpace ℝ (Fin n)) R)
          (fun w x => (if w = [] then g₀ else 0) + DyadicAssembly.jet u n w x) p ≤
          C * (‖g₀‖ + K) ^ 2 := by
  have key : ∀ w : List (Fin n), ∃ c : ℝ, w.length ≤ p →
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (u : ℕ → ℝ → H) (g₀ : H) (K : ℝ), 0 ≤ K →
        (∀ j < p, HasLogShellDerivativeOn (Iio (Real.log (2 * R))) (u j) (u (j + 1))) →
        (∀ j ≤ p, ∀ t : ℝ, 0 < t → t ≤ 2 * R →
          MemLp (u j) 2 (volume.restrict (Icc (Real.log t - Real.log 2) (Real.log t))) ∧
          ∫ s in Icc (Real.log t - Real.log 2) (Real.log t), ‖u j s‖ ^ 2 ≤ (K * t ^ γ) ^ 2) →
        ∫ x in ball (0 : Space n) R, ‖(if w = [] then g₀ else 0) + jet u n w x‖ ^ 2 ≤
          c * (‖g₀‖ + K) ^ 2 := by
    intro w
    by_cases hw : w.length ≤ p
    · obtain ⟨c, -, hc⟩ := word_bound.{u} hn hR he w hw
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose c hc using key
  refine ⟨max 0 (∑ k ∈ Finset.range (p+1), wsum c k []), le_max_left _ _, ?_⟩
  intro H _ _ _ u g₀ K hK hwk hr
  have tw : EulerTower n p R γ u := tower hn hR hwk hr
  refine ⟨add_const_jet (radial_sobolev_jet tw hn hR he).1 g₀, ?_⟩
  unfold localJetNormSq
  calc _ ≤ ∑ k ∈ Finset.range (p+1), wsum c k [] * (‖g₀‖+K)^2 :=
        Finset.sum_le_sum fun k hk => jetIntegral_le _ _ c _
          (fun v hv => hc v hv H u g₀ K hK hwk hr) k []
          (by simp only [Finset.mem_range] at hk; simp only [List.length_nil]; omega)
    _ = (∑ k ∈ Finset.range (p+1), wsum c k []) * (‖g₀‖+K)^2 := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end ShellRates
end ThermalCrystals.Ground
