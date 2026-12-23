module

public import ThermalCrystals.Ground.HilbertHardySmooth
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Smooth radial cutoffs and the Hardy inequality without compact support -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ContDiff ENNReal

namespace ThermalCrystals.Ground
namespace HardyCutoff

/-- Cutoffs that are one on balls of increasing radius, with a common bound of the derivative. -/
theorem exists_cutoff_family (n : ℕ) :
    ∃ (b : ℕ → Euclid n → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ k, ContDiff ℝ ∞ (b k) ∧ HasCompactSupport (b k)) ∧
      (∀ k x, 0 ≤ b k x ∧ b k x ≤ 1) ∧
      (∀ (k : ℕ) x, ‖x‖ < (k:ℝ)+1 → b k =ᶠ[𝓝 x] 1) ∧
      (∀ k x, ‖fderiv ℝ (b k) x‖ ≤ C) := by
  let B := ContDiffBumpBase.ofInnerProductSpace (Euclid n)
  let b : Euclid n → ℝ := B.toFun 2
  have hb : ContDiff ℝ ∞ b := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (B.smooth.contDiffAt (prod_mem_nhds (Ioi_mem_nhds (by norm_num : (1:ℝ)<2))
      univ_mem)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hc : HasCompactSupport b := by
    rw [HasCompactSupport, tsupport, show Function.support b = ball 0 2 from B.support _ (by norm_num),
      closure_ball _ (by norm_num)]
    exact isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hb.continuous_fderiv (by simp))
  let a (k : ℕ) := 1 / ((k:ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  have ha1 (k : ℕ) : a k ≤ 1 := by
    dsimp [a]
    apply (div_le_one (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let L (k : ℕ) := a k • ContinuousLinearMap.id ℝ (Euclid n)
  refine ⟨fun k x => b (L k x), C, (norm_nonneg _).trans (hC 0), ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨hb.comp (L k).contDiff, ?_⟩
    exact hc.comp_homeomorph (Homeomorph.smulOfNeZero (a k) (ha k).ne')
  · exact fun k x => B.mem_Icc _ _
  · intro k x hx
    have hl : ‖L k x‖ < 1 := by
      change ‖a k • x‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha k)]
      simpa [a, div_eq_inv_mul, mul_comm] using (div_lt_one (by positivity : (0:ℝ)<k+1)).2 hx
    filter_upwards [(continuous_norm.comp (L k).continuous).continuousAt.eventually_lt
      (continuousAt_const (y := (1:ℝ))) hl] with y hy
    exact B.eq_one _ (by norm_num) _ hy.le
  · intro k x
    have hd := ((hb.differentiable (by simp)) (L k x)).hasFDerivAt.comp x (L k).hasFDerivAt
    rw [show fderiv ℝ (fun x => b (L k x)) x = _ from hd.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hl : ‖L k‖ ≤ 1 := by
      calc ‖L k‖ ≤ ‖a k‖ * 1 := by
             rw [show L k = a k • ContinuousLinearMap.id ℝ (Euclid n) from rfl, norm_smul]
             gcongr
             exact ContinuousLinearMap.norm_id_le
           _ ≤ 1 := by simpa [Real.norm_eq_abs, abs_of_pos (ha k)] using ha1 k
    exact (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans (by simpa using hC (L k x))

/-- The sum of the squared norms of the partial derivatives. -/
def gradientNormSq {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Euclid n → H) (x : Euclid n) := ∑ j, ‖fderiv ℝ f x (EuclideanSpace.single j (1:ℝ))‖ ^ 2

private theorem gradientNormSq_continuous {n : ℕ} {H :
    Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Euclid n → H} (hf : ContDiff ℝ 1 f) : Continuous (gradientNormSq f) :=
  continuous_finsetSum _ fun j _ =>
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2

private theorem gradientNormSq_nonneg {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : Euclid n → H) (x : Euclid n) : 0 ≤ gradientNormSq f x :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The squared gradient of a function multiplied by a cutoff. -/
private theorem gradientNormSq_cutoff_le {n : ℕ} {H :
    Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Euclid n → H} {b : Euclid n → ℝ} {x : Euclid n} {C : ℝ} (hf : DifferentiableAt ℝ f x)
    (hb : DifferentiableAt ℝ b x) (hb0 : 0 ≤ b x) (hb1 : b x ≤ 1) (hd : ‖fderiv ℝ b x‖ ≤ C) :
    gradientNormSq (fun y => b y • f y) x ≤ 2 * gradientNormSq f x + (n:ℝ) * (2*C^2*‖f x‖^2) := by
  let A := fderiv ℝ f x
  have hj (i : Fin n) : ‖fderiv ℝ (fun y => b y • f y) x (EuclideanSpace.single i (1:ℝ))‖^2 ≤
      2 * ‖A (EuclideanSpace.single i (1:ℝ))‖^2 + 2*C^2*‖f x‖^2 := by
    let v := EuclideanSpace.single i (1:ℝ)
    have hv : ‖v‖ = 1 := by simp [v]
    have hbx : ‖fderiv ℝ b x v‖ ≤ C := by
      simpa [hv] using (fderiv ℝ b x).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
    have h1 : ‖b x • A v + (fderiv ℝ b x v) • f x‖ ≤ ‖A v‖ + C*‖f x‖ := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hb1 (norm_nonneg (A v)))
        (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
    rw [fderiv_fun_smul hb hf]
    change ‖b x • A v + (fderiv ℝ b x v) • f x‖^2 ≤ _
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (by nlinarith [sq_nonneg (‖A v‖ - C*‖f x‖)])
  simpa [gradientNormSq, A, Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum
      (s := Finset.univ) (fun j _ => hj j)

/-- The weighted Hardy inequality for a continuously differentiable function in `L²`, without a
condition on the support. The bound in `L²` controls the derivative of the cutoff outside the unit
ball. -/
theorem hardy_step_of_memL2 (m : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs : 1 < (m:ℝ)-2*s)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Euclid (m+1) → H} (hf : ContDiff ℝ 1 f) (hm : MemLp f 2 volume) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖^2 * ‖x‖^(-(2*s+2))) ≤
      ENNReal.ofReal ((2/((m:ℝ)-2*s-1))^2) *
        ∫⁻ x, ENNReal.ofReal (gradientNormSq f x * ‖x‖^(-(2*s))) := by
  let A := ENNReal.ofReal ((2/((m:ℝ)-2*s-1))^2)
  have hA : A ≠ 0 := by
    dsimp [A]
    apply ENNReal.ofReal_ne_zero_iff.mpr
    positivity [show 0 < (m:ℝ)-2*s-1 by linarith]
  let w := fun x : Euclid (m+1) => ‖x‖^(-(2*s))
  let D := fun u : Euclid (m+1) → H => fun x => ENNReal.ofReal (gradientNormSq u x * w x)
  change _ ≤ A * ∫⁻ x, D f x
  by_cases hfin : (∫⁻ x, D f x) = ⊤
  · simp [hfin, A, ENNReal.mul_top, hA] at *
  obtain ⟨b,C,hC,hb,hbr,hbone,hbd⟩ := exists_cutoff_family (m+1)
  let u := fun j (x : Euclid (m+1)) => b j x • f x
  have hu (j) : ContDiff ℝ 1 (u j) := ((hb j).1.of_le (by simp)).smul hf
  have hmD (v : Euclid (m+1) → H) (hv : ContDiff ℝ 1 v) : Measurable (D v) :=
    ENNReal.measurable_ofReal.comp ((gradientNormSq_continuous hv).measurable.mul
        (measurable_norm.pow_const _))
  have hnear (j : ℕ) (x : Euclid (m+1)) (hx : ‖x‖ < (j:ℝ)+1) : u j =ᶠ[𝓝 x] f := by
    filter_upwards [hbone j x hx] with y hy
    change b j y • f y = f y
    simp [show b j y = 1 from hy]
  have hevent (x : Euclid (m+1)) : ∀ᶠ j in atTop, u j =ᶠ[𝓝 x] f := by
    obtain ⟨l,hl⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop l] with j hj
    exact hnear j x (by linarith [show (l:ℝ) ≤ j by exact_mod_cast hj])
  let K := ((m+1:ℕ):ℝ) * (2*C^2)
  let B := fun x => 2 * D f x + ENNReal.ofReal K * ENNReal.ofReal (‖f x‖^2)
  have hB : (∫⁻ x, B x) ≠ ⊤ := by
    have hi := hm.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    have hit : (∫⁻ x, ENNReal.ofReal (‖f x‖^2)) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_ne_top
    dsimp only [B]
    rw [lintegral_add_left, lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hfin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hit⟩
    · exact measurable_const.mul (hmD f hf)
  have hbdD (j : ℕ) (x : Euclid (m+1)) : D (u j) x ≤ B x := by
    have hw0 : 0 ≤ w x := Real.rpow_nonneg (norm_nonneg _) _
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hD0 := mul_nonneg (gradientNormSq_nonneg f x) hw0
    have hpt : gradientNormSq (u j) x * w x ≤ 2*(gradientNormSq f x * w x) + K*‖f x‖^2 := by
      by_cases hx : ‖x‖ < 1
      · have h := (hnear j x (by linarith [Nat.cast_nonneg (α := ℝ) j])).fderiv_eq (𝕜 := ℝ)
        simp only [gradientNormSq, h]
        dsimp [gradientNormSq] at hD0
        nlinarith [mul_nonneg hK (sq_nonneg ‖f x‖)]
      · have hw1 : w x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hx) (by linarith)
        have h := gradientNormSq_cutoff_le (hf.differentiable (by norm_num) x)
          ((hb j).1.differentiable (by simp) x) (hbr j x).1 (hbr j x).2 (hbd j x)
        have h' := mul_le_mul_of_nonneg_right h hw0
        change _ ≤ 2*(gradientNormSq f x * w x) + K*‖f x‖^2
        refine h'.trans ?_
        calc _ = 2*(gradientNormSq f x * w x) + (K*‖f x‖^2)*w x := by dsimp [K]; ring
             _ ≤ _ := add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hw1 (mul_nonneg hK (sq_nonneg ‖f x‖))) _
    have hn := ENNReal.ofReal_le_ofReal hpt
    simpa only [B, D, ENNReal.ofReal_add (mul_nonneg (by norm_num : (0:ℝ)≤2) hD0) (mul_nonneg hK (sq_nonneg ‖f x‖)),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2), ENNReal.ofReal_mul hK, ENNReal.ofReal_ofNat] using hn
  have ht : Tendsto (fun j => ∫⁻ x, D (u j) x) atTop (𝓝 (∫⁻ x, D f x)) :=
    tendsto_lintegral_of_dominated_convergence B (fun j => hmD _ (hu j)) (fun j => ae_of_all _ (hbdD j)) hB
      (ae_of_all _ fun x => tendsto_const_nhds.congr'
          ((hevent x).mono fun j h => by simp [D, gradientNormSq, h.fderiv_eq]))
  let F := fun j (x : Euclid (m+1)) => ENNReal.ofReal (‖u j x‖^2 * ‖x‖^(-(2*s+2)))
  have hF (j) : Measurable (F j) := ENNReal.measurable_ofReal.comp
    (((hu j).continuous.norm.pow 2).measurable.mul (measurable_norm.pow_const _))
  calc _ = ∫⁻ x, liminf (fun j => F j x) atTop := by
          refine lintegral_congr fun x => ?_
          exact (tendsto_const_nhds.congr' ((hevent x).mono fun j h => by simp [F, h.eq_of_nhds])).liminf_eq.symm
       _ ≤ liminf (fun j => ∫⁻ x, F j x) atTop := lintegral_liminf_le hF
       _ ≤ liminf (fun j => A * ∫⁻ x, D (u j) x) atTop :=
          liminf_le_liminf (Eventually.of_forall fun j =>
            hilbert_hardy_smooth_step m s hs (hu j) (hb j).2.smul_right)
       _ = _ := (ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)).liminf_eq

end HardyCutoff
end ThermalCrystals.Ground
