module

public import ThermalCrystals.Ground.AxisAverage
public import ThermalCrystals.Ground.CoulombCuspC1Limit
public import ThermalCrystals.Ground.CoulombCuspRegularityTools

/-! # The equation of the leading trace in the position of the second electron -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground

attribute [local instance] InnerProductSpace.complexToReal

/-- A pointwise limit of traces paired with bounded vectors, with three derivatives in the
position of the second electron, is continuously differentiable. -/
private theorem trace_limit_contDiffOn {d : ℕ} {H : ℕ → Type}
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
    {mode : ∀ n, List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H n}
    {r B T : ℝ} (jet : ∀ n, IsMixedSobolevJet (d + 3) 3 (mode n))
    (bound : ∀ n, mixedJetNormSq (mode n) (d + 3) 3 ≤ B ^ 2)
    {θ : ∀ n, H n} (test : ∀ n, ‖θ n‖ ≤ T)
    {f : Phys → ℂ} (limit : ∀ y ∈ ball (0 : Phys) r, Tendsto
      (fun n => inner ℂ (θ n) (mixedPointValue (mode n) 0 y)) atTop (𝓝 (f y))) :
    ContDiffOn ℝ 1 f (ball 0 r) := by
  obtain ⟨A, hA, trace⟩ := mixed_trace.{0} (2 * d + 3) 3 (d + 3) 3 (by omega)
  obtain ⟨C, hC, regular⟩ := jetDeriv_bounds
  let J (n : ℕ) (v : List (Fin 3)) : Phys → H n := ⇑(mixedTrace (mode n) v 0)
  let L (n : ℕ) := (innerSL ℂ (θ n)).restrictScalars ℝ
  let D (n : ℕ) (y : Phys) := (L n).comp (jetDeriv (J n) y)
  have hT := (norm_nonneg _).trans (test 0)
  have deriv (n : ℕ) :
      (∀ y, HasFDerivAt (fun x => inner ℂ (θ n) (mixedPointValue (mode n) 0 x)) (D n y) y) ∧
      HalfHolderOn r (T * (C * √(A * B ^ 2))) (D n) := by
    obtain ⟨hj, hb⟩ := trace (H n) _ (jet n) 0
    obtain ⟨hd, hn, hh⟩ := regular (H n) (J n) hj
    have size : C * √(hilbertJetNormSq (J n) 3) ≤ C * √(A * B ^ 2) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_left (bound n) hA))) hC
    have hL : ‖L n‖ ≤ T := ContinuousLinearMap.opNorm_le_bound _ hT fun v =>
      (norm_inner_le_norm (θ n) v).trans (mul_le_mul_of_nonneg_right (test n) (norm_nonneg _))
    refine ⟨fun y => (L n).hasFDerivAt.comp y (hd y), fun y _ => ?_, fun x _ y _ => ?_⟩
    · exact ((L n).opNorm_comp_le _).trans
        (mul_le_mul hL ((hn y).trans size) (norm_nonneg _) hT)
    · unfold D
      rw [← ContinuousLinearMap.comp_sub, mul_assoc]
      exact ((L n).opNorm_comp_le _).trans (mul_le_mul hL
        ((hh x y).trans (mul_le_mul_of_nonneg_right size (Real.sqrt_nonneg _))) (norm_nonneg _) hT)
  obtain ⟨Df, df, hb, hh⟩ := hasFDerivAt_limit_of_holder
    (fun n y => inner ℂ (θ n) (mixedPointValue (mode n) 0 y)) D f
    (fun n y _ => (deriv n).1 y) (fun n => (deriv n).2.1) (fun n => (deriv n).2.2) limit
  have hc : HalfHolderOn r (T * (C * √(A * B ^ 2))) Df := ⟨hb, hh⟩
  rw [← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    isOpen_ball.uniqueDiffOn]
  exact ⟨by simp, Df, contDiffOn_zero.mpr hc.continuousOn,
    fun y hy => (df y hy).hasFDerivWithinAt⟩

/-- **Equation of the leading trace.** The limit is continuously differentiable, and the Coulomb
operator applied to it, multiplied by the cusp factor `e^(-ζ ‖y‖)`, has a continuous
representative. -/
theorem leading_trace {d : ℕ} {F H : ℕ → Type}
    [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℂ (F n)] [∀ n, CompleteSpace (F n)]
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
    {I : ∀ n, F n →L[ℂ] H n} (contractive : ∀ n, ‖I n‖ ≤ 1)
    {mode source : ∀ n, List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H n}
    {form : ∀ n, List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F n}
    {ζ μ shift r B W T : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (mode_jet : ∀ n, IsMixedSobolevJet (d + 4) 2 (mode n))
    (mode_bound : ∀ n, mixedJetNormSq (mode n) (d + 4) 2 ≤ B ^ 2)
    (mode_jet_three : ∀ n, IsMixedSobolevJet (d + 3) 3 (mode n))
    (mode_bound_three : ∀ n, mixedJetNormSq (mode n) (d + 3) 3 ≤ B ^ 2)
    (source_jet : ∀ n, IsMixedSobolevJet (d + 2) 2 (source n))
    (source_bound : ∀ n, mixedJetNormSq (source n) (d + 2) 2 ≤ B ^ 2)
    (form_jet : ∀ n, IsMixedSobolevJet (d + 3) 2 (form n))
    (form_bound : ∀ n, mixedJetNormSq (form n) (d + 3) 2 ≤ B ^ 2)
    (image : ∀ n y, I n (mixedPointValue (form n) 0 y) = mixedPointValue (mode n) 0 y)
    {Θ : ∀ n, F n} (test_bound : ∀ n, ‖Θ n‖ ≤ T) {w : ∀ n, Phys → H n}
    (potential : ∀ n, HalfHolderOn r (W * ‖I n (Θ n)‖) (w n)) {pair : ∀ n, Phys → H n → ℂ}
    (read : ∀ n, ∀ y ∈ ball (0 : Phys) r, ∀ v : F n, pair n y (I n v) =
      inner ℂ (Θ n) v + inner ℂ (w n y) (I n v) - shift * inner ℂ (I n (Θ n)) (I n v))
    (equation : ∀ n, ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 r →
      ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian φ y - ζ / ‖y‖ * φ y) •
          inner ℂ (I n (Θ n)) (Real.exp (-ζ * ‖y‖) • traceJet (mode n) [] [] (0, y)) =
        ∫ y, φ y • (inner ℂ (I n (Θ n))
            (Real.exp (-ζ * ‖y‖) • traceForcing μ (mode n) (source n) (0, y)) -
          pair n y (Real.exp (-ζ * ‖y‖) • traceJet (mode n) [] [] (0, y))))
    {f : Phys → ℂ} (limit : ∀ y ∈ ball (0 : Phys) r, Tendsto
      (fun n => inner ℂ (I n (Θ n)) (mixedPointValue (mode n) 0 y)) atTop (𝓝 (f y))) :
    ContDiffOn ℝ 1 f (ball 0 r) ∧ ∃ h : Phys → ℂ, ContinuousOn h (ball 0 r) ∧
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
        ∫ y, (-(1 / 2 : ℝ) * coordinateLaplacian φ y - ζ / ‖y‖ * φ y) •
          (Real.exp (-ζ * ‖y‖) • f y) = ∫ y, φ y • h y := by
  have hT := (norm_nonneg _).trans (test_bound 0)
  have hθ (n : ℕ) : ‖I n (Θ n)‖ ≤ T :=
    ((I n).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (contractive n)).trans
      (test_bound n))
  refine ⟨trace_limit_contDiffOn mode_jet_three mode_bound_three hθ limit, ?_⟩
  obtain ⟨C, hC, value⟩ := exists_pointValue_halfHolder (n := 2 * d + 3) (d + 2) (by omega)
  obtain ⟨K, hK, forcing⟩ := exists_axisSource_halfHolder d (ζ := ζ) (μ := μ) (shift := shift)
    hB hW
  let G := Real.exp (|-ζ| * r) * (1 + |-ζ|) * (1 + √(2 * r))
  let M := 2 * G * (2 * T * (C * B))
  have gauged {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {U : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → E} {a : ℕ}
      (ha : d + 2 ≤ a) (jet : IsMixedSobolevJet a 2 U) (bound : mixedJetNormSq U a 2 ≤ B ^ 2)
      {v : E} (hv : ‖v‖ ≤ T) : HalfHolderOn r M (fun y =>
        (Real.exp (-ζ * ‖y‖) : ℂ) * inner ℂ v (mixedPointValue U 0 y)) := by
    have hU : HalfHolderOn r (C * B) (mixedPointValue U 0) := by
      simpa only [List.append_nil] using value hB jet bound [] (by simpa using ha) 0 r
    have const : HalfHolderOn r T (fun _ => v) :=
      ⟨fun _ _ => hv, fun _ _ _ _ => by simpa using mul_nonneg hT (Real.sqrt_nonneg _)⟩
    exact (halfHolderOn_gauge (-ζ)).mul (const.inner hU hT (mul_nonneg hC hB))
      (by positivity) (by positivity)
  let t (n : ℕ) (y : Phys) := (Real.exp (-ζ * ‖y‖) : ℂ) *
    inner ℂ (I n (Θ n)) (mixedPointValue (mode n) 0 y)
  let q (n : ℕ) (y : Phys) := axisSource (mode n) (source n) ζ μ shift (I n (Θ n)) (w n) y -
    (Real.exp (-ζ * ‖y‖) : ℂ) * inner ℂ (Θ n) (mixedPointValue (form n) 0 y)
  have ht (n : ℕ) : HalfHolderOn r M (t n) :=
    gauged (by omega) (mode_jet n) (mode_bound n) (hθ n)
  have hq (n : ℕ) : HalfHolderOn r (K * T + M) (q n) := by
    have hw := (potential n).mono (mul_le_mul_of_nonneg_left (hθ n) hW)
    exact (forcing (mode_jet n) (mode_bound n) (source_jet n) (source_bound n) (hθ n) hw).sub
      (gauged (by omega) (form_jet n) (form_bound n) (test_bound n))
  have heq (n : ℕ) (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ ball 0 r) :
      ∫ y, (-(1 / 2 : ℝ) * Laplacian.laplacian φ y - ζ / ‖y‖ * φ y) • t n y =
        ∫ y, φ y • q n y := by
    rw [← coordinateLaplacian_eq]
    exact axis_equation_pointValue (mode_jet n) (source_jet n) (image n) (read n) hs
      (equation n φ hφ hc hs)
  obtain ⟨h, hh, eq⟩ := coulombCusp_weak_limit
    (ζ := ζ) t q (fun y => Real.exp (-ζ * ‖y‖) • f y)
    (fun n => (ht n).continuousOn.aestronglyMeasurable measurableSet_ball)
    (fun n => ((ht n).mono (le_add_of_nonneg_left (mul_nonneg hK hT))).1)
    (fun y hy => by simpa only [t, Complex.real_smul] using
      (limit y hy).const_smul (Real.exp (-ζ * ‖y‖))) hq heq
  refine ⟨h, hh.continuousOn, fun φ hφ hc hs => ?_⟩
  rw [coordinateLaplacian_eq]
  exact eq φ hφ hc hs

end ThermalCrystals.Ground
