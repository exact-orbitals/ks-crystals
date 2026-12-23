module

public import ThermalCrystals.Ground.EvenJetRate
public import ThermalCrystals.Ground.TwoTagLiftedForms

/-! # The equation on the axis with a Hölder continuous source

At `X = 0` the equation of a lifted mode, tested against a form vector `Θ`, reads
`L_y ⟨Θ, V⟩ = p - e^(-ζ‖y‖) ⟨Θ, U⟩_Q`, where `U(y)` is the point value of the mode on the axis and
`V = e^(-ζ‖y‖) U`. The source `p` collects the traces of the second derivatives of the mode and of
its source, the shift of the form, and the change of the potential when the second tag moves
(`axisSource`). It is Hölder continuous of exponent `1 / 2`, with a constant that is linear in the
norm of `Θ` (`exists_axisSource_halfHolder`). -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground

attribute [local instance] InnerProductSpace.complexToReal

/-- The point values of a jet of order two in `y`, and of its derivatives in `X`, at a fixed `X`
are bounded and Hölder continuous of exponent `1 / 2`. -/
theorem exists_pointValue_halfHolder {n : ℕ} (p : ℕ) (hp : n < 2 * p) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [InnerProductSpace ℝ K]
      [IsScalarTower ℝ ℂ K] [CompleteSpace K]
      {J : List (Fin n) → List (Fin 3) → EuclideanSpace ℝ (Fin n) × Phys → K} {a : ℕ} {B : ℝ},
      0 ≤ B → IsMixedSobolevJet a 2 J → mixedJetNormSq J a 2 ≤ B ^ 2 →
      ∀ u : List (Fin n), p + u.length ≤ a → ∀ X R,
        HalfHolderOn R (C * B) (mixedPointValue (fun w => J (w ++ u)) X) := by
  obtain ⟨C₁, h₁, trace⟩ := exists_mixedTrace_le (n := n) 3 p hp
  obtain ⟨C₂, h₂, holder⟩ := hilbertRep_halfHolder
  refine ⟨C₂ * (4 * C₁), by positivity, ?_⟩
  intro K _ _ _ _ _ J a B hB hJ norm u hu X R
  have jet := mixedTrace_isHilbertSobolevJet hp (hJ.shiftX u p hu) X
  have size : hilbertJetNormSq (fun v => ⇑(mixedTrace (fun w => J (w ++ u)) v X)) 2 ≤
      (4 * (C₁ * B)) ^ 2 := by
    refine (hilbertJetNormSq_two_le (A := (C₁ * B) ^ 2) fun v hv => ?_).trans ?_
    · refine le_trans (le_of_eq ?_)
        (pow_le_pow_left₀ (norm_nonneg _) ((trace hB hJ norm u v hu hv).2 X) 2)
      rw [← Lp.toLp_coeFn (mixedTrace (fun w => J (w ++ u)) v X) (Lp.memLp _),
        RadialLift.norm_toLp_sq]
      exact integral_congr_ae ((MemLp.coeFn_toLp
        (Lp.memLp (mixedTrace (fun w => J (w ++ u)) v X))).mono fun y h => by simp only [h])
    · nlinarith [sq_nonneg (C₁ * B)]
  refine (holder K _ jet R).mono ?_
  calc _ ≤ C₂ * (4 * (C₁ * B)) := mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt size).trans_eq (Real.sqrt_sq (by positivity))) h₂
    _ = _ := by ring

section Source

variable {d : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H)

/-- `½ Δ_X U + ½ μ² U + g` on the axis, from the point values. -/
def axisForcing (μ : ℝ) (y : Phys) : H :=
  (1 / 2 : ℝ) • ∑ j, mixedPointValue (fun w => mode (w ++ [j, j])) 0 y +
    (μ ^ 2 / 2) • mixedPointValue mode 0 y + mixedPointValue source 0 y

/-- The source of the tested equation on the axis, without the pairing in the form space. The
column `w y` is the change of the potential from `(0, 0)` to `(0, y)` times the test `θ`. -/
def axisSource (ζ μ shift : ℝ) (θ : H) (w : Phys → H) (y : Phys) : ℂ :=
  ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) * (inner ℂ θ (axisForcing mode source μ y) +
    shift * inner ℂ θ (mixedPointValue mode 0 y) - inner ℂ (w y) (mixedPointValue mode 0 y))

variable {mode source}

theorem traceForcing_axis_ae (μ : ℝ) (hm : IsMixedSobolevJet (d + 4) 2 mode)
    (hs : IsMixedSobolevJet (d + 2) 2 source) :
    ∀ᵐ y ∂(volume : Measure Phys), traceForcing μ mode source (0, y) =
      axisForcing mode source μ y := by
  have second (j : Fin (2 * d + 3)) := (mixedPointValue_continuous_ae (a := d + 2) (by omega)
    (by norm_num) (hm.shiftX [j, j] (d + 2) (by simp)) 0).2
  filter_upwards [ae_all_iff.mpr second,
    (mixedPointValue_continuous_ae (by omega) (by norm_num) hm 0).2,
    (mixedPointValue_continuous_ae (by omega) (by norm_num) hs 0).2] with y h₁ h₂ h₃
  simp only [traceForcing, axisForcing, traceJet, List.append_nil, h₁, h₂, h₃, norm_zero, div_zero,
    zero_smul, Finset.sum_const_zero, smul_zero, sub_zero]

end Source

/-- **The source on the axis is Hölder continuous**, linearly in the size `e` of the test. -/
theorem exists_axisSource_halfHolder (d : ℕ) {ζ μ shift r B W : ℝ} (hB : 0 ≤ B)
    (hW : 0 ≤ W) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H},
      IsMixedSobolevJet (d + 4) 2 mode → mixedJetNormSq mode (d + 4) 2 ≤ B ^ 2 →
      IsMixedSobolevJet (d + 2) 2 source → mixedJetNormSq source (d + 2) 2 ≤ B ^ 2 →
      ∀ {θ : H} {w : Phys → H} {e : ℝ}, ‖θ‖ ≤ e → HalfHolderOn r (W * e) w →
        HalfHolderOn r (C * e) (axisSource mode source ζ μ shift θ w) := by
  obtain ⟨C, hC, value⟩ := exists_pointValue_halfHolder (n := 2 * d + 3) (d + 2) (by omega)
  set G := Real.exp (|-ζ| * r) * (1 + |-ζ|) * (1 + √(2 * r)) with hG
  have G0 : 0 ≤ G := by positivity
  set N : ℝ := ((2 * d + 3 : ℕ) : ℝ) with hN
  set A : ℝ := (N + μ ^ 2 + 1) * (C * B) with hA
  have CB : 0 ≤ C * B := mul_nonneg hC hB
  have A0 : 0 ≤ A := by positivity
  refine ⟨2 * G * (2 * A + |shift| * (2 * (C * B)) + 2 * W * (C * B)), by positivity, ?_⟩
  intro H _ _ _ mode source hm mode_le hs source_le θ w e hθ hw
  have he : 0 ≤ e := (norm_nonneg _).trans hθ
  have const : HalfHolderOn r e fun _ : Phys => θ :=
    ⟨fun _ _ => hθ, fun _ _ _ _ => by simpa using mul_nonneg he (Real.sqrt_nonneg _)⟩
  have scale {f : Phys → H} {M : ℝ} (hf : HalfHolderOn r M f) (c : ℝ) :
      HalfHolderOn r (|c| * M) fun y => c • f y := by
    refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hf.1 x hx) (abs_nonneg _)
    · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.2 x hx y hy) (abs_nonneg _)
  have hU : HalfHolderOn r (C * B) (mixedPointValue mode 0) := by
    have := value hB hm mode_le [] (by simp) 0 r
    simpa only [List.append_nil] using this
  have hS : HalfHolderOn r (C * B) (mixedPointValue source 0) := by
    have := value hB hs source_le [] (by simp) 0 r
    simpa only [List.append_nil] using this
  have hF : HalfHolderOn r A (axisForcing mode source μ) := by
    have sum := HalfHolderOn.sum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      value hB hm mode_le [j, j] (by simp) 0 r
    refine (((scale sum (1 / 2)).add (scale hU (μ ^ 2 / 2))).add hS).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hN,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (by positivity), hA]
    have : 0 ≤ N * (C * B) := by positivity
    nlinarith [mul_nonneg (sq_nonneg μ) CB]
  have inside := ((const.inner hF he A0).add ((const.inner hU he CB).const_mul (shift : ℂ))).sub
    (hw.inner hU (mul_nonneg hW he) CB)
  refine ((halfHolderOn_gauge (-ζ)).mul inside G0 (by positivity)).mono (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]
  ring

/-- The tested equation on the axis in terms of point values. The pairing `pair y` is the form at
the tags `(0, y)`: on the form space it is the inner product, plus the change `w` of the potential,
minus the shift. -/
theorem axis_equation_pointValue {d : ℕ} {F H : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {I : F →L[ℂ] H}
    {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → H}
    {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → F}
    (hm : IsMixedSobolevJet (d + 4) 2 mode) (hs : IsMixedSobolevJet (d + 2) 2 source)
    (image : ∀ y, I (mixedPointValue form 0 y) = mixedPointValue mode 0 y) {ζ μ shift r : ℝ}
    {Θ : F} {w : Phys → H} {pair : Phys → H → ℂ}
    (read : ∀ y ∈ ball (0 : Phys) r, ∀ v : F,
      pair y (I v) = inner ℂ Θ v + inner ℂ (w y) (I v) - shift * inner ℂ (I Θ) (I v))
    {φ ψ : Phys → ℝ} (supp : tsupport φ ⊆ ball 0 r)
    (eq : ∫ y, ψ y • inner ℂ (I Θ) (Real.exp (-ζ * ‖y‖) • traceJet mode [] [] (0, y)) =
      ∫ y, φ y • (inner ℂ (I Θ) (Real.exp (-ζ * ‖y‖) • traceForcing μ mode source (0, y)) -
        pair y (Real.exp (-ζ * ‖y‖) • traceJet mode [] [] (0, y)))) :
    ∫ y, ψ y • (((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) * inner ℂ (I Θ) (mixedPointValue mode 0 y)) =
      ∫ y, φ y • (axisSource mode source ζ μ shift (I Θ) w y -
        ((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) * inner ℂ Θ (mixedPointValue form 0 y)) := by
  have value : ∀ᵐ y ∂(volume : Measure Phys),
      traceJet mode [] [] (0, y) = mixedPointValue mode 0 y := by
    filter_upwards [(mixedPointValue_continuous_ae (by omega) (by norm_num) hm 0).2] with y h
    simp only [traceJet, List.append_nil, h]
  refine Eq.trans (integral_congr_ae ?_) (eq.trans (integral_congr_ae ?_))
  · filter_upwards [value] with y h
    rw [h, ← Complex.coe_smul (Real.exp (-ζ * ‖y‖)), inner_smul_right]
  · filter_upwards [value, traceForcing_axis_ae μ hm hs] with y h h'
    by_cases hy : y ∈ ball (0 : Phys) r
    · have e : Real.exp (-ζ * ‖y‖) • mixedPointValue mode 0 y =
          I (((Real.exp (-ζ * ‖y‖) : ℝ) : ℂ) • mixedPointValue form 0 y) := by
        rw [map_smul, image, Complex.coe_smul]
      rw [h, h', e, read y hy, ← Complex.coe_smul (Real.exp (-ζ * ‖y‖)), inner_smul_right,
        inner_smul_right, map_smul, image, inner_smul_right, inner_smul_right, axisSource]
      congr 1
      ring
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (supp h), zero_smul, zero_smul]

end ThermalCrystals.Ground
