module

public import ThermalCrystals.Ground.HilbertSobolevJet
public import ThermalCrystals.Ground.SobolevTraceMixed
public import ThermalCrystals.Ground.TwoTagLiftedForms
public import ThermalCrystals.Ground.GaussianCutoffLimit

/-!
# Removing the cusp with an exponential factor

The function `e^{-μ|y|}` removes the singularity `1/|y|` from a Laplacian in dimension `n ≥ 3`.
For a function `u` with two weak derivatives in `L²`, the function
`e^{-μ|y|} (-½Δ + μ ∂_r - μ²/2) u` is equal, in the weak sense, to
`(-½Δ - μ (n - 1) / (2|y|)) (e^{-μ|y|} u)` (`cusp_gauge`, and `cusp_gauge_two` for functions of
two variables).
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace ThermalCrystals.Ground

namespace CuspGauge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ## The identity for the smoothed radius -/

section Smoothed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (ρ : E →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- The radius smoothed at scale `ε`. -/
def radius (ε : ℝ) (z : E) : ℝ := Real.sqrt (‖ρ z‖ ^ 2 + ε ^ 2)

theorem radius_pos {ε : ℝ} (hε : 0 < ε) (z : E) : 0 < radius ρ ε z :=
  Real.sqrt_pos.2 (by positivity)

theorem norm_le_radius (ε : ℝ) (z : E) : ‖ρ z‖ ≤ radius ρ ε z :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem radius_le {ε : ℝ} (hε : 0 ≤ ε) (z : E) : radius ρ ε z ≤ ‖ρ z‖ + ε := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (norm_nonneg _) hε, ?_⟩
  nlinarith [norm_nonneg (ρ z), mul_nonneg (norm_nonneg (ρ z)) hε]

theorem contDiff_radius {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (radius ρ ε) :=
  (((contDiff_norm_sq ℝ).comp ρ.contDiff).add contDiff_const).sqrt fun z =>
    (show (0:ℝ) < ‖ρ z‖ ^ 2 + ε ^ 2 by positivity).ne'

theorem fderiv_radius {ε : ℝ} (hε : 0 < ε) (z e : E) {j : Fin n}
    (he : ρ e = EuclideanSpace.single j 1) :
    fderiv ℝ (radius ρ ε) z e = ρ z j / radius ρ ε z := by
  have inner : HasFDerivAt (fun z => ‖ρ z‖ ^ 2 + ε ^ 2)
      (2 • (innerSL ℝ (ρ z)).comp ρ) z := ρ.hasFDerivAt.norm_sq.add_const _
  have root := inner.sqrt (show (0:ℝ) < ‖ρ z‖ ^ 2 + ε ^ 2 by positivity).ne'
  change fderiv ℝ (fun z => Real.sqrt (‖ρ z‖ ^ 2 + ε ^ 2)) z e = _
  rw [root.fderiv]
  change (1 / (2 * radius ρ ε z)) • (2 • ⟪ρ z, ρ e⟫_ℝ) = _
  rw [he, EuclideanSpace.inner_single_right]
  have := (radius_pos ρ hε z).ne'
  simp only [one_mul, conj_trivial, smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

/-- The second derivative of `Φ` along `e`. -/
def secondDirDeriv (Φ : E → ℝ) (e z : E) : ℝ := fderiv ℝ (fun z => fderiv ℝ Φ z e) z e

theorem contDiff_dir {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (e : E) :
    ContDiff ℝ ∞ fun z => fderiv ℝ Φ z e :=
  (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem continuous_second {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (e : E) :
    Continuous (secondDirDeriv Φ e) := (contDiff_dir (contDiff_dir hΦ e) e).continuous

/-- A factor that is constant in one direction passes through the second derivative. -/
theorem second_mul_flat {Φ g : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hg : ContDiff ℝ ∞ g) {v : E}
    (flat : ∀ z, fderiv ℝ g z v = 0) (z : E) :
    secondDirDeriv (fun z => Φ z * g z) v z = secondDirDeriv Φ v z * g z := by
  have first : (fun z => fderiv ℝ (fun z => Φ z * g z) z v) =
      fun z => fderiv ℝ Φ z v * g z := by
    funext z
    rw [fderiv_fun_mul (hΦ.differentiable (by simp) z) (hg.differentiable (by simp) z)]
    simp only [_root_.add_apply, _root_.smul_apply, flat z, smul_eq_mul, mul_zero, zero_add,
      mul_comm]
  unfold secondDirDeriv
  rw [first, fderiv_fun_mul ((contDiff_dir hΦ v).differentiable (by simp) z)
    (hg.differentiable (by simp) z)]
  simp only [_root_.add_apply, _root_.smul_apply, flat z, smul_eq_mul, zero_mul, zero_add,
    mul_comm]

/-- A smoothed exponential weight is constant along the kernel of its map. -/
theorem fderiv_exp_radius_of_kernel {ε : ℝ} (hε : 0 < ε) (c : ℝ) {v : E} (hv : ρ v = 0) (z : E) :
    fderiv ℝ (fun z => Real.exp (c * radius ρ ε z)) z v = 0 := by
  have inner : HasFDerivAt (fun z => ‖ρ z‖ ^ 2 + ε ^ 2)
      (2 • (innerSL ℝ (ρ z)).comp ρ) z := ρ.hasFDerivAt.norm_sq.add_const _
  have root := inner.sqrt (show (0:ℝ) < ‖ρ z‖ ^ 2 + ε ^ 2 by positivity).ne'
  have all := (root.const_mul c).exp
  change fderiv ℝ (fun z => Real.exp (c * Real.sqrt (‖ρ z‖ ^ 2 + ε ^ 2))) z v = 0
  rw [all.fderiv]
  have zero : (2 • (innerSL ℝ (ρ z)).comp ρ) v = 0 := by
    change 2 • ⟪ρ z, ρ v⟫_ℝ = 0
    rw [hv, inner_zero_right, smul_zero]
  simp only [_root_.smul_apply, zero, smul_zero]

variable [MeasurableSpace E] [BorelSpace E] {μm : Measure E} [IsLocallyFiniteMeasure μm]

theorem integrable_test {θ : E → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ) {f : E → H}
    (hf : MemLp f 2 μm) : Integrable (fun z => θ z • f z) μm :=
  (hf.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport hθ hc

/-- The identity with `|y|` replaced by `√(|y|² + ε²)`, for `ε > 0`. -/
theorem cusp_gauge_smoothed {u : E → H} {g h : Fin n → E → H} {e : Fin n → E}
    (he : ∀ j, ρ (e j) = EuclideanSpace.single j 1) (hu : MemLp u 2 μm)
    (hg : ∀ j, MemLp (g j) 2 μm) (hh : ∀ j, MemLp (h j) 2 μm)
    (weak1 : ∀ j, ∀ θ : E → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ z, fderiv ℝ θ z (e j) • u z ∂μm = -∫ z, θ z • g j z ∂μm)
    (weak2 : ∀ j, ∀ θ : E → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      ∫ z, fderiv ℝ θ z (e j) • g j z ∂μm = -∫ z, θ z • h j z ∂μm)
    {Φ : E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    ∫ z, (Φ z * Real.exp (-μ * radius ρ ε z)) •
        (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, (ρ z j / radius ρ ε z) • g j z -
          (μ ^ 2 / 2) • u z) ∂μm =
      ∫ z, (Real.exp (-μ * radius ρ ε z) * (-(1/2:ℝ) * ∑ j, secondDirDeriv Φ (e j) z -
        μ ^ 2 / 2 * Φ z * (1 - ‖ρ z‖ ^ 2 / radius ρ ε z ^ 2) -
        μ / 2 * Φ z * (n / radius ρ ε z - ‖ρ z‖ ^ 2 / radius ρ ε z ^ 3))) • u z ∂μm := by
  set q : E → ℝ := radius ρ ε with hq
  have q0 (z : E) : q z ≠ 0 := (radius_pos ρ hε z).ne'
  have qs : ContDiff ℝ ∞ q := contDiff_radius ρ hε
  set X : E → ℝ := fun z => Real.exp (-μ * q z) with hX
  have Xs : ContDiff ℝ ∞ X := (contDiff_const.mul qs).exp
  have coord (j : Fin n) : ContDiff ℝ ∞ fun z => ρ z j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp ρ.contDiff
  have ds (j : Fin n) : ContDiff ℝ ∞ fun z => ρ z j / q z := (coord j).div qs q0
  set W : E → ℝ := fun z => Φ z * X z with hW
  have Ws : ContDiff ℝ ∞ W := hΦ.mul Xs
  have Wc : HasCompactSupport W := hc.mul_right
  set B : Fin n → E → ℝ := fun j z => X z * fderiv ℝ Φ z (e j) with hB
  set C : Fin n → E → ℝ := fun j z => W z * (ρ z j / q z) with hC
  have Bs (j : Fin n) : ContDiff ℝ ∞ (B j) := Xs.mul (contDiff_dir hΦ _)
  have Bc (j : Fin n) : HasCompactSupport (B j) := (hc.fderiv_apply ℝ (e j)).mul_left
  have Cs (j : Fin n) : ContDiff ℝ ∞ (C j) := Ws.mul (ds j)
  have Cc (j : Fin n) : HasCompactSupport (C j) := Wc.mul_right
  have dq (j : Fin n) (z : E) : HasFDerivAt q (fderiv ℝ q z) z :=
    (qs.differentiable (by simp) z).hasFDerivAt
  have dX (j : Fin n) (z : E) : fderiv ℝ X z (e j) = -μ * (ρ z j / q z) * X z := by
    have hx : HasFDerivAt X (Real.exp (-μ * q z) • (-μ) • fderiv ℝ q z) z :=
      ((dq j z).const_mul (-μ)).exp
    rw [hx.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [hq, fderiv_radius ρ hε z (e j) (he j), ← hq]
    simp only [hX]
    ring
  have dW (j : Fin n) (z : E) :
      fderiv ℝ W z (e j) = B j z - μ * (W z * (ρ z j / q z)) := by
    rw [hW, fderiv_fun_mul (hΦ.differentiable (by simp) z) (Xs.differentiable (by simp) z)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dX j z, hB]
    ring
  have dB (j : Fin n) (z : E) : fderiv ℝ (B j) z (e j) =
      X z * (secondDirDeriv Φ (e j) z - μ * (ρ z j / q z) * fderiv ℝ Φ z (e j)) := by
    rw [hB, fderiv_fun_mul (Xs.differentiable (by simp) z)
      ((contDiff_dir hΦ (e j)).differentiable (by simp) z)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dX j z, secondDirDeriv]
    ring
  have dquot (j : Fin n) (z : E) :
      fderiv ℝ (fun z => ρ z j / q z) z (e j) = 1 / q z - (ρ z j) ^ 2 / q z ^ 3 := by
    have top : HasFDerivAt (fun z => ρ z j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp ρ) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp ρ).hasFDerivAt
    have quot : HasFDerivAt (fun z => ρ z j / q z)
        (ρ z j • (-(q z ^ 2)⁻¹) • fderiv ℝ q z +
          (q z)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) j).comp ρ) z := by
      simp only [div_eq_mul_inv]
      exact top.mul ((hasDerivAt_inv (q0 z)).comp_hasFDerivAt z (dq j z))
    rw [quot.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    rw [he, hq, fderiv_radius ρ hε z (e j) (he j), ← hq]
    have one : (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single j (1:ℝ)) = 1 := by
      simp
    rw [one]
    have := q0 z
    field_simp
    ring
  have dC (j : Fin n) (z : E) : fderiv ℝ (C j) z (e j) =
      (B j z - μ * (W z * (ρ z j / q z))) * (ρ z j / q z) +
        W z * (1 / q z - (ρ z j) ^ 2 / q z ^ 3) := by
    rw [hC, fderiv_fun_mul (Ws.differentiable (by simp) z) ((ds j).differentiable (by simp) z)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dW j z, dquot j z]
    ring
  -- each direction
  set K : Fin n → E → ℝ := fun j z => -(1/2:ℝ) * fderiv ℝ (B j) z (e j) -
    μ / 2 * fderiv ℝ (C j) z (e j) with hK
  have dBc (j : Fin n) : Continuous fun z => fderiv ℝ (B j) z (e j) :=
    (contDiff_dir (Bs j) (e j)).continuous
  have dCc (j : Fin n) : Continuous fun z => fderiv ℝ (C j) z (e j) :=
    (contDiff_dir (Cs j) (e j)).continuous
  have iB (j : Fin n) : Integrable (fun z => fderiv ℝ (B j) z (e j) • u z) μm :=
    integrable_test (dBc j) ((Bc j).fderiv_apply ℝ (e j)) hu
  have iC (j : Fin n) : Integrable (fun z => fderiv ℝ (C j) z (e j) • u z) μm :=
    integrable_test (dCc j) ((Cc j).fderiv_apply ℝ (e j)) hu
  have iK (j : Fin n) : Integrable (fun z => K j z • u z) μm := by
    have e1 : (fun z => K j z • u z) = fun z => -(1/2:ℝ) • (fderiv ℝ (B j) z (e j) • u z) -
        (μ / 2) • (fderiv ℝ (C j) z (e j) • u z) := by
      funext z
      simp only [hK, sub_smul, mul_smul]
    rw [e1]
    exact ((iB j).smul _).sub ((iC j).smul _)
  have i1 (j : Fin n) : Integrable (fun z => W z • h j z) μm :=
    integrable_test Ws.continuous Wc (hh j)
  have i2 (j : Fin n) : Integrable (fun z => C j z • g j z) μm :=
    integrable_test (Cs j).continuous (Cc j) (hg j)
  have each (j : Fin n) : -(1/2:ℝ) • ∫ z, W z • h j z ∂μm + μ • ∫ z, C j z • g j z ∂μm =
      ∫ z, K j z • u z ∂μm := by
    have iBg : Integrable (fun z => B j z • g j z) μm :=
      integrable_test (Bs j).continuous (Bc j) (hg j)
    have A := weak2 j W Ws Wc
    have μC : Integrable (fun z => μ • (C j z • g j z)) μm := (i2 j).smul μ
    have split : ∫ z, fderiv ℝ W z (e j) • g j z ∂μm =
        ∫ z, B j z • g j z ∂μm - μ • ∫ z, C j z • g j z ∂μm := by
      rw [← integral_smul, ← integral_sub iBg μC]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [dW j z, hC, sub_smul, mul_smul]
    have B' := weak1 j (B j) (Bs j) (Bc j)
    have C' := weak1 j (C j) (Cs j) (Cc j)
    have Bg : ∫ z, B j z • g j z ∂μm = -∫ z, fderiv ℝ (B j) z (e j) • u z ∂μm := by
      rw [B', neg_neg]
    have Cg : ∫ z, C j z • g j z ∂μm = -∫ z, fderiv ℝ (C j) z (e j) • u z ∂μm := by
      rw [C', neg_neg]
    have Wh : ∫ z, W z • h j z ∂μm = -∫ z, fderiv ℝ W z (e j) • g j z ∂μm := by
      rw [A, neg_neg]
    have right : ∫ z, K j z • u z ∂μm = -(1/2:ℝ) • ∫ z, fderiv ℝ (B j) z (e j) • u z ∂μm -
        (μ / 2) • ∫ z, fderiv ℝ (C j) z (e j) • u z ∂μm := by
      have a : Integrable (fun z => -(1/2:ℝ) • (fderiv ℝ (B j) z (e j) • u z)) μm :=
        (iB j).smul _
      have b : Integrable (fun z => (μ / 2) • (fderiv ℝ (C j) z (e j) • u z)) μm :=
        (iC j).smul _
      rw [← integral_smul, ← integral_smul, ← integral_sub a b]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only [hK, sub_smul, mul_smul]
    rw [Wh, split, Bg, Cg, right]
    module
  have iu : Integrable (fun z => W z • u z) μm := integrable_test Ws.continuous Wc hu
  have left : ∫ z, W z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, (ρ z j / q z) • g j z -
      (μ ^ 2 / 2) • u z) ∂μm =
      ∑ j, (-(1/2:ℝ) • ∫ z, W z • h j z ∂μm + μ • ∫ z, C j z • g j z ∂μm) -
        (μ ^ 2 / 2) • ∫ z, W z • u z ∂μm := by
    have a1 (j : Fin n) : Integrable (fun z => -(1/2:ℝ) • (W z • h j z)) μm := (i1 j).smul _
    have a2 (j : Fin n) : Integrable (fun z => μ • (C j z • g j z)) μm := (i2 j).smul _
    have i3 (j : Fin n) : Integrable
        (fun z => -(1/2:ℝ) • (W z • h j z) + μ • (C j z • g j z)) μm := (a1 j).add (a2 j)
    have i4 : Integrable (fun z => (μ ^ 2 / 2) • (W z • u z)) μm := iu.smul _
    have i5 : Integrable (fun z => ∑ j, (-(1/2:ℝ) • (W z • h j z) + μ • (C j z • g j z))) μm :=
      integrable_finsetSum _ fun j _ => i3 j
    have pt (z : E) : W z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, (ρ z j / q z) • g j z -
        (μ ^ 2 / 2) • u z) =
        ∑ j, (-(1/2:ℝ) • (W z • h j z) + μ • (C j z • g j z)) -
          (μ ^ 2 / 2) • (W z • u z) := by
      simp only [hC, Finset.sum_add_distrib, ← Finset.smul_sum, smul_sub, smul_add, mul_smul]
      rw [smul_comm (W z) (-(1/2:ℝ)), smul_comm (W z) μ, smul_comm (W z) (μ ^ 2 / 2),
        Finset.smul_sum, Finset.smul_sum]
    simp only [pt]
    rw [integral_sub i5 i4, integral_finsetSum _ fun j _ => i3 j, integral_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (a1 j) (a2 j), integral_smul, integral_smul]
  have total : ∑ j, ∫ z, K j z • u z ∂μm - (μ ^ 2 / 2) • ∫ z, W z • u z ∂μm =
      ∫ z, (∑ j, K j z - μ ^ 2 / 2 * W z) • u z ∂μm := by
    have a : Integrable (fun z => ∑ j, K j z • u z) μm := integrable_finsetSum _ fun j _ => iK j
    have b : Integrable (fun z => (μ ^ 2 / 2) • (W z • u z)) μm := iu.smul _
    rw [← integral_finsetSum _ fun j _ => iK j, ← integral_smul, ← integral_sub a b]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [sub_smul, Finset.sum_smul, mul_smul]
  change ∫ z, W z • _ ∂μm = _
  rw [left, Finset.sum_congr rfl fun j _ => each j, total]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have squares : ∑ j, (ρ z j) ^ 2 = ‖ρ z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have value (j : Fin n) : K j z = X z * (-(1/2:ℝ) * secondDirDeriv Φ (e j) z +
      μ ^ 2 / 2 * Φ z / q z ^ 2 * (ρ z j) ^ 2 - μ / 2 * Φ z / q z +
      μ / 2 * Φ z / q z ^ 3 * (ρ z j) ^ 2) := by
    simp only [hK]
    rw [dB j z, dC j z]
    simp only [hB, hW]
    have := q0 z
    field_simp
    ring
  have sum : ∑ j, K j z - μ ^ 2 / 2 * W z = X z * (-(1/2:ℝ) * ∑ j, secondDirDeriv Φ (e j) z -
      μ ^ 2 / 2 * Φ z * (1 - ‖ρ z‖ ^ 2 / q z ^ 2) -
      μ / 2 * Φ z * (n / q z - ‖ρ z‖ ^ 2 / q z ^ 3)) := by
    simp only [value, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, squares, hW]
    ring
  exact congrArg (· • u z) sum

end Smoothed

/-! ## Removing the smoothing -/

theorem scale_pos (k : ℕ) : 0 < cutoffScale k := by
  unfold cutoffScale
  positivity

theorem scale_le_one (k : ℕ) : cutoffScale k ≤ 1 := by
  unfold cutoffScale
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))

theorem tendsto_scale : Tendsto cutoffScale atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simp only [one_div] at h
  exact h

section Radius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (ρ : E →L[ℝ] EuclideanSpace ℝ (Fin n))

theorem tendsto_radius (z : E) : Tendsto (fun k => radius ρ (cutoffScale k) z) atTop (𝓝 ‖ρ z‖) := by
  have h := ((tendsto_scale.pow 2).const_add (‖ρ z‖ ^ 2)).sqrt
  rwa [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)] at h

theorem exp_radius_le (μ : ℝ) (k : ℕ) (z : E) :
    Real.exp (-μ * radius ρ (cutoffScale k) z) ≤ Real.exp (|μ| * (‖ρ z‖ + 1)) := by
  refine Real.exp_le_exp.2 ?_
  have r0 := (radius_pos ρ (scale_pos k) z).le
  have r1 := (radius_le ρ (scale_pos k).le z).trans (add_le_add le_rfl (scale_le_one k))
  calc -μ * radius ρ (cutoffScale k) z ≤ |μ| * radius ρ (cutoffScale k) z :=
        mul_le_mul_of_nonneg_right (neg_le_abs μ) r0
    _ ≤ |μ| * (‖ρ z‖ + 1) := mul_le_mul_of_nonneg_left r1 (abs_nonneg _)

/-- The terms of order zero in the identity for `√(|y|² + ε²)`. -/
def smoothedPotential (μ : ℝ) (k : ℕ) (z : E) : ℝ :=
  μ ^ 2 / 2 * (1 - ‖ρ z‖ ^ 2 / radius ρ (cutoffScale k) z ^ 2) +
    μ / 2 * (n / radius ρ (cutoffScale k) z - ‖ρ z‖ ^ 2 / radius ρ (cutoffScale k) z ^ 3)

theorem tendsto_rest (μ : ℝ) {z : E} (hz : ρ z ≠ 0) :
    Tendsto (fun k => smoothedPotential ρ μ k z) atTop (𝓝 (μ * (n - 1) / (2 * ‖ρ z‖))) := by
  have r0 : ‖ρ z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  have q := tendsto_radius ρ z
  have a := (tendsto_const_nhds (x := ‖ρ z‖ ^ 2)).div (q.pow 2) (pow_ne_zero 2 r0)
  have b := (tendsto_const_nhds (x := (n:ℝ))).div q r0
  have c := (tendsto_const_nhds (x := ‖ρ z‖ ^ 2)).div (q.pow 3) (pow_ne_zero 3 r0)
  have h := ((a.const_sub 1).const_mul (μ ^ 2 / 2)).add ((b.sub c).const_mul (μ / 2))
  have e : μ ^ 2 / 2 * (1 - ‖ρ z‖ ^ 2 / ‖ρ z‖ ^ 2) +
      μ / 2 * (n / ‖ρ z‖ - ‖ρ z‖ ^ 2 / ‖ρ z‖ ^ 3) = μ * (n - 1) / (2 * ‖ρ z‖) := by
    field_simp
    ring
  rw [e] at h
  exact h

theorem abs_rest_le (μ : ℝ) (k : ℕ) {z : E} (hz : ρ z ≠ 0) :
    |smoothedPotential ρ μ k z| ≤ μ ^ 2 / 2 + |μ| / 2 * n * ‖ρ z‖⁻¹ := by
  have r0 : 0 < ‖ρ z‖ := norm_pos_iff.2 hz
  set q := radius ρ (cutoffScale k) z with hq
  have q0 : 0 < q := radius_pos ρ (scale_pos k) z
  have le : ‖ρ z‖ ≤ q := norm_le_radius ρ _ z
  have ratio : ‖ρ z‖ ^ 2 / q ^ 2 ≤ 1 :=
    (div_le_one (pow_pos q0 2)).2 (pow_le_pow_left₀ (norm_nonneg _) le 2)
  have a : |1 - ‖ρ z‖ ^ 2 / q ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 ratio)]
    exact sub_le_self _ (by positivity)
  have split : n / q - ‖ρ z‖ ^ 2 / q ^ 3 = (n - ‖ρ z‖ ^ 2 / q ^ 2) / q := by
    field_simp
  have b : |n / q - ‖ρ z‖ ^ 2 / q ^ 3| ≤ n * ‖ρ z‖⁻¹ := by
    have big : ‖ρ z‖ ^ 2 / q ^ 2 ≤ n := by
      refine ratio.trans (Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun h => hz ?_))
      subst h
      exact Subsingleton.elim _ _
    rw [split, abs_of_nonneg (div_nonneg (sub_nonneg.2 big) q0.le), ← div_eq_mul_inv]
    exact div_le_div₀ (Nat.cast_nonneg _) (sub_le_self _ (by positivity)) r0 le
  unfold smoothedPotential
  rw [← hq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ μ ^ 2 / 2)]
    exact mul_le_of_le_one_right (by positivity) a
  · rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_assoc (|μ| / 2)]
    exact mul_le_mul_of_nonneg_left b (by positivity)

end Radius

/-- The inverse radius is square integrable on balls in dimension at least three. -/
theorem memLp_inv_norm {n : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    MemLp ((ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun y => ‖y‖⁻¹) 2 volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have meas : Measurable fun y : EuclideanSpace ℝ (Fin n) => ‖y‖⁻¹ := measurable_norm.inv
  refine (memLp_two_iff_integrable_sq_norm
    (meas.indicator measurableSet_ball).aestronglyMeasurable).2 ?_
  have e : (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖(ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun y => ‖y‖⁻¹) y‖ ^ 2) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun y => (fun r : ℝ => r⁻¹ ^ 2) ‖y‖ := by
    funext y
    by_cases h : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · simp only [indicator_of_mem h, norm_inv, norm_norm]
    · simp only [indicator_of_notMem h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
  rw [e, integrable_indicator_iff measurableSet_ball,
    integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (f := fun r : ℝ => r⁻¹ ^ 2), finrank_euclideanSpace_fin]
  have poly : IntegrableOn (fun r : ℝ => r ^ (n - 3)) (Ioo 0 R) :=
    ((continuous_pow (n - 3)).integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self
  refine poly.congr_fun (fun r hr => ?_) measurableSet_Ioo
  have r0 : r ≠ 0 := hr.1.ne'
  have split : n - 1 = (n - 3) + 2 := by omega
  rw [smul_eq_mul, split, pow_add, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 r0),
    mul_one]

theorem ae_ne_origin {n : ℕ} (hn : 3 ≤ n) :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ae_iff]
  simp

/-- The Laplacian in some of the variables as a sum of second derivatives on the whole space. -/
theorem coordinateLaplacian_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (ι : EuclideanSpace ℝ (Fin n) →L[ℝ] E) (a : E) {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordinateLaplacian (fun X => φ (ι X + a)) x =
      ∑ j, secondDirDeriv φ (ι (EuclideanSpace.single j 1)) (ι x + a) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1 with he
  have shift (G : E → ℝ) (hG : Differentiable ℝ G) (x : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun X => G (ι X + a)) x e = fderiv ℝ G (ι x + a) (ι e) := by
    have h := (hG (ι x + a)).hasFDerivAt.comp x (ι.hasFDerivAt.add_const a)
    change fderiv ℝ (G ∘ fun X => ι X + a) x e = _
    rw [h.fderiv]
    rfl
  have fs : ContDiff ℝ ∞ fun X => φ (ι X + a) := hφ.comp (ι.contDiff.add contDiff_const)
  have two : iteratedFDeriv ℝ 2 (fun X => φ (ι X + a)) x (fun _ => e) =
      fderiv ℝ (fun x => fderiv ℝ (fun X => φ (ι X + a)) x e) x e := by
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply
      ((fs.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (differentiableAt_const e)]
    simp
  have inner : (fun x => fderiv ℝ (fun X => φ (ι X + a)) x e) =
      fun x => (fun z => fderiv ℝ φ z (ι e)) (ι x + a) :=
    funext fun x => shift φ (hφ.differentiable (by simp)) x
  rw [two, inner]
  exact shift _ ((contDiff_dir hφ (ι e)).differentiable (by simp)) x

/-! ## The limits of the two sides -/

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μm : Measure E} {n : ℕ} (ρ : E →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- Dominated convergence for a scalar weight against a square-integrable function. -/
theorem tendsto_weighted {a : ℕ → E → ℝ} {b β : E → ℝ} (am : ∀ k, AEStronglyMeasurable (a k) μm)
    (β2 : MemLp β 2 μm) (bound : ∀ k, ∀ᵐ z ∂μm, |a k z| ≤ β z)
    (lim : ∀ᵐ z ∂μm, Tendsto (fun k => a k z) atTop (𝓝 (b z))) {f : E → H} (f2 : MemLp f 2 μm) :
    (∀ k, Integrable (fun z => a k z • f z) μm) ∧ Integrable (fun z => b z • f z) μm ∧
      Tendsto (fun k => ∫ z, a k z • f z ∂μm) atTop (𝓝 (∫ z, b z • f z ∂μm)) := by
  have D : Integrable (fun z => β z * ‖f z‖) μm := MemLp.integrable_mul β2 f2.norm
  have le (k : ℕ) : ∀ᵐ z ∂μm, ‖a k z • f z‖ ≤ β z * ‖f z‖ := by
    filter_upwards [bound k] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have meas (k : ℕ) : AEStronglyMeasurable (fun z => a k z • f z) μm :=
    (am k).smul f2.aestronglyMeasurable
  have point : ∀ᵐ z ∂μm, Tendsto (fun k => a k z • f z) atTop (𝓝 (b z • f z)) :=
    lim.mono fun z hz => hz.smul_const (f z)
  have top : ∀ᵐ z ∂μm, ‖b z • f z‖ ≤ β z * ‖f z‖ := by
    filter_upwards [point, ae_all_iff.2 le] with z h1 h2
    exact le_of_tendsto' h1.norm h2
  exact ⟨fun k => D.mono' (meas k) (le k),
    D.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas point) top,
    tendsto_integral_of_dominated_convergence _ meas D le point⟩

theorem measurable_radius {ε : ℝ} (hε : 0 < ε) : Measurable fun z => radius ρ ε z :=
  (contDiff_radius ρ hε).continuous.measurable

/-- The left side of the identity converges as `ε → 0`. -/
theorem tendsto_left {w : ℕ → E → ℝ} {w' β : E → ℝ} (wm : ∀ k, Measurable (w k))
    (β2 : MemLp β 2 μm) (bound : ∀ k z, |w k z| ≤ β z)
    (lim : ∀ z, Tendsto (fun k => w k z) atTop (𝓝 (w' z))) (ne : ∀ᵐ z ∂μm, ρ z ≠ 0)
    {u : E → H} {g h : Fin n → E → H} (u2 : MemLp u 2 μm) (g2 : ∀ j, MemLp (g j) 2 μm)
    (h2 : ∀ j, MemLp (h j) 2 μm) (μ : ℝ) :
    (∀ k, Integrable (fun z => w k z • (-(1/2:ℝ) • ∑ j, h j z +
        μ • ∑ j, (ρ z j / radius ρ (cutoffScale k) z) • g j z - (μ ^ 2 / 2) • u z)) μm) ∧
      Integrable (fun z => w' z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, (ρ z j / ‖ρ z‖) • g j z -
        (μ ^ 2 / 2) • u z)) μm ∧
      Tendsto (fun k => ∫ z, w k z • (-(1/2:ℝ) • ∑ j, h j z +
          μ • ∑ j, (ρ z j / radius ρ (cutoffScale k) z) • g j z - (μ ^ 2 / 2) • u z) ∂μm) atTop
        (𝓝 (∫ z, w' z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, (ρ z j / ‖ρ z‖) • g j z -
          (μ ^ 2 / 2) • u z) ∂μm)) := by
  have term {c : ℕ → E → ℝ} {c' : E → ℝ} {M : ℝ} (M0 : 0 ≤ M) (cm : ∀ k, Measurable (c k))
      (cb : ∀ k z, |c k z| ≤ M) (cl : ∀ᵐ z ∂μm, Tendsto (fun k => c k z) atTop (𝓝 (c' z)))
      {f : E → H} (f2 : MemLp f 2 μm) :
      (∀ k, Integrable (fun z => (w k z * c k z) • f z) μm) ∧
        Integrable (fun z => (w' z * c' z) • f z) μm ∧
        Tendsto (fun k => ∫ z, (w k z * c k z) • f z ∂μm) atTop
          (𝓝 (∫ z, (w' z * c' z) • f z ∂μm)) := by
    refine tendsto_weighted (β := fun z => M * β z)
      (fun k => ((wm k).mul (cm k)).aestronglyMeasurable) (β2.const_mul M)
      (fun k => .of_forall fun z => ?_) (cl.mono fun z hz => (lim z).mul hz) f2
    change |w k z * c k z| ≤ M * β z
    rw [abs_mul, mul_comm M]
    exact mul_le_mul (bound k z) (cb k z) (abs_nonneg _) ((abs_nonneg _).trans (bound k z))
  have A (j : Fin n) := term (c := fun _ _ => -(1/2:ℝ)) (c' := fun _ => -(1/2:ℝ))
    (abs_nonneg (-(1/2:ℝ))) (fun _ => measurable_const) (fun _ _ => le_rfl)
    (.of_forall fun _ => tendsto_const_nhds) (h2 j)
  have ratio (j : Fin n) (k : ℕ) (z : E) : |ρ z j / radius ρ (cutoffScale k) z| ≤ 1 := by
    have q0 := radius_pos ρ (scale_pos k) z
    rw [abs_div, abs_of_pos q0]
    exact div_le_one_of_le₀ ((PiLp.norm_apply_le (ρ z) j).trans (norm_le_radius ρ _ z)) q0.le
  have coord (j : Fin n) : Measurable fun z => ρ z j :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp ρ.continuous).measurable
  have B (j : Fin n) := term (c := fun k z => μ * (ρ z j / radius ρ (cutoffScale k) z))
    (c' := fun z => μ * (ρ z j / ‖ρ z‖)) (M := |μ|) (abs_nonneg μ)
    (fun k => ((coord j).div (measurable_radius ρ (scale_pos k))).const_mul μ)
    (fun k z => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (ratio j k z))
    (ne.mono fun z hz => (tendsto_const_nhds.div (tendsto_radius ρ z)
      (norm_ne_zero_iff.2 hz)).const_mul μ) (g2 j)
  have C := term (c := fun _ _ => -(μ ^ 2 / 2)) (c' := fun _ => -(μ ^ 2 / 2))
    (abs_nonneg (-(μ ^ 2 / 2))) (fun _ => measurable_const) (fun _ _ => le_rfl)
    (.of_forall fun _ => tendsto_const_nhds) u2
  have expand (a : ℝ) (c : Fin n → ℝ) (z : E) :
      a • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, c j • g j z - (μ ^ 2 / 2) • u z) =
        ∑ j, (a * -(1/2:ℝ)) • h j z + ∑ j, (a * (μ * c j)) • g j z +
          (a * -(μ ^ 2 / 2)) • u z := by
    simp only [smul_sub, smul_add, smul_neg, Finset.smul_sum, smul_smul, mul_neg, neg_smul,
      ← sub_eq_add_neg]
  have total (a : E → ℝ) (c : Fin n → E → ℝ)
      (ih : ∀ j, Integrable (fun z => (a z * -(1/2:ℝ)) • h j z) μm)
      (ig : ∀ j, Integrable (fun z => (a z * (μ * c j z)) • g j z) μm)
      (iu : Integrable (fun z => (a z * -(μ ^ 2 / 2)) • u z) μm) :
      Integrable (fun z => a z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, c j z • g j z -
          (μ ^ 2 / 2) • u z)) μm ∧
        ∫ z, a z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, c j z • g j z - (μ ^ 2 / 2) • u z) ∂μm =
          ∑ j, ∫ z, (a z * -(1/2:ℝ)) • h j z ∂μm +
            ∑ j, ∫ z, (a z * (μ * c j z)) • g j z ∂μm +
            ∫ z, (a z * -(μ ^ 2 / 2)) • u z ∂μm := by
    have sh : Integrable (fun z => ∑ j, (a z * -(1/2:ℝ)) • h j z) μm :=
      integrable_finsetSum _ fun j _ => ih j
    have sg : Integrable (fun z => ∑ j, (a z * (μ * c j z)) • g j z) μm :=
      integrable_finsetSum _ fun j _ => ig j
    have shg : Integrable (fun z => ∑ j, (a z * -(1/2:ℝ)) • h j z +
        ∑ j, (a z * (μ * c j z)) • g j z) μm := sh.add sg
    have all : Integrable (fun z => ∑ j, (a z * -(1/2:ℝ)) • h j z +
        ∑ j, (a z * (μ * c j z)) • g j z + (a z * -(μ ^ 2 / 2)) • u z) μm := shg.add iu
    have pt : (fun z => a z • (-(1/2:ℝ) • ∑ j, h j z + μ • ∑ j, c j z • g j z -
        (μ ^ 2 / 2) • u z)) = fun z => ∑ j, (a z * -(1/2:ℝ)) • h j z +
        ∑ j, (a z * (μ * c j z)) • g j z + (a z * -(μ ^ 2 / 2)) • u z :=
      funext fun z => expand (a z) (fun j => c j z) z
    rw [pt]
    refine ⟨all, ?_⟩
    rw [integral_add shg iu, integral_add sh sg, integral_finsetSum _ fun j _ => ih j,
      integral_finsetSum _ fun j _ => ig j]
  have at_k (k : ℕ) := total (w k) (fun j z => ρ z j / radius ρ (cutoffScale k) z)
    (fun j => (A j).1 k) (fun j => (B j).1 k) (C.1 k)
  have at_top := total w' (fun j z => ρ z j / ‖ρ z‖) (fun j => (A j).2.1) (fun j => (B j).2.1)
    C.2.1
  refine ⟨fun k => (at_k k).1, at_top.1, ?_⟩
  rw [at_top.2]
  refine Tendsto.congr (fun k => ((at_k k).2).symm) ?_
  exact ((tendsto_finsetSum _ fun j _ => (A j).2.2).add
    (tendsto_finsetSum _ fun j _ => (B j).2.2)).add C.2.2

/-- The right side of the identity converges as `ε → 0`. -/
theorem tendsto_potential {w : ℕ → E → ℝ} {w' B φ L v : E → ℝ} (wm : ∀ k, Measurable (w k))
    (bound : ∀ k z, |w k z| ≤ B z) (lim : ∀ z, Tendsto (fun k => w k z) atTop (𝓝 (w' z)))
    (Bc : Continuous B) (φc : Continuous φ) (φs : HasCompactSupport φ) (Lc : Continuous L)
    (Ls : HasCompactSupport L) [IsFiniteMeasureOnCompacts μm] (v2 : MemLp v 2 μm)
    (inv : ∀ z, |φ z| * ‖ρ z‖⁻¹ ≤ |φ z| * v z) (ne : ∀ᵐ z ∂μm, ρ z ≠ 0)
    {u : E → H} (u2 : MemLp u 2 μm) (μ : ℝ) :
    (∀ k, Integrable (fun z => (w k z * (-(1/2:ℝ) * L z - smoothedPotential ρ μ k z * φ z)) • u z) μm) ∧
      Integrable (fun z => (w' z * (-(1/2:ℝ) * L z - μ * (n - 1) / (2 * ‖ρ z‖) * φ z)) • u z)
        μm ∧
      Tendsto (fun k => ∫ z, (w k z * (-(1/2:ℝ) * L z - smoothedPotential ρ μ k z * φ z)) • u z ∂μm) atTop
        (𝓝 (∫ z, (w' z * (-(1/2:ℝ) * L z - μ * (n - 1) / (2 * ‖ρ z‖) * φ z)) • u z ∂μm)) := by
  have B0 (z : E) : 0 ≤ B z := (abs_nonneg _).trans (bound 0 z)
  set γ : E → ℝ := fun z => B z * (1/2 * |L z| + μ ^ 2 / 2 * |φ z|) with hγ
  set δ : E → ℝ := fun z => B z * (|μ| / 2 * n * |φ z|) with hδ
  have γ2 : MemLp γ 2 μm := by
    refine (show Continuous γ from Bc.mul ((continuous_const.mul Lc.abs).add
      (continuous_const.mul φc.abs))).memLp_of_hasCompactSupport ?_
    exact (((Ls.comp_left abs_zero).mul_left).add ((φs.comp_left abs_zero).mul_left)).mul_left
  have δv : MemLp (fun z => δ z * v z) 2 μm := by
    have δc : Continuous δ := Bc.mul (continuous_const.mul φc.abs)
    have δs : HasCompactSupport δ := ((φs.comp_left abs_zero).mul_left).mul_left
    obtain ⟨M, hM⟩ := δc.bounded_above_of_compact_support δs
    refine v2.of_le_mul (c := M) (δc.aestronglyMeasurable.mul v2.aestronglyMeasurable)
      (.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
  have coeff (k : ℕ) : Measurable fun z => smoothedPotential ρ μ k z := by
    have q := measurable_radius ρ (scale_pos k)
    have r : Measurable fun z => ‖ρ z‖ := ρ.continuous.norm.measurable
    exact ((measurable_const.sub ((r.pow_const 2).div (q.pow_const 2))).const_mul _).add
      (((measurable_const.div q).sub ((r.pow_const 2).div (q.pow_const 3))).const_mul _)
  refine tendsto_weighted (β := fun z => γ z + δ z * v z)
    (fun k => ((wm k).mul ((Lc.measurable.const_mul _).sub
      ((coeff k).mul φc.measurable))).aestronglyMeasurable) (γ2.add δv)
    (fun k => ne.mono fun z hz => ?_)
    (ne.mono fun z hz => (lim z).mul (((tendsto_rest ρ μ hz).mul_const (φ z)).const_sub _)) u2
  have rb := abs_rest_le ρ μ k hz
  have inner : |-(1/2:ℝ) * L z - smoothedPotential ρ μ k z * φ z| ≤
      1/2 * |L z| + μ ^ 2 / 2 * |φ z| + |μ| / 2 * n * (|φ z| * v z) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have b := mul_le_mul_of_nonneg_right rb (abs_nonneg (φ z))
    have c := mul_le_mul_of_nonneg_left (inv z) (show 0 ≤ |μ| / 2 * n by positivity)
    nlinarith
  change |w k z * (-(1/2:ℝ) * L z - smoothedPotential ρ μ k z * φ z)| ≤ γ z + δ z * v z
  rw [abs_mul]
  refine (mul_le_mul (bound k z) inner (abs_nonneg _) (B0 z)).trans_eq ?_
  simp only [hγ, hδ]
  ring

theorem compact_sum_second {φ : E → ℝ} (hc : HasCompactSupport φ) (e : Fin n → E) :
    HasCompactSupport fun z => ∑ j, secondDirDeriv φ (e j) z := by
  refine HasCompactSupport.of_support_subset_isCompact hc fun z hz => ?_
  by_contra out
  refine hz (Finset.sum_eq_zero fun j _ => ?_)
  have zero : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 out
  have first : (fun z => fderiv ℝ φ z (e j)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [zero.fderiv (𝕜 := ℝ)] with y hy
    rw [hy]
    simp
  unfold secondDirDeriv
  rw [first.fderiv_eq]
  simp

end Limits

end CuspGauge

open CuspGauge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem sum_single_smul' {n : ℕ} (j : Fin n) (g : Fin n → H) :
    ∑ k, (EuclideanSpace.single j (1:ℝ)) k • g k = g j := by
  simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **Removing the cusp in one variable.** -/
theorem cusp_gauge {n : ℕ} (hn : 3 ≤ n) (μ : ℝ)
    {J : List (Fin n) → EuclideanSpace ℝ (Fin n) → H} (hJ : IsHilbertSobolevJet 2 J)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ y, φ y • Real.exp (-μ * ‖y‖) • (-(1/2:ℝ) • ∑ j, J [j, j] y +
        μ • ∑ j, (y j / ‖y‖) • J [j] y - (μ ^ 2 / 2) • J [] y) =
      ∫ y, (-(1/2:ℝ) * coordinateLaplacian φ y - μ * (n - 1) / (2 * ‖y‖) * φ y) •
        Real.exp (-μ * ‖y‖) • J [] y := by
  let ρ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.id ℝ _
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j => EuclideanSpace.single j 1
  have u2 : MemLp (J []) 2 volume := hJ.memLp [] (by simp)
  have g2 (j : Fin n) : MemLp (J [j]) 2 volume := hJ.memLp [j] (by simp)
  have h2 (j : Fin n) : MemLp (J [j, j]) 2 volume := hJ.memLp [j, j] (by simp)
  have weak1 (j : Fin n) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hθc : HasCompactSupport θ) :
      ∫ z, fderiv ℝ θ z (e j) • J [] z = -∫ z, θ z • J [j] z := by
    have h := hJ.weak [] (by simp) θ hθ hθc (e j)
    simpa only [e, sum_single_smul' j fun k => J [k] _] using h
  have weak2 (j : Fin n) (θ : EuclideanSpace ℝ (Fin n) → ℝ) (hθ : ContDiff ℝ ∞ θ)
      (hθc : HasCompactSupport θ) :
      ∫ z, fderiv ℝ θ z (e j) • J [j] z = -∫ z, θ z • J [j, j] z := by
    have h := hJ.weak [j] (by simp) θ hθ hθc (e j)
    simpa only [e, sum_single_smul' j fun k => J [k, j] _] using h
  have smooth (k : ℕ) := cusp_gauge_smoothed (μm := volume) ρ (e := e) (fun j => rfl) u2 g2 h2 weak1 weak2
    hφ hc (scale_pos k) μ
  set B : EuclideanSpace ℝ (Fin n) → ℝ := fun y => Real.exp (|μ| * (‖y‖ + 1)) with hB
  have Bc : Continuous B := by fun_prop
  set w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k y => Real.exp (-μ * radius ρ (cutoffScale k) y) with hw
  have wm (k : ℕ) : Measurable (w k) :=
    ((measurable_radius ρ (scale_pos k)).const_mul (-μ)).exp
  have wb (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : |w k y| ≤ B y := by
    rw [hw, Real.abs_exp]
    exact exp_radius_le ρ μ k y
  have wl (y : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k => w k y) atTop (𝓝 (Real.exp (-μ * ‖y‖))) :=
    ((tendsto_radius ρ y).const_mul (-μ)).rexp
  have ne : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), ρ y ≠ 0 := ae_ne_origin hn
  -- the left side
  have β2 : MemLp (fun y => |φ y| * B y) 2 volume :=
    (hφ.continuous.abs.mul Bc).memLp_of_hasCompactSupport (hc.comp_left abs_zero).mul_right
  have left := (tendsto_left ρ (w := fun k y => φ y * w k y)
    (w' := fun y => φ y * Real.exp (-μ * ‖y‖)) (β := fun y => |φ y| * B y)
    (fun k => hφ.continuous.measurable.mul (wm k)) β2
    (fun k y => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (wb k y) (abs_nonneg _))
    (fun y => (wl y).const_mul (φ y)) ne u2 g2 h2 μ).2.2
  -- the right side
  have lap (y : EuclideanSpace ℝ (Fin n)) : coordinateLaplacian φ y = ∑ j, secondDirDeriv φ (e j) y := by
    have h := coordinateLaplacian_slice (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0
      hφ y
    simpa only [ContinuousLinearMap.id_apply, add_zero] using h
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  have inv (y : EuclideanSpace ℝ (Fin n)) : |φ y| * ‖ρ y‖⁻¹ ≤
      |φ y| * (ball 0 R).indicator (fun y => ‖y‖⁻¹) y := by
    by_cases h : y ∈ tsupport φ
    · rw [indicator_of_mem (hR h)]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport h, abs_zero, zero_mul, zero_mul]
  have right := (tendsto_potential ρ (w := w) (w' := fun y => Real.exp (-μ * ‖y‖)) (B := B)
    (φ := φ) (L := fun y => ∑ j, secondDirDeriv φ (e j) y) wm wb wl Bc hφ.continuous hc
    (continuous_finsetSum _ fun j _ => continuous_second hφ (e j)) (compact_sum_second hc e)
    (memLp_inv_norm hn R) inv ne u2 μ).2.2
  have same (k : ℕ) : ∫ y, (φ y * w k y) • (-(1/2:ℝ) • ∑ j, J [j, j] y +
      μ • ∑ j, (ρ y j / radius ρ (cutoffScale k) y) • J [j] y - (μ ^ 2 / 2) • J [] y) =
      ∫ y, (w k y * (-(1/2:ℝ) * ∑ j, secondDirDeriv φ (e j) y - smoothedPotential ρ μ k y * φ y)) • J [] y := by
    refine (smooth k).trans (integral_congr_ae (.of_forall fun y => ?_))
    refine congrArg (· • J [] y) (congrArg (w k y * ·) ?_)
    unfold smoothedPotential
    ring
  have eq := tendsto_nhds_unique left (right.congr fun k => (same k).symm)
  have l : ∫ y, φ y • Real.exp (-μ * ‖y‖) • (-(1/2:ℝ) • ∑ j, J [j, j] y +
        μ • ∑ j, (y j / ‖y‖) • J [j] y - (μ ^ 2 / 2) • J [] y) =
      ∫ y, (φ y * Real.exp (-μ * ‖y‖)) • (-(1/2:ℝ) • ∑ j, J [j, j] y +
        μ • ∑ j, (ρ y j / ‖ρ y‖) • J [j] y - (μ ^ 2 / 2) • J [] y) :=
    integral_congr_ae (.of_forall fun y => smul_smul _ _ _)
  have r : ∫ y, (-(1/2:ℝ) * coordinateLaplacian φ y - μ * (n - 1) / (2 * ‖y‖) * φ y) •
        Real.exp (-μ * ‖y‖) • J [] y =
      ∫ y, (Real.exp (-μ * ‖y‖) * (-(1/2:ℝ) * ∑ j, secondDirDeriv φ (e j) y -
        μ * (n - 1) / (2 * ‖ρ y‖) * φ y)) • J [] y := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    change _ • _ • J [] y = _
    rw [smul_smul, mul_comm, lap]
    rfl
  rw [l, r]
  exact eq

/-- The indicator of a ball in the second variable times the inverse radius in the first. -/
private theorem memLp_inv_norm_fst {n m : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun y => ‖y‖⁻¹) z.1 *
        (ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator (fun _ => (1:ℝ)) z.2) 2 volume := by
  have a := memLp_inv_norm hn R
  have b : MemLp ((ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator fun _ => (1:ℝ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
    memLp_indicator_const 2
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin m))) (ε := R)).nullMeasurableSet 1
      (.inr (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin m))))).ne)
  have h := (a.integrable_norm_pow two_ne_zero).mul_prod (b.integrable_norm_pow two_ne_zero)
  rw [← Measure.volume_eq_prod] at h
  have meas : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun y => ‖y‖⁻¹) z.1 *
        (ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator (fun _ => (1:ℝ)) z.2) volume :=
    (((measurable_norm.inv.indicator measurableSet_ball).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_ball).comp measurable_snd)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm meas).2 (h.congr (.of_forall fun z => ?_))
  simp only [norm_mul, mul_pow]

/-- **Removing the cusps in two variables.** -/
theorem cusp_gauge_two {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (μ ζ : ℝ)
    {J : List (Fin n) → List (Fin m) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → H}
    (hJ : IsMixedSobolevJet 2 2 J)
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ∫ z, φ z • Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖) •
        (-(1/2:ℝ) • (∑ j, J [j, j] [] z + ∑ k, J [] [k, k] z) +
          μ • ∑ j, (z.1 j / ‖z.1‖) • J [j] [] z + ζ • ∑ k, (z.2 k / ‖z.2‖) • J [] [k] z -
          ((μ ^ 2 + ζ ^ 2) / 2) • J [] [] z) =
      ∫ z, (-(1/2:ℝ) * (coordinateLaplacian (fun X => φ (X, z.2)) z.1 +
            coordinateLaplacian (fun y => φ (z.1, y)) z.2) -
          (μ * (n - 1) / (2 * ‖z.1‖) + ζ * (m - 1) / (2 * ‖z.2‖)) * φ z) •
        Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖) • J [] [] z := by
  let ρ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let σ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m))
  let e : Fin n → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun j => (EuclideanSpace.single j 1, 0)
  let f : Fin m → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
    fun k => (0, EuclideanSpace.single k 1)
  have u2 : MemLp (J [] []) 2 volume := hJ.memLp [] [] (by simp) (by simp)
  have g2 (j : Fin n) : MemLp (J [j] []) 2 volume := hJ.memLp [j] [] (by simp) (by simp)
  have h2 (j : Fin n) : MemLp (J [j, j] []) 2 volume := hJ.memLp [j, j] [] (by simp) (by simp)
  have g2' (k : Fin m) : MemLp (J [] [k]) 2 volume := hJ.memLp [] [k] (by simp) (by simp)
  have h2' (k : Fin m) : MemLp (J [] [k, k]) 2 volume := hJ.memLp [] [k, k] (by simp) (by simp)
  have weak1 (j : Fin n) (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
      (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
      ∫ z, fderiv ℝ θ z (e j) • J [] [] z = -∫ z, θ z • J [j] [] z := by
    have h := hJ.weakX [] [] (by simp) (by simp) θ hθ hθc (EuclideanSpace.single j 1)
    simpa only [e, sum_single_smul' j fun k => J [k] [] _] using h
  have weak2 (j : Fin n) (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
      (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
      ∫ z, fderiv ℝ θ z (e j) • J [j] [] z = -∫ z, θ z • J [j, j] [] z := by
    have h := hJ.weakX [j] [] (by simp) (by simp) θ hθ hθc (EuclideanSpace.single j 1)
    simpa only [e, sum_single_smul' j fun k => J [k, j] [] _] using h
  have weak1' (k : Fin m) (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
      (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
      ∫ z, fderiv ℝ θ z (f k) • J [] [] z = -∫ z, θ z • J [] [k] z := by
    have h := hJ.weakY [] [] (by simp) (by simp) θ hθ hθc (EuclideanSpace.single k 1)
    simpa only [f, sum_single_smul' k fun i => J [] [i] _] using h
  have weak2' (k : Fin m) (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ)
      (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
      ∫ z, fderiv ℝ θ z (f k) • J [] [k] z = -∫ z, θ z • J [] [k, k] z := by
    have h := hJ.weakY [] [k] (by simp) (by simp) θ hθ hθc (EuclideanSpace.single k 1)
    simpa only [f, sum_single_smul' k fun i => J [] [i, k] _] using h
  set B : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    Real.exp (|μ| * (‖z.1‖ + 1)) * Real.exp (|ζ| * (‖z.2‖ + 1)) with hB
  have Bc : Continuous B := by fun_prop
  set a : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun k z => Real.exp (-μ * radius ρ (cutoffScale k) z) with ha
  set b : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun k z => Real.exp (-ζ * radius σ (cutoffScale k) z) with hb
  have am (k : ℕ) : Measurable (a k) :=
    ((measurable_radius ρ (scale_pos k)).const_mul (-μ)).exp
  have bm (k : ℕ) : Measurable (b k) :=
    ((measurable_radius σ (scale_pos k)).const_mul (-ζ)).exp
  have asmooth (k : ℕ) : ContDiff ℝ ∞ (a k) :=
    (contDiff_const.mul (contDiff_radius ρ (scale_pos k))).exp
  have bsmooth (k : ℕ) : ContDiff ℝ ∞ (b k) :=
    (contDiff_const.mul (contDiff_radius σ (scale_pos k))).exp
  have wb (k : ℕ) (z) : |a k z * b k z| ≤ B z := by
    rw [abs_mul, ha, hb, Real.abs_exp, Real.abs_exp]
    exact mul_le_mul (exp_radius_le ρ μ k z) (exp_radius_le σ ζ k z) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have wl (z) : Tendsto (fun k => a k z * b k z) atTop
      (𝓝 (Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖))) := by
    have h := (((tendsto_radius ρ z).const_mul (-μ)).rexp).mul
      (((tendsto_radius σ z).const_mul (-ζ)).rexp)
    have split : Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖) =
        Real.exp (-μ * ‖ρ z‖) * Real.exp (-ζ * ‖σ z‖) := by
      rw [← Real.exp_add]
      congr 1
      change _ = -μ * ‖z.1‖ + -ζ * ‖z.2‖
      ring
    rw [split]
    exact h
  have ne : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))),
      ρ z ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (p := fun x => x ≠ 0) (ae_ne_origin hn)
  have ne' : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))),
      σ z ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (p := fun y => y ≠ 0) (ae_ne_origin hm)
  -- the two left sides
  have β2 : MemLp (fun z => |φ z| * B z) 2 volume :=
    (hφ.continuous.abs.mul Bc).memLp_of_hasCompactSupport (hc.comp_left abs_zero).mul_right
  have wm (k : ℕ) : Measurable fun z => φ z * (a k z * b k z) :=
    hφ.continuous.measurable.mul ((am k).mul (bm k))
  have φb (k : ℕ) (z) : |φ z * (a k z * b k z)| ≤ |φ z| * B z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (wb k z) (abs_nonneg _)
  have X := tendsto_left ρ (w := fun k z => φ z * (a k z * b k z))
    (w' := fun z => φ z * Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖)) (β := fun z => |φ z| * B z)
    wm β2 φb (fun z => (wl z).const_mul (φ z)) ne u2 g2 h2 μ
  have Y := tendsto_left σ (w := fun k z => φ z * (a k z * b k z))
    (w' := fun z => φ z * Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖)) (β := fun z => |φ z| * B z)
    wm β2 φb (fun z => (wl z).const_mul (φ z)) ne' u2 g2' h2' ζ
  -- the two right sides
  have lapX (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
      coordinateLaplacian (fun X => φ (X, z.2)) z.1 = ∑ j, secondDirDeriv φ (e j) z := by
    have h := coordinateLaplacian_slice (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m))) (0, z.2) hφ z.1
    simpa only [e, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.eta] using h
  have lapY (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
      coordinateLaplacian (fun y => φ (z.1, y)) z.2 = ∑ k, secondDirDeriv φ (f k) z := by
    have h := coordinateLaplacian_slice (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin m))) (z.1, 0) hφ z.2
    simpa only [f, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.eta] using h
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball
    (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))
  have box (z) (hz : z ∈ tsupport φ) : z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R ∧
      z.2 ∈ ball (0 : EuclideanSpace ℝ (Fin m)) R := by
    have h := mem_ball_zero_iff.1 (hR hz)
    exact ⟨mem_ball_zero_iff.2 ((norm_fst_le z).trans_lt h),
      mem_ball_zero_iff.2 ((norm_snd_le z).trans_lt h)⟩
  set v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun y => ‖y‖⁻¹) z.1 *
      (ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator (fun _ => (1:ℝ)) z.2 with hv
  set v' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ := fun z =>
    (ball (0 : EuclideanSpace ℝ (Fin m)) R).indicator (fun y => ‖y‖⁻¹) z.2 *
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ => (1:ℝ)) z.1 with hv'
  have v2 : MemLp v 2 volume := memLp_inv_norm_fst hn R
  have v2' : MemLp v' 2 volume := by
    have h := (memLp_inv_norm_fst (m := n) hm R).comp_measurePreserving
      (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin m)))))
    rw [← Measure.volume_eq_prod] at h
    exact h
  have inv (z) : |φ z| * ‖ρ z‖⁻¹ ≤ |φ z| * v z := by
    by_cases h : z ∈ tsupport φ
    · rw [hv]
      simp only [indicator_of_mem (box z h).1, indicator_of_mem (box z h).2, mul_one]
      exact le_rfl
    · rw [image_eq_zero_of_notMem_tsupport h, abs_zero, zero_mul, zero_mul]
  have inv' (z) : |φ z| * ‖σ z‖⁻¹ ≤ |φ z| * v' z := by
    by_cases h : z ∈ tsupport φ
    · rw [hv']
      simp only [indicator_of_mem (box z h).1, indicator_of_mem (box z h).2, mul_one]
      exact le_rfl
    · rw [image_eq_zero_of_notMem_tsupport h, abs_zero, zero_mul, zero_mul]
  have P := tendsto_potential ρ (w := fun k z => a k z * b k z)
    (w' := fun z => Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖)) (B := B) (φ := φ)
    (L := fun z => ∑ j, secondDirDeriv φ (e j) z) (fun k => (am k).mul (bm k)) wb wl Bc hφ.continuous hc
    (continuous_finsetSum _ fun j _ => continuous_second hφ (e j)) (compact_sum_second hc e)
    v2 inv ne u2 μ
  have Q := tendsto_potential σ (w := fun k z => a k z * b k z)
    (w' := fun z => Real.exp (-μ * ‖z.1‖ - ζ * ‖z.2‖)) (B := B) (φ := φ)
    (L := fun z => ∑ k, secondDirDeriv φ (f k) z) (fun k => (am k).mul (bm k)) wb wl Bc hφ.continuous hc
    (continuous_finsetSum _ fun k _ => continuous_second hφ (f k)) (compact_sum_second hc f)
    v2' inv' ne' u2 ζ
  -- the identity at each smoothing scale
  have sameX (k : ℕ) : ∫ z, (φ z * (a k z * b k z)) • (-(1/2:ℝ) • ∑ j, J [j, j] [] z +
      μ • ∑ j, (ρ z j / radius ρ (cutoffScale k) z) • J [j] [] z - (μ ^ 2 / 2) • J [] [] z) =
      ∫ z, (a k z * b k z * (-(1/2:ℝ) * ∑ j, secondDirDeriv φ (e j) z - smoothedPotential ρ μ k z * φ z)) •
        J [] [] z := by
    have flat (j : Fin n) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
        secondDirDeriv (fun z => φ z * b k z) (e j) z = secondDirDeriv φ (e j) z * b k z :=
      second_mul_flat hφ (bsmooth k)
        (fun z => fderiv_exp_radius_of_kernel σ (scale_pos k) (-ζ) (show σ (e j) = 0 from rfl) z) z
    have h := cusp_gauge_smoothed (μm := volume) ρ (e := e) (fun j => rfl) u2 g2 h2 weak1 weak2
      (Φ := fun z => φ z * b k z) (hφ.mul (bsmooth k)) hc.mul_right (scale_pos k) μ
    have l : ∫ z, (φ z * (a k z * b k z)) • (-(1/2:ℝ) • ∑ j, J [j, j] [] z +
        μ • ∑ j, (ρ z j / radius ρ (cutoffScale k) z) • J [j] [] z - (μ ^ 2 / 2) • J [] [] z) =
        ∫ z, (φ z * b k z * Real.exp (-μ * radius ρ (cutoffScale k) z)) •
          (-(1/2:ℝ) • ∑ j, J [j, j] [] z +
          μ • ∑ j, (ρ z j / radius ρ (cutoffScale k) z) • J [j] [] z - (μ ^ 2 / 2) • J [] [] z) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      refine congrArg (fun c : ℝ => c • (-(1/2:ℝ) • ∑ j, J [j, j] [] z +
        μ • ∑ j, (ρ z j / radius ρ (cutoffScale k) z) • J [j] [] z - (μ ^ 2 / 2) • J [] [] z)) ?_
      change φ z * (a k z * b k z) = φ z * b k z * a k z
      ring
    rw [l, h]
    refine integral_congr_ae (.of_forall fun z => ?_)
    refine congrArg (· • J [] [] z) ?_
    simp only [flat, ← Finset.sum_mul]
    change a k z * _ = _
    unfold smoothedPotential
    ring
  have sameY (k : ℕ) : ∫ z, (φ z * (a k z * b k z)) • (-(1/2:ℝ) • ∑ i, J [] [i, i] z +
      ζ • ∑ i, (σ z i / radius σ (cutoffScale k) z) • J [] [i] z - (ζ ^ 2 / 2) • J [] [] z) =
      ∫ z, (a k z * b k z * (-(1/2:ℝ) * ∑ i, secondDirDeriv φ (f i) z - smoothedPotential σ ζ k z * φ z)) •
        J [] [] z := by
    have flat (j : Fin m) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
        secondDirDeriv (fun z => φ z * a k z) (f j) z = secondDirDeriv φ (f j) z * a k z :=
      second_mul_flat hφ (asmooth k)
        (fun z => fderiv_exp_radius_of_kernel ρ (scale_pos k) (-μ) (show ρ (f j) = 0 from rfl) z) z
    have h := cusp_gauge_smoothed (μm := volume) σ (e := f) (fun j => rfl) u2 g2' h2' weak1' weak2'
      (Φ := fun z => φ z * a k z) (hφ.mul (asmooth k)) hc.mul_right (scale_pos k) ζ
    have l : ∫ z, (φ z * (a k z * b k z)) • (-(1/2:ℝ) • ∑ i, J [] [i, i] z +
        ζ • ∑ i, (σ z i / radius σ (cutoffScale k) z) • J [] [i] z - (ζ ^ 2 / 2) • J [] [] z) =
        ∫ z, (φ z * a k z * Real.exp (-ζ * radius σ (cutoffScale k) z)) •
          (-(1/2:ℝ) • ∑ i, J [] [i, i] z +
          ζ • ∑ i, (σ z i / radius σ (cutoffScale k) z) • J [] [i] z - (ζ ^ 2 / 2) • J [] [] z) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      refine congrArg (fun c : ℝ => c • (-(1/2:ℝ) • ∑ i, J [] [i, i] z +
        ζ • ∑ i, (σ z i / radius σ (cutoffScale k) z) • J [] [i] z - (ζ ^ 2 / 2) • J [] [] z)) ?_
      change φ z * (a k z * b k z) = φ z * a k z * b k z
      ring
    rw [l, h]
    refine integral_congr_ae (.of_forall fun z => ?_)
    refine congrArg (· • J [] [] z) ?_
    simp only [flat, ← Finset.sum_mul]
    change b k z * _ = _
    unfold smoothedPotential
    ring
  have eqX := tendsto_nhds_unique X.2.2 (P.2.2.congr fun k => (sameX k).symm)
  have eqY := tendsto_nhds_unique Y.2.2 (Q.2.2.congr fun k => (sameY k).symm)
  have both := congrArg₂ (· + ·) eqX eqY
  simp only at both
  rw [← integral_add X.2.1 Y.2.1, ← integral_add P.2.1 Q.2.1] at both
  refine Eq.trans ?_ (both.trans ?_)
  · refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    change _ = (φ z * _) • (-(1/2:ℝ) • ∑ j, J [j, j] [] z +
        μ • ∑ j, (z.1 j / ‖z.1‖) • J [j] [] z - (μ ^ 2 / 2) • J [] [] z) +
      (φ z * _) • (-(1/2:ℝ) • ∑ k, J [] [k, k] z +
        ζ • ∑ k, (z.2 k / ‖z.2‖) • J [] [k] z - (ζ ^ 2 / 2) • J [] [] z)
    rw [smul_smul, ← smul_add]
    congr 1
    module
  · refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    change (_ * (-(1/2:ℝ) * ∑ j, secondDirDeriv φ (e j) z - μ * (n - 1) / (2 * ‖z.1‖) * φ z)) •
        J [] [] z +
      (_ * (-(1/2:ℝ) * ∑ k, secondDirDeriv φ (f k) z - ζ * (m - 1) / (2 * ‖z.2‖) * φ z)) • J [] [] z = _
    rw [lapX, lapY, smul_smul, ← add_smul]
    congr 1
    ring

end ThermalCrystals.Ground
