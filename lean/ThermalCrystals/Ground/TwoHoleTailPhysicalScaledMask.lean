import ThermalCrystals.Ground.TwoHoleTailPhysicalMaskFactor

/-! Scale a factored mask inequality before specializing the carrier. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain

def ScaledMaskDom {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T W : F →L[ℂ] F) (χ ψ : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ r f, ‖χ r • T f‖ ^ 2 ≤ B * ‖ψ r • W f‖ ^ 2

/-- Keep the scalar/prenorm calculation outside the concrete graph type. -/
private theorem scaled_mask_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : F →L[ℂ] F) {M B χ ψ : ℝ} (hm : ∀ w, ‖T w‖ ^ 2 ≤ M * ‖w‖ ^ 2)
    (hMB : M ≤ B) (hB : 0 ≤ B) (hχψ : |χ| ≤ ψ) (w : F) :
    ‖χ • T w‖ ^ 2 ≤ B * ‖ψ • w‖ ^ 2 := by
  have hψ : 0 ≤ ψ := (abs_nonneg χ).trans hχψ
  have hscale : ‖χ • w‖ ≤ ‖ψ • w‖ := by
    calc
      ‖χ • w‖ = |χ| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ψ * ‖w‖ := mul_le_mul_of_nonneg_right hχψ (norm_nonneg w)
      _ = ‖ψ • w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hψ]
  calc
    ‖χ • T w‖ ^ 2 = ‖T (χ • w)‖ ^ 2 := by rw [T.map_smul_of_tower]
    _ ≤ M * ‖χ • w‖ ^ 2 := hm _
    _ ≤ B * ‖χ • w‖ ^ 2 := mul_le_mul_of_nonneg_right hMB (sq_nonneg _)
    _ ≤ B * ‖ψ • w‖ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hscale 2) hB

private theorem scaled_factor_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T W R : F →L[ℂ] F) (χ ψ : ℝ → ℝ) {M B : ℝ}
    (fac : ∀ f, T f = R (W f)) (hm : ∀ w, ‖R w‖ ^ 2 ≤ M * ‖w‖ ^ 2)
    (hMB : M ≤ B) (hB : 0 ≤ B) (hχψ : ∀ r, |χ r| ≤ ψ r) :
    ScaledMaskDom T W χ ψ B := by
  intro r f
  rw [fac f]
  exact scaled_mask_bound R hm hMB hB (hχψ r) (W f)

private theorem scaled_mask_cost {q k e Lm α : ℝ} (A A' : ℝ)
    (hq : q ^ 2 ≤ 4 + Lm) (hk : k ^ 2 ≤ 1) (he : e ^ 2 ≤ α) :
    A ^ 2 * q ^ 2 + 6 * (A' ^ 2 * k ^ 2 * e ^ 2) + 2 * (A ^ 2 * k ^ 2) ≤
      A ^ 2 * (4 + Lm) + 6 * (A' ^ 2 * α) + 2 * A ^ 2 := by
  have k₁ := mul_le_mul_of_nonneg_left hq (sq_nonneg A)
  have k₂ : k ^ 2 * e ^ 2 ≤ α :=
    (mul_le_mul hk he (sq_nonneg _) zero_le_one).trans_eq (one_mul α)
  have k₂' : A' ^ 2 * k ^ 2 * e ^ 2 ≤ A' ^ 2 * α := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left k₂ (sq_nonneg _)
  have k₃ : A ^ 2 * k ^ 2 ≤ A ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hk (sq_nonneg A)
  exact add_le_add (add_le_add k₁ (mul_le_mul_of_nonneg_left k₂' (by norm_num)))
    (mul_le_mul_of_nonneg_left k₃ zero_le_two)

private theorem square_le_of_le_sqrt {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : r ≤ Real.sqrt a) :
    r ^ 2 ≤ a := (pow_le_pow_left₀ hr h 2).trans_eq (Real.sq_sqrt ha)

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)

theorem supported_embed_sq_le {α : ℝ} (ha : 0 ≤ α) (hE : ‖E‖ ≤ Real.sqrt α) :
    ‖(supportedChart E inj mY).embed‖ ^ 2 ≤ α := by
  apply square_le_of_le_sqrt (norm_nonneg _) ha
  have h : ‖embed E mY‖ ≤ ‖E‖ := (embed E mY).opNorm_le_bound (norm_nonneg _) (norm_embed_le E mY)
  exact h.trans hE

theorem scaled_mask_dom_of_factor
    (TQa : Q →L[ℂ] Q) (TKa : K →L[ℂ] K) (sa : ∀ q, E (TQa q) = TKa (E q)) (selfa : TKa.adjoint = TKa)
    (fa : Phys → ℝ) (sfa : ContDiff ℝ ∞ fa) (cfa : HasCompactSupport fa)
    (TQb : Q →L[ℂ] Q) (TKb : K →L[ℂ] K) (sb : ∀ q, E (TQb q) = TKb (E q)) (selfb : TKb.adjoint = TKb)
    (fb : Phys → ℝ) (sfb : ContDiff ℝ ∞ fb) (cfb : HasCompactSupport fb)
    (TQ₂ : Q →L[ℂ] Q) (TK₂ : K →L[ℂ] K) (s₂ : ∀ q, E (TQ₂ q) = TK₂ (E q)) (self₂ : TK₂.adjoint = TK₂)
    (compQ : ∀ q, TQa (TQb q) = TQ₂ q) (flat : ∀ y, fa y * fb y = fa y)
    {A A' Lm α : ℝ} (hA : ∀ y, |fa y| ≤ A) (hA' : ∀ y i, |cutoffPartial fa i y| ≤ A')
    (hL : 0 ≤ Lm) (hα : 0 ≤ α) (nQ : ‖TQa‖ ≤ Real.sqrt (4 + Lm)) (nK : ‖TKa‖ ≤ 1)
    (nE : ‖E‖ ≤ Real.sqrt α) (χ ψ : ℝ → ℝ) (hχψ : ∀ r, |χ r| ≤ ψ r) :
    ScaledMaskDom (mask E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa).full
      (mask E inj mY TQb TKb sb selfb fb sfb cfb).full χ ψ
      (A ^ 2 * (4 + Lm) + 6 * (A' ^ 2 * α) + 2 * A ^ 2) := by
  have nQ₂ := square_le_of_le_sqrt (norm_nonneg TQa) (by linarith : 0 ≤ 4 + Lm) nQ
  have nK₂ : ‖TKa‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg TKa) nK 2
  have nE₂ := square_le_of_le_sqrt (norm_nonneg E) hα nE
  have fac := mask_full_factor E inj mY TQa TKa sa selfa fa sfa cfa TQb TKb sb selfb fb sfb cfb
    TQ₂ TK₂ s₂ self₂ compQ flat
  have hm := mask_full_norm_sq_le E inj mY TQa TKa sa selfa fa sfa cfa hA hA'
  have hn : 0 ≤ A ^ 2 * (4 + Lm) + 6 * (A' ^ 2 * α) + 2 * A ^ 2 := by positivity
  exact scaled_factor_bound (mask E inj mY TQ₂ TK₂ s₂ self₂ fa sfa cfa).full
    (mask E inj mY TQb TKb sb selfb fb sfb cfb).full
    (mask E inj mY TQa TKa sa selfa fa sfa cfa).full χ ψ fac hm
    (scaled_mask_cost A A' nQ₂ nK₂ nE₂) hn hχψ

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
