import ThermalCrystals.Ground.TwoHoleTheoremMReceiverTests

/-! # Theorem M: the complex regular-form test of one fixed receiver vector -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground

/-- The real-part identity for a complex-linear form determines the full
value when the same identity is tested on `I • v`. -/
theorem twoHoleTheoremM_complex_form_of_real {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (w : Q) (f : Q → ℂ)
    (hr : ∀ v, (inner ℂ w v).re = (f v).re)
    (hi : ∀ v, f (Complex.I • v) = Complex.I * f v) (v : Q) :
    inner ℂ w v = f v := by
  refine Complex.ext (hr v) ?_
  have h := hr (Complex.I • v)
  rw [inner_smul_right, hi v] at h
  simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_inj] using h

/-- A complex test in the form-domain fibre, with the constant shift of
the reference realization removed. -/
def twoHoleTheoremM_receiverFormProbe {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (w : Phys → Q) (T : Q →L[ℂ] ℂ) (C : ℝ) (y : Phys) : Q →L[ℂ] ℂ :=
  innerSL ℂ (w y) - (C : ℂ) • T

theorem twoHoleTheoremM_receiverFormProbe_continuous {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {w : Phys → Q} (hw : Continuous w) (T : Q →L[ℂ] ℂ) (C : ℝ) :
    Continuous (twoHoleTheoremM_receiverFormProbe w T C) :=
  ((innerSL ℂ).continuous.comp hw).sub continuous_const

/-- A continuous form test acquires the required square-integrability
after the compact receiver test. This uses no bound on the cell's
kinetic or form jet. -/
theorem twoHoleTheoremM_receiver_form_weight_memLp {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    {b : Phys → Q →L[ℂ] ℂ} (hb : Continuous b) (ζ : ℝ)
    {φ : Phys → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun y => twoHoleReceiverSourceTest ζ φ y • b y) 2 volume := by
  have hw : Continuous (twoHoleReceiverSourceTest ζ φ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).mul hφ
  have hs : HasCompactSupport (twoHoleReceiverSourceTest ζ φ) := hc.mul_left
  let t : Phys → ℂ := fun y => (twoHoleReceiverSourceTest ζ φ y : ℂ)
  have ht : Continuous t := Complex.continuous_ofReal.comp hw
  have hts : HasCompactSupport t := hs.mono' fun y hy =>
    subset_tsupport _ (show twoHoleReceiverSourceTest ζ φ y ≠ 0 from
      fun h => hy (by simp [t, h]))
  have hprod : HasCompactSupport (t • b) := hts.smul_right (f' := b)
  have hM := (ht.smul hb).memLp_of_hasCompactSupport (p := 2) hprod
    (μ := (volume : Measure Phys))
  refine hM.ae_eq (ae_of_all _ fun y => ?_)
  change (twoHoleReceiverSourceTest ζ φ y : ℂ) • b y =
    twoHoleReceiverSourceTest ζ φ y • b y
  exact Complex.coe_smul (E := Q →L[ℂ] ℂ) (twoHoleReceiverSourceTest ζ φ y) (b y)

/-- Exact readout of the shifted-reference functional as the raw complex
form on the receiver fibre. -/
theorem twoHoleTheoremM_receiverFormProbe_apply {Q : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (w : Phys → Q) (T : Q →L[ℂ] ℂ) (C : ℝ) (y : Phys)
    (f : Q → ℂ)
    (hr : ∀ v, (inner ℂ (w y) v).re = (f v).re)
    (hi : ∀ v, f (Complex.I • v) = Complex.I * f v) (v : Q) :
    twoHoleTheoremM_receiverFormProbe w T C y v = f v - (C : ℂ) * T v := by
  change inner ℂ (w y) v - (C : ℂ) * T v = _
  rw [twoHoleTheoremM_complex_form_of_real (w y) f hr hi v]

end ThermalCrystals.Ground
