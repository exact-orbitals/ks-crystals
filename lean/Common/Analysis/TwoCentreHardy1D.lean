import Mathlib

/-! # Shared analysis lemmas: TwoCentreHardy1D

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TwoCentre.Hardy1D

/-- Chain rule plus fundamental theorem of calculus for an absolutely continuous inner function
and an outer function with bounded derivative on a convex set containing its range. -/
theorem integral_comp_mul_deriv_of_ac {F F' Φ Φ' : ℝ → ℝ} {s t : ℝ} {C : ℝ≥0} {D : Set ℝ}
    (hD : Convex ℝ D) (hF : AbsolutelyContinuousOnInterval F s t)
    (hF' : ∀ᵐ r, r ∈ uIcc s t → HasDerivAt F (F' r) r) (hmaps : MapsTo F (uIcc s t) D)
    (hΦ' : ∀ y ∈ D, HasDerivAt Φ (Φ' y) y) (hbound : ∀ y ∈ D, ‖Φ' y‖₊ ≤ C) :
    IntervalIntegrable (fun r => Φ' (F r) * F' r) volume s t ∧
      ∫ r in s..t, Φ' (F r) * F' r = Φ (F t) - Φ (F s) := by
  have hL : LipschitzOnWith C Φ D :=
    hD.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (fun y hy => (hΦ' y hy).hasDerivWithinAt)
      hbound
  have hc : AbsolutelyContinuousOnInterval (Φ ∘ F) s t :=
    hL.comp_absolutelyContinuousOnInterval hmaps hF
  have hae : ∀ᵐ r, r ∈ uIcc s t → deriv (Φ ∘ F) r = Φ' (F r) * F' r := by
    filter_upwards [hF'] with r hr hrI
    exact ((hΦ' (F r) (hmaps hrI)).comp r (hr hrI)).deriv
  have hae' : ∀ᵐ r, r ∈ uIoc s t → deriv (Φ ∘ F) r = Φ' (F r) * F' r := by
    filter_upwards [hae] with r hr hrI using hr (uIoc_subset_uIcc hrI)
  refine ⟨?_, ?_⟩
  · refine (hc.intervalIntegrable_deriv).congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).2 hae'
  · rw [← intervalIntegral.integral_congr_ae hae', hc.integral_deriv_eq_sub]
    rfl


/-- Converting a set lower integral of a nonnegative interval-integrable function on `(s, t)`
to an interval integral. -/
lemma lintegral_Ioo_ofReal_eq {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hf : IntervalIntegrable f volume s t) (h0 : ∀ r ∈ Ioo s t, 0 ≤ f r) :
    ∫⁻ r in Ioo s t, ENNReal.ofReal (f r) = ENNReal.ofReal (∫ r in s..t, f r) := by
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hst).1 hf
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h0)

/-- A lower integral of a positive measurable function over a nonempty open interval is
positive. -/
lemma lintegral_Ioo_pos {f : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hf : Measurable f)
    (hpos : ∀ r ∈ Ioo s t, 0 < f r) : 0 < ∫⁻ r in Ioo s t, ENNReal.ofReal (f r) := by
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff hf.ennreal_ofReal] at h0
  have hfalse : ∀ᵐ r ∂(volume.restrict (Ioo s t)), False := by
    filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with r hr hmem
    have h1 := hpos r hmem
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hr
    linarith
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero,
    Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hfalse
  linarith

/-- The tail mass `M(x) = ∫_x^b μ`. -/
noncomputable def tailMass (μ : ℝ → ℝ) (b x : ℝ) : ℝ≥0∞ := ∫⁻ t in Ioo x b, ENNReal.ofReal (μ t)

/-- The resistance `R(x) = ∫_a^x μ⁻¹`. -/
noncomputable def resistance (μ : ℝ → ℝ) (a x : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a x, ENNReal.ofReal (μ t)⁻¹

/-- The real-valued resistance. -/
noncomputable def resistR (μ : ℝ → ℝ) (a x : ℝ) : ℝ := (resistance μ a x).toReal

/-- The hypotheses of the Muckenhoupt step: `μ` measurable and positive on `(a, b)` and
`M(x) R(x) ≤ B` for every `x ∈ (a, b)`. -/
structure MuckenhouptHyp (a b B : ℝ) (μ : ℝ → ℝ) : Prop where
  measurable : Measurable μ
  pos : ∀ x ∈ Ioo a b, 0 < μ x
  bound : ∀ x ∈ Ioo a b, tailMass μ b x * resistance μ a x ≤ ENNReal.ofReal B

namespace MuckenhouptHyp

variable {a b B : ℝ} {μ : ℝ → ℝ} (H : MuckenhouptHyp a b B μ)
include H

lemma inv_pos {x : ℝ} (hx : x ∈ Ioo a b) : 0 < (μ x)⁻¹ := _root_.inv_pos.2 (H.pos x hx)

lemma tailMass_pos {x : ℝ} (hx : x ∈ Ioo a b) : 0 < tailMass μ b x :=
  lintegral_Ioo_pos hx.2 H.measurable fun r hr => H.pos r ⟨hx.1.trans hr.1, hr.2⟩

lemma resistance_ne_top {x : ℝ} (hx : x ∈ Ioo a b) : resistance μ a x ≠ ⊤ := by
  intro htop
  have h := H.bound x hx
  rw [htop, ENNReal.mul_top (H.tailMass_pos hx).ne'] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h)

lemma integrableOn_inv {x : ℝ} (hx : x ∈ Ioo a b) :
    IntegrableOn (fun t => (μ t)⁻¹) (Ioo a x) := by
  refine ⟨H.measurable.inv.aestronglyMeasurable, ?_⟩
  have h0 : 0 ≤ᵐ[volume.restrict (Ioo a x)] fun t => (μ t)⁻¹ :=
    (ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun r hr => (H.inv_pos ⟨hr.1, hr.2.trans hx.2⟩).le)
  rw [hasFiniteIntegral_iff_ofReal h0]
  exact lt_top_iff_ne_top.2 (H.resistance_ne_top hx)

lemma intervalIntegrable_inv {x : ℝ} (hx : x ∈ Ioo a b) :
    IntervalIntegrable (fun t => (μ t)⁻¹) volume a x :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).2 (H.integrableOn_inv hx)

lemma resistR_eq {x : ℝ} (hx : x ∈ Ioo a b) : resistR μ a x = ∫ t in a..x, (μ t)⁻¹ := by
  rw [resistR, resistance, lintegral_Ioo_ofReal_eq hx.1.le (H.intervalIntegrable_inv hx)
    (fun r hr => (H.inv_pos ⟨hr.1, hr.2.trans hx.2⟩).le), ENNReal.toReal_ofReal]
  rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun r hr => (H.inv_pos ⟨hr.1, hr.2.trans hx.2⟩).le

lemma resistR_mono {x y : ℝ} (hxy : x ≤ y) (hy : y ∈ Ioo a b) :
    resistR μ a x ≤ resistR μ a y :=
  ENNReal.toReal_mono (H.resistance_ne_top hy) (lintegral_mono_set (Ioo_subset_Ioo_right hxy))

lemma resistR_ac {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval (resistR μ a) s t := by
  have hac := (H.intervalIntegrable_inv ht).absolutelyContinuousOnInterval_intervalIntegral
    (c := a) left_mem_uIcc
  have hsub : uIcc s t ⊆ uIcc a t :=
    uIcc_subset_uIcc (by rw [uIcc_of_le ht.1.le]; exact ⟨hs.1.le, hst⟩) right_mem_uIcc
  refine (hac.mono hsub).congr fun r hr => ?_
  rw [uIcc_of_le hst] at hr
  exact (H.resistR_eq ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩).symm

lemma resistR_hasDerivAt {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t) :
    ∀ᵐ r, r ∈ uIcc s t → HasDerivAt (resistR μ a) ((μ r)⁻¹) r := by
  filter_upwards [(H.intervalIntegrable_inv ht).ae_hasDerivAt_integral] with r hr hrI
  rw [uIcc_of_le hst] at hrI
  have hra : a < r := hs.1.trans_le hrI.1
  have hrb : r < b := hrI.2.trans_lt ht.2
  have hr' : r ∈ uIcc a t := by rw [uIcc_of_le ht.1.le]; exact ⟨hra.le, hrI.2⟩
  have hd := hr hr' a left_mem_uIcc
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hra hrb] with y hy using H.resistR_eq hy

/-- Chain rule along the resistance. -/
lemma chain {s t C : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (hst : s ≤ t)
    {Φ Φ' : ℝ → ℝ} (hΦ' : ∀ y ∈ Ici (resistR μ a s), HasDerivAt Φ (Φ' y) y)
    (hbound : ∀ y ∈ Ici (resistR μ a s), |Φ' y| ≤ C) :
    IntervalIntegrable (fun r => Φ' (resistR μ a r) * (μ r)⁻¹) volume s t ∧
      ∫ r in s..t, Φ' (resistR μ a r) * (μ r)⁻¹ =
        Φ (resistR μ a t) - Φ (resistR μ a s) := by
  refine integral_comp_mul_deriv_of_ac (C := C.toNNReal) (convex_Ici _) (H.resistR_ac hs ht hst)
    (H.resistR_hasDerivAt hs ht hst) ?_ hΦ' ?_
  · intro r hr
    rw [uIcc_of_le hst] at hr
    exact H.resistR_mono hr.1 ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
  · intro y hy
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal', Real.norm_eq_abs]
    exact le_max_of_le_left (hbound y hy)

end MuckenhouptHyp

end TwoCentre.Hardy1D
