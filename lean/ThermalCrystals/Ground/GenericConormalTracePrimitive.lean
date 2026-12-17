import ThermalCrystals.Ground.RadialHardy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A continuous log-shell representative of a weak Hilbert-valued column -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem pairing_tail (θ : ℝ → ℝ) (hθ : Integrable θ) (g : ℝ → H) (hg : Integrable g) :
    (∫ x, θ x • tailInt g x) = ∫ t, (∫ x in Iio t, θ x) • g t := by
  let E := {q : ℝ × ℝ | q.1 < q.2}
  let K := E.indicator (fun q : ℝ × ℝ => θ q.1 • g q.2)
  have hi : Integrable K (volume.prod volume) :=
    (hθ.smul_prod hg).indicator (measurableSet_lt measurable_fst measurable_snd)
  calc _ = ∫ x, ∫ t, K (x,t) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [tailInt,←integral_smul,←integral_indicator measurableSet_Ioi]
          rfl
       _ = ∫ t, ∫ x, K (x,t) := integral_integral_swap hi
       _ = _ := by
          apply integral_congr_ae
          filter_upwards with t
          have h : (fun x => K (x,t)) = (Iio t).indicator (fun x => θ x • g t) := rfl
          rw [h,integral_indicator measurableSet_Iio,integral_smul_const]

omit [CompleteSpace H] in
private theorem continuous_tailInt {g : ℝ → H} (hg : Integrable g) : Continuous (tailInt g) := by
  have he : tailInt g = fun x => tailInt g 0 - ∫ s in (0:ℝ)..x, g s := by
    ext x
    have h := intervalIntegral.integral_Ioi_sub_Ioi' (a := (0:ℝ)) (b := x) hg.integrableOn hg.integrableOn
    change tailInt g 0 - tailInt g x = _ at h
    rw [←h]; abel
  rw [he]
  exact continuous_const.sub (hg.continuous_primitive 0)

/-- A smooth compact localization acquires its continuous representative from the
one-dimensional *weak* derivative. It is bounded at every coordinate by the L¹ norm
of the differentiated localization, including the padding cutoff. The tested identity
is definitionally the TGD predicate HasLogShellDerivativeOn. -/
theorem continuous_cut_of_shell_weak {I : Set ℝ} {u b : ℝ → H}
    (weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
      (∫ x, deriv φ x • u x) = -∫ x, φ x • b x)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχI : tsupport χ ⊆ I)
    (h₁ : Integrable (fun x => χ x • u x)) (h₂ : Integrable (fun x => deriv χ x • u x))
    (h₃ : Integrable (fun x => χ x • b x)) :
    ∃ F : ℝ → H, Continuous F ∧ (fun x => χ x • u x) =ᵐ[volume] F ∧
      ∀ x, ‖F x‖ ≤ ∫ t, ‖deriv χ t • u t + χ t • b t‖ := by
  let g := fun x => deriv χ x • u x + χ x • b x
  have hg : Integrable g := h₂.add h₃
  let F := fun x => -tailInt g x
  have hF : Continuous F := (continuous_tailInt hg).neg
  refine ⟨F,hF,?_,fun x => ?_⟩
  · have hh : LocallyIntegrableOn (fun x => χ x • u x-F x) univ volume :=
      (h₁.locallyIntegrable.sub hF.locallyIntegrable).locallyIntegrableOn _
    have key := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hh
    suffices ht : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ univ →
        (∫ x, θ x • (χ x • u x-F x)) = 0 by
      filter_upwards [key ht] with x hx using sub_eq_zero.mp (hx (mem_univ x))
    intro θ hθ hc _
    have hi : Integrable θ (volume : Measure ℝ) := hθ.continuous.integrable_of_hasCompactSupport hc
    let P := fun t : ℝ => ∫ x in Iio t, θ x
    have hP (t : ℝ) : HasDerivAt P (θ t) t := by
      have he : P = fun t => (∫ x in Iic (0:ℝ), θ x)+∫ x in (0:ℝ)..t, θ x := by
        ext t
        rw [show P t = ∫ x in Iic t, θ x from setIntegral_congr_set Iio_ae_eq_Iic,
          ←intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
        ring
      rw [he]
      exact ((hθ.continuous.integral_hasStrictDerivAt (0:ℝ) t).hasDerivAt).const_add _
    have hPs : ContDiff ℝ ∞ P := by
      rw [contDiff_infty_iff_deriv,show deriv P = θ from funext fun x => (hP x).deriv]
      exact ⟨fun x => (hP x).differentiableAt,hθ⟩
    have hPb (t : ℝ) : ‖P t‖ ≤ ∫ x, ‖θ x‖ :=
      (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hi.norm (ae_of_all _ fun _ => norm_nonneg _))
    have hi₂ : Integrable (fun x => P x • (deriv χ x • u x)) := h₂.bdd_smul (∫ x, ‖θ x‖) hPs.continuous.aestronglyMeasurable (.of_forall hPb)
    have hi₃ : Integrable (fun x => P x • (χ x • b x)) := h₃.bdd_smul (∫ x, ‖θ x‖) hPs.continuous.aestronglyMeasurable (.of_forall hPb)
    have hiθ : Integrable (fun x => θ x • (χ x • u x)) := h₁.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hθ.continuous hc
    have hiF : Integrable (fun x => θ x • F x) (volume : Measure ℝ) :=
      hF.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hθ.continuous hc
    have ht := weak (fun x => χ x*P x) (hχ.mul hPs) hχc.mul_right ((tsupport_mul_subset_left (f := χ) (g := P)).trans hχI)
    have hL (x : ℝ) : deriv (fun x => χ x*P x) x • u x =
        θ x • (χ x • u x) + P x • (deriv χ x • u x) := by
      rw [deriv_fun_mul ((hχ.differentiable (by simp)) x) (hP x).differentiableAt,(hP x).deriv,
        add_smul,smul_smul,smul_smul]
      rw [mul_comm (θ x),mul_comm (P x),add_comm]
    have hR (x : ℝ) : (χ x*P x) • b x = P x • (χ x • b x) := by rw [smul_smul,mul_comm]
    simp only [hL,hR,integral_add hiθ hi₂] at ht
    have htail := pairing_tail θ hi g hg
    change (∫ x, θ x • tailInt g x) = ∫ x, P x • (deriv χ x • u x + χ x • b x) at htail
    simp only [smul_add,integral_add hi₂ hi₃] at htail
    simp only [smul_sub]
    rw [integral_sub hiθ hiF]
    simp only [F,smul_neg,integral_neg,htail]
    rw [sub_neg_eq_add,←add_assoc,ht,neg_add_cancel]
  · change ‖-tailInt g x‖ ≤ ∫ t, ‖g t‖
    rw [norm_neg]
    exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral hg.norm (.of_forall fun _ => norm_nonneg _))

end ThermalCrystals.Ground.ColumnEngine
