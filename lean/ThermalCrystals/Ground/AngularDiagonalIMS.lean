module

public import ThermalCrystals.Ground.AngularOriginalForm

/-! # Spectator localization and coercivity for the angular diagonal -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.ColumnRegularity

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "μ" => (volume : Measure Phys)
local notation "V" => Lp Q 2 μ
local notation "Form" => Q →L⋆[ℂ] Q →L[ℂ] ℂ

/-- The localization formula in the spectators and the lower bound of
the shifted form hold at each point and are integrated. The loss is the sum over the
spectator derivative multipliers, with coefficient one half. -/
theorem angular_original_form_diagonal [TopologicalSpace.SeparableSpace Q] {ι : Type*} [Fintype ι]
    (A : Phys → Form) {U : Set Phys} (mU : MeasurableSet U)
    (s : ∀ f h, ContinuousOn (fun x => A x f h) U) {K : ℝ}
    (cap : ∀ x∈U, ∀ f h, ‖A x f h‖≤K*‖f‖*‖h‖)
    (J B : Q →L[ℂ] Q) (E : Q →L[ℂ] H) (cost : ι → Q →L[ℂ] H) (σ : ℝ)
    (ims : ∀ x∈U, ∀ f, (A x (J f) (J f)).re = (A x (B f) f).re + (∑ i, ‖cost i f‖^2)/2)
    (coercive : ∀ x∈U, ∀ f, ‖f‖^2 ≤ (A x f f).re + σ*‖E f‖^2)
    (k : ℕ) (w u : V) (g : ℝ → ℝ) (hg : MemLp (fun x : Phys => g ‖x‖) ∞ μ)
    (inside : ∀ x : Phys, x∉U → g ‖x‖=0)
    (test : ⇑w =ᵐ[μ] fun x => (g ‖x‖)^2 • B (angularTail k u x)) :
    let v := angularTail k u
    (∫ x : Phys, ‖g ‖x‖ • J (v x)‖^2) ≤ (∫ x, A x (w x) (v x)).re +
      (∑ i, ∫ x : Phys, ‖g ‖x‖ • cost i (v x)‖^2)/2 + σ*(∫ x : Phys, ‖g ‖x‖ • E (J (v x))‖^2) := by
  intro v
  let mass := fun x : Phys => ‖g ‖x‖ • E (J (v x))‖^2
  let loss := fun (i : ι) (x : Phys) => ‖g ‖x‖ • cost i (v x)‖^2
  let q := fun x : Phys => A x (w x) (v x)
  have off : ∀ᵐ x ∂μ, x∉U → w x=0 := by
    filter_upwards [test] with x h hx
    simp [h,inside x hx]
  have iq : Integrable q μ := chartForm_pair_integrable_left A mU s cap w v off
  have im (T : Q →L[ℂ] H) : Integrable (fun x : Phys => ‖g ‖x‖ • T (v x)‖^2) μ := by
    have mem := hg.smul (r:=2) (T.comp_memLp v)
    exact (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem
  have ih : Integrable (fun x : Phys => ‖g ‖x‖ • J (v x)‖^2) μ := by
    have mem := hg.smul (r:=2) (J.comp_memLp v)
    exact (memLp_two_iff_integrable_sq_norm mem.aestronglyMeasurable).mp mem
  have il : Integrable (fun x => ∑ i, loss i x) μ := integrable_finsetSum _ (fun i _ => im (cost i))
  have first (T : Form) (r : ℝ) (p z : Q) : T (r • p) z = (r:ℂ)*T p z := by simp [←Complex.coe_smul]
  have point : ∀ᵐ x ∂μ, ‖g ‖x‖ • J (v x)‖^2 ≤ (q x).re + (∑ i, loss i x)/2 + σ*mass x := by
    filter_upwards [test] with x hw
    by_cases hx : x∈U
    · have lower := coercive x hx (J (v x))
      rw [ims x hx (v x)] at lower
      have bound := mul_le_mul_of_nonneg_left lower (sq_nonneg (g ‖x‖))
      change w x=(g ‖x‖)^2 • B (v x) at hw
      simp only [q,hw,first,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,loss,mass,
        norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←Finset.mul_sum]
      linarith only [bound]
    · simp [q,hw,mass,loss,inside _ hx]
  have reInt : Integrable (fun x => (q x).re) μ := iq.re
  have massInt : Integrable mass μ := im (E.comp J)
  have loInt : Integrable (fun x => (∑ i, loss i x)/2) μ := il.div_const 2
  have totalInt : Integrable (fun x => (q x).re+(∑ i,loss i x)/2) μ := reInt.add loInt
  have bound := integral_mono_ae ih (totalInt.add (massInt.const_mul σ)) point
  calc _ ≤ ∫ x : Phys, (q x).re+(∑ i,loss i x)/2+σ*mass x := bound
       _ = (∫ x, (q x).re)+(∑ i, ∫ x, loss i x)/2+σ*∫ x, mass x := by
             rw [integral_add totalInt (massInt.const_mul σ),integral_add reInt loInt,
               integral_div,integral_finsetSum _ (fun i _ => (show Integrable (loss i) μ from im (cost i))),integral_const_mul]
       _ = _ := by rw [show (∫ x, (q x).re)=(∫ x, q x).re from integral_re iq]

end ThermalCrystals.Ground.ColumnRegularity
