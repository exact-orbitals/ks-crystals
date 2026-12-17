import ThermalCrystals.Ground.TwoHoleTailYLeavesStatements
import Mathlib
/-!
# `DifferenceQuotientBound`: a weak derivative bounds every difference quotient

If `u, g ∈ L²(ℝⁿ; B)` and `g` is the weak derivative of `u` in direction `j`, then every difference
quotient of `u` in direction `j` has `L²` mass at most `∫ ‖g‖²`.

Route: the weak identity gives `h⁻¹ (u(· + h e) - u) = ∫₀¹ g(· + s h e) ds` almost everywhere
(`weak_identity`, `ae_eq_of_integral_contDiff_smul_eq`); Jensen on the probability measure
`Icc 0 1` and translation invariance bound the `L²` mass of the right-hand side (`Gh_bound`).
-/

noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ThermalCrystals.Ground.DifferenceQuotientBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
abbrev nu : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
instance : IsProbabilityMeasure nu := ⟨by simp [nu]⟩
theorem shear_mp (w : E) :
    MeasurePreserving (fun p : ℝ × E => (p.1, p.2 + p.1 • w)) (nu.prod volume) (nu.prod volume) := by
  refine MeasurePreserving.skew_product (g := fun (s : ℝ) (x : E) => x + s • w) (MeasurePreserving.id nu)
    (by fun_prop) ?_
  exact ae_of_all _ fun s => (measurePreserving_add_right volume (s • w)).map_eq
theorem memLp_shear {B : Type*} [NormedAddCommGroup B] {f : E → B} (hf : MemLp f 2 volume)
    (w : E) : MemLp (fun p : ℝ × E => f (p.2 + p.1 • w)) 2 (nu.prod volume) := by
  have h1 : MemLp (fun p : ℝ × E => f p.2) 2 (nu.prod volume) :=
    hf.comp_measurePreserving (measurePreserving_snd (μ := nu) (ν := volume))
  exact h1.comp_measurePreserving (shear_mp w)

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

theorem memLp_K {g : E → B} (hg : MemLp g 2 volume) (w : E) :
    MemLp (fun p : E × ℝ => g (p.1 + p.2 • w)) 2 (volume.prod nu) := by
  have := (memLp_shear hg w).comp_measurePreserving
    (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := nu))
  exact this

/-- Jensen on a slice. -/
theorem jensen_slice {g : E → B} (hg : StronglyMeasurable g) (w x : E)
    (hx : Integrable (fun s : ℝ => ‖g (x + s • w)‖ ^ 2) nu) :
    ‖∫ s, g (x + s • w) ∂nu‖ ^ 2 ≤ ∫ s, ‖g (x + s • w)‖ ^ 2 ∂nu := by
  have hmeas : StronglyMeasurable (fun s : ℝ => g (x + s • w)) :=
    hg.comp_measurable (by fun_prop)
  have hm : MemLp (fun s : ℝ => g (x + s • w)) 2 nu :=
    (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hx
  have hi : Integrable (fun s : ℝ => g (x + s • w)) nu :=
    hm.integrable (by norm_num)
  have h1 : ‖∫ s, g (x + s • w) ∂nu‖ ≤ ∫ s, ‖g (x + s • w)‖ ∂nu := norm_integral_le_integral_norm _
  have h2 : (∫ s, ‖g (x + s • w)‖ ∂nu) ^ 2 ≤ ∫ s, ‖g (x + s • w)‖ ^ 2 ∂nu :=
    (convexOn_pow 2).map_integral_le (continuousOn_pow 2) isClosed_Ici
      (ae_of_all _ fun s => norm_nonneg _) hi.norm hx
  calc ‖∫ s, g (x + s • w) ∂nu‖ ^ 2 ≤ (∫ s, ‖g (x + s • w)‖ ∂nu) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2


/-- the averaged function -/
def Gh (g : E → B) (w : E) (x : E) : B := ∫ s, g (x + s • w) ∂nu

theorem Gh_bound {g : E → B} (hg : StronglyMeasurable g) (hgL : MemLp g 2 volume) (w : E) :
    MemLp (Gh g w) 2 volume ∧ ∫ x, ‖Gh g w x‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := by
  set K : E × ℝ → B := fun p => g (p.1 + p.2 • w) with hKdef
  have hKs : StronglyMeasurable K := hg.comp_measurable (by fun_prop)
  have hK : MemLp K 2 (volume.prod nu) := memLp_K hgL w
  have hK2 : Integrable (fun p => ‖K p‖ ^ 2) (volume.prod nu) :=
    (memLp_two_iff_integrable_sq_norm hKs.aestronglyMeasurable).1 hK
  have hslice : ∀ᵐ x ∂(volume : Measure E), Integrable (fun s : ℝ => ‖K (x, s)‖ ^ 2) nu :=
    hK2.prod_right_ae
  have hJ : ∀ᵐ x ∂(volume : Measure E), ‖Gh g w x‖ ^ 2 ≤ ∫ s, ‖g (x + s • w)‖ ^ 2 ∂nu := by
    filter_upwards [hslice] with x hx
    exact jensen_slice hg w x hx
  have hint : Integrable (fun x : E => ∫ s, ‖K (x, s)‖ ^ 2 ∂nu) volume := hK2.integral_prod_left
  have hGm : AEStronglyMeasurable (Gh g w) volume := hKs.aestronglyMeasurable.integral_prod_right'
  have hGi : Integrable (fun x => ‖Gh g w x‖ ^ 2) volume := by
    refine hint.mono' (hGm.norm.pow 2) ?_
    filter_upwards [hJ] with x hx
    have : 0 ≤ ‖Gh g w x‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg this]
    exact hx
  refine ⟨(memLp_two_iff_integrable_sq_norm hGm).2 hGi, ?_⟩
  calc ∫ x, ‖Gh g w x‖ ^ 2 ≤ ∫ x, ∫ s, ‖K (x, s)‖ ^ 2 ∂nu := integral_mono_ae hGi hint hJ
    _ = ∫ p, ‖K p‖ ^ 2 ∂(volume.prod nu) := (integral_prod _ hK2).symm
    _ = ∫ s, ∫ x, ‖K (x, s)‖ ^ 2 ∂volume ∂nu := integral_prod_symm _ hK2
    _ = ∫ s, ∫ x, ‖g x‖ ^ 2 ∂volume ∂nu := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        exact integral_add_right_eq_self (fun x => ‖g x‖ ^ 2) (s • w)
    _ = _ := by simp


theorem ftc_cut {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (e x : E) (h : ℝ) (hh : h ≠ 0) :
    ∫ s, fderiv ℝ φ (x - s • (h • e)) e ∂nu = h⁻¹ * (φ x - φ (x - h • e)) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => φ (x - s • (h • e)))
      (-(h * fderiv ℝ φ (x - s • (h • e)) e)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x - s • (h • e)) (-(h • e)) s := by
      simpa using ((hasDerivAt_id s).smul_const (h • e)).const_sub x
    have h2 := (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x - s • (h • e))
    have := h2.comp_hasDerivAt s h1
    have e1 : (fderiv ℝ φ (x - s • (h • e))) (-(h • e)) = -(h * fderiv ℝ φ (x - s • (h • e)) e) := by
      simp [map_neg, map_smul]
    rw [e1] at this
    exact this
  have hc : Continuous fun s : ℝ => fderiv ℝ φ (x - s • (h • e)) e := by
    have : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    fun_prop
  have hint : IntervalIntegrable (fun s : ℝ => -(h * fderiv ℝ φ (x - s • (h • e)) e)) volume 0 1 :=
    (hc.const_smul h |>.neg).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) hint
  have hL : ∫ s, fderiv ℝ φ (x - s • (h • e)) e ∂nu = ∫ s in (0:ℝ)..1, fderiv ℝ φ (x - s • (h • e)) e := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have hR : ∫ s in (0:ℝ)..1, -(h * fderiv ℝ φ (x - s • (h • e)) e) =
      -(h * ∫ s in (0:ℝ)..1, fderiv ℝ φ (x - s • (h • e)) e) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rw [hR] at hFTC
  simp only [one_smul, zero_smul, sub_zero] at hFTC
  rw [hL]
  field_simp
  linarith

theorem psi_props {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (c : E) :
    ContDiff ℝ ∞ (fun y => φ (y - c)) ∧ HasCompactSupport (fun y => φ (y - c)) :=
  ⟨hφ.comp (contDiff_id.sub contDiff_const),
   hφc.comp_homeomorph (Homeomorph.subRight c)⟩

theorem weak_identity {u g : E → B} (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (e : E) (h : ℝ)
    (hh : h ≠ 0)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x e • u x = -∫ x, φ x • g x)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x • (h⁻¹ • (u (x + h • e) - u x)) = ∫ x, φ x • Gh g (h • e) x := by
  set w : E := h • e with hwdef
  have hφcont : Continuous φ := hφ.continuous
  have hDcont : Continuous (fun y => fderiv ℝ φ y e) := by
    have : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    fun_prop
  have hDc : HasCompactSupport (fun y => fderiv ℝ φ y e) := by
    have : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv (𝕜 := ℝ)
    exact this.comp_left (g := fun L : E →L[ℝ] ℝ => L e) (by simp)
  -- the product function
  set K : E × ℝ → B := fun p => g (p.1 + p.2 • w) with hKdef
  have hK : MemLp K 2 (volume.prod nu) := memLp_K hg w
  have hφ2 : MemLp (fun p : E × ℝ => φ p.1) 2 (volume.prod nu) :=
    (hφcont.memLp_of_hasCompactSupport (μ := (volume : Measure E)) (p := 2) hφc).comp_measurePreserving
      (measurePreserving_fst (μ := (volume : Measure E)) (ν := nu))
  have hP1 : Integrable (fun p : E × ℝ => φ p.1 • K p) (volume.prod nu) := by
    have := hφ2.smul hK (r := 1)
    exact memLp_one_iff_integrable.1 this
  set c : E × ℝ → ℝ := fun p => fderiv ℝ φ (p.1 - p.2 • w) e with hcdef
  have hc2 : MemLp c 2 (volume.prod nu) := by
    have h0 : MemLp (fun y => fderiv ℝ φ y e) 2 (volume : Measure E) :=
      hDcont.memLp_of_hasCompactSupport (μ := (volume : Measure E)) (p := 2) hDc
    have := memLp_K h0 (-w)
    simpa [hcdef, sub_eq_add_neg] using this
  have hu2 : MemLp (fun p : E × ℝ => u p.1) 2 (volume.prod nu) :=
    hu.comp_measurePreserving (measurePreserving_fst (μ := (volume : Measure E)) (ν := nu))
  have hP2 : Integrable (fun p : E × ℝ => c p • u p.1) (volume.prod nu) :=
    memLp_one_iff_integrable.1 (hc2.smul hu2 (r := 1))
  -- local integrability facts
  have hLu : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  have hu_w : MemLp (fun x => u (x + w)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume w)
  have hLuw : LocallyIntegrable (fun x => u (x + w)) volume := hu_w.locallyIntegrable (by norm_num)
  have hI_a : Integrable (fun x => φ x • u x) volume :=
    hLu.integrable_smul_left_of_hasCompactSupport hφcont hφc
  have hI_b : Integrable (fun x => φ x • u (x + w)) volume :=
    hLuw.integrable_smul_left_of_hasCompactSupport hφcont hφc
  have hI_c : Integrable (fun x => φ (x - w) • u x) volume :=
    hLu.integrable_smul_left_of_hasCompactSupport (psi_props hφ hφc w).1.continuous
      (psi_props hφ hφc w).2
  -- E1
  have E1 : ∫ p, φ p.1 • K p ∂(volume.prod nu) = ∫ x, φ x • Gh g w x := by
    rw [integral_prod _ hP1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hKdef, Gh]
    rw [integral_smul]
  -- E2
  have E2 : ∫ p, φ p.1 • K p ∂(volume.prod nu) = -∫ p, c p • u p.1 ∂(volume.prod nu) := by
    rw [integral_prod_symm _ hP1, integral_prod_symm _ hP2, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    have h1 : ∫ x, φ x • g (x + s • w) = ∫ x, φ (x - s • w) • g x :=
      integral_add_right_eq_self (fun y => φ (y - s • w) • g y) (s • w) |>.symm.trans (by simp) |>.symm
    simp only [hKdef, hcdef]
    rw [h1]
    have := hw (fun y => φ (y - s • w)) (psi_props hφ hφc _).1 (psi_props hφ hφc _).2
    simp only [fderiv_comp_sub] at this
    rw [this, neg_neg]
  -- E3
  have E3 : ∫ p, c p • u p.1 ∂(volume.prod nu) =
      ∫ x, (h⁻¹ * (φ x - φ (x - w))) • u x := by
    rw [integral_prod _ hP2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hcdef]
    rw [integral_smul_const, ftc_cut hφ e x h hh]
  -- E4
  have E4 : ∫ x, φ x • (h⁻¹ • (u (x + w) - u x)) = -∫ x, (h⁻¹ * (φ x - φ (x - w))) • u x := by
    have p1 : ∀ x, φ x • (h⁻¹ • (u (x + w) - u x)) =
        h⁻¹ • (φ x • u (x + w)) - h⁻¹ • (φ x • u x) := by
      intro x; rw [smul_sub, smul_sub, smul_comm (φ x) h⁻¹, smul_comm (φ x) h⁻¹]
    have p2 : ∀ x, -((h⁻¹ * (φ x - φ (x - w))) • u x) =
        h⁻¹ • (φ (x - w) • u x) - h⁻¹ • (φ x • u x) := by
      intro x; rw [mul_sub, sub_smul, mul_smul, mul_smul]; simp
    simp_rw [p1]
    rw [← integral_neg]
    simp_rw [p2]
    have h3 : ∫ x, φ x • u (x + w) = ∫ x, φ (x - w) • u x :=
      (integral_add_right_eq_self (fun y => φ (y - w) • u y) w).symm.trans (by simp) |>.symm
    rw [integral_sub (f := fun x => h⁻¹ • (φ x • u (x + w))) (g := fun x => h⁻¹ • (φ x • u x))
        (hI_b.smul h⁻¹) (hI_a.smul h⁻¹),
      integral_sub (f := fun x => h⁻¹ • (φ (x - w) • u x)) (g := fun x => h⁻¹ • (φ x • u x))
        (hI_c.smul h⁻¹) (hI_a.smul h⁻¹),
      integral_smul, integral_smul, integral_smul, h3]
  rw [E4, ← E3, ← E1, E2]

theorem diffQuot_le {u g : E → B} (hu : MemLp u 2 volume) (hgs : StronglyMeasurable g)
    (hg : MemLp g 2 volume) (e : E) (h : ℝ) (hh : h ≠ 0)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, fderiv ℝ φ x e • u x = -∫ x, φ x • g x) :
    ∫ x, ‖h⁻¹ • (u (x + h • e) - u x)‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 := by
  have hu_w : MemLp (fun x => u (x + h • e)) 2 volume :=
    hu.comp_measurePreserving (measurePreserving_add_right volume (h • e))
  have hT : MemLp (fun x => h⁻¹ • (u (x + h • e) - u x)) 2 volume :=
    (hu_w.sub hu).const_smul h⁻¹
  obtain ⟨hG, hGle⟩ := Gh_bound hgs hg (h • e)
  have hae : ∀ᵐ x ∂(volume : Measure E), h⁻¹ • (u (x + h • e) - u x) = Gh g (h • e) x :=
    ae_eq_of_integral_contDiff_smul_eq (hT.locallyIntegrable (by norm_num))
      (hG.locallyIntegrable (by norm_num))
      (fun φ hφ hφc => weak_identity hu hg e h hh hw hφ hφc)
  calc ∫ x, ‖h⁻¹ • (u (x + h • e) - u x)‖ ^ 2 = ∫ x, ‖Gh g (h • e) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with x hx
        rw [hx]
    _ ≤ _ := hGle

end DifferenceQuotientBound

theorem differenceQuotientBound_weakDeriv_diffQuot_holds : differenceQuotientBound_weakDeriv_diffQuot_statement := by
  intro B _ _ _ _ n u g j hw h hh
  exact DifferenceQuotientBound.diffQuot_le (Lp.memLp u) (Lp.stronglyMeasurable g) (Lp.memLp g)
    (EuclideanSpace.single j 1) h hh hw

end ThermalCrystals.Ground
