module

public import ThermalCrystals.Ground.AngularPolynomial
public import ThermalCrystals.Ground.AngularFormPair
public import Mathlib.Analysis.Calculus.Taylor

/-! # The angular Taylor remainder from bounds on the chart form derivatives -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Degree-j Taylor term of a Banach-valued form on the physical x-chart. -/
def angularTaylorTerm (F : Phys → K) (j : ℕ) (x : Phys) : K :=
  (j.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ j F 0 (fun _ => x)

private theorem radial_line_derivative {F : Phys → K} {U : Set Phys} (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ n F U) (x : Phys) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hin : t • x ∈ U)
    {j : ℕ} (hj : j ≤ n) :
    iteratedDerivWithin j (fun s : ℝ => F (s • x)) (Icc 0 1) t = iteratedFDeriv ℝ j F (t • x) (fun _ => x) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  have hu : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have htU : t ∈ L ⁻¹' U := hin
  have hrel : (j : WithTop ℕ∞) ≤ n := by exact_mod_cast hj
  have h₁ : ContDiffAt ℝ j F (L t) := ((hf.of_le hrel) _ hin).contDiffAt (hU.mem_nhds hin)
  have h₂ : ContDiffAt ℝ j (F ∘ L) t := h₁.comp t L.contDiff.contDiffAt
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hu.uniqueDiffOn hin hrel
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu.uniqueDiffOn h₂ htU,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn h₁ hin] at h
  change iteratedDerivWithin j (F ∘ L) (Icc 0 1) t = _
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedFDerivWithin_eq_iteratedFDeriv
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)) h₂ ht,h,ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L]

/-- A uniform bound on the (n+1)st Fréchet derivative on the segment gives an operator Taylor
remainder of order n+1. The form need only be smooth on the open chart containing that segment.
Constants and domains may vary with the other tag. -/
theorem angularTaylor_remainder {F : Phys → K} {U : Set Phys} (hU : IsOpen U) (n : ℕ)
    (hf : ContDiffOn ℝ (n+1) F U) (x : Phys) (hseg : ∀ t ∈ Icc (0:ℝ) 1, t • x ∈ U)
    {C : ℝ} (hjet : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (n+1) F (t • x)‖ ≤ C) :
    ‖F x - ∑ j ∈ Finset.range (n+1), angularTaylorTerm F j x‖ ≤ C*‖x‖^(n+1)/(n.factorial:ℝ) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  let f := F ∘ L
  have hn : ContDiffOn ℝ ((n+1:ℕ) : WithTop ℕ∞) F U := by simpa using hf
  have hr : ContDiffOn ℝ (n+1) f (Icc (0:ℝ) 1) :=
    hf.comp L.contDiff.contDiffOn hseg
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖iteratedDerivWithin (n+1) f (Icc 0 1) t‖ ≤ C*‖x‖^(n+1) := by
    rw [show iteratedDerivWithin (n+1) f (Icc 0 1) t = _ from radial_line_derivative hU hn x ht (hseg t ht) (le_refl _)]
    have h := (iteratedFDeriv ℝ (n+1) F (t • x)).le_opNorm (fun _ => x)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      h.trans (mul_le_mul_of_nonneg_right (hjet t ht) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have he := taylor_mean_remainder_bound hr (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) bound
  rw [taylor_within_apply] at he
  have term (j : ℕ) (hj : j ∈ Finset.range (n+1)) : ((j.factorial:ℝ)⁻¹*(1-0)^j) • iteratedDerivWithin j f (Icc 0 1) 0 = angularTaylorTerm F j x := by
    rw [show iteratedDerivWithin j f (Icc 0 1) 0 = _ from radial_line_derivative hU hn x
      (left_mem_Icc.mpr (by norm_num)) (hseg 0 (left_mem_Icc.mpr (by norm_num))) (Nat.le_of_lt (Finset.mem_range.mp hj))]
    simp [angularTaylorTerm]
  rw [Finset.sum_congr rfl term] at he
  simpa [f,L] using he

end ThermalCrystals.Ground.ColumnRegularity
