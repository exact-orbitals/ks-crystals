import ThermalCrystals.Ground.TheoremJBSourceTaylor
import ThermalCrystals.Ground.GenericAngularPolynomial
import ThermalCrystals.Ground.GenericAngularTaylorSelection

/-!
# Sphere coupling of two spherical harmonics with a smooth weight (`J4`)

For `d < k` and a weight `f` that is `C^{k-d}` on `ball 0 ρ` with `‖D^{k-d} f‖ ≤ C`,

`|∫_{S²} Y_{k,a}(ω) Y_{d,i}(ω) f(rω) dω| ≤ C r^{k-d}`   for `0 < r < ρ`.

Write `f = T + R` with `T` the Taylor polynomial of order `k - d - 1` at `0`. Each monomial of
`T` has degree `j ≤ k - d - 1`, so `j + d < k` and the coupling integral of `Y_{k,a}`, the monomial
and `Y_{d,i}` vanishes (`integral_Yk_polynomial_Yk`). The remainder satisfies
`|R(rω)| ≤ C r^{k-d}` (`taylor_remainder_ball_le`), and `∫ |Y_{k,a} Y_{d,i}| ≤ 1` by
`|xy| ≤ (x² + y²)/2` and the normalization `∫ Y² = 1`.
-/

noncomputable section

open MeasureTheory Metric Set MvPolynomial
open scoped Nat

namespace ThermalCrystals.Ground

open ColumnEngine

private theorem integrable_of_continuous_sphere {F : sphere (0 : Phys) 1 → ℝ}
    (hF : Continuous F) : Integrable F sphMeasure := by
  haveI : CompactSpace (sphere (0 : Phys) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact hF.integrable_of_hasCompactSupport (isClosed_tsupport F).isCompact

private theorem continuous_Yk_sphere (e : SphIdx) :
    Continuous (fun ω : sphere (0 : Phys) 1 => Yk e ω) :=
  (continuous_Yk e).comp continuous_subtype_val

private theorem integral_abs_Yk_mul_Yk_le_one (e e' : SphIdx) :
    ∫ ω : sphere (0 : Phys) 1, |Yk e ω * Yk e' ω| ∂sphMeasure ≤ 1 := by
  have hc := continuous_Yk_sphere e
  have hc' := continuous_Yk_sphere e'
  have hle : ∀ ω : sphere (0 : Phys) 1,
      |Yk e ω * Yk e' ω| ≤ (Yk e ω * Yk e ω + Yk e' ω * Yk e' ω) / 2 := by
    intro ω
    rw [abs_mul]
    nlinarith [sq_nonneg (|Yk e ω| - |Yk e' ω|), sq_abs (Yk e ω), sq_abs (Yk e' ω)]
  calc ∫ ω, |Yk e ω * Yk e' ω| ∂sphMeasure
      ≤ ∫ ω, (Yk e ω * Yk e ω + Yk e' ω * Yk e' ω) / 2 ∂sphMeasure :=
        integral_mono (integrable_of_continuous_sphere (hc.mul hc').abs)
          (integrable_of_continuous_sphere (((hc.mul hc).add (hc'.mul hc')).div_const 2)) hle
    _ = 1 := by
        rw [integral_div, integral_add
          (integrable_of_continuous_sphere (F := fun ω => Yk e ω * Yk e ω) (hc.mul hc))
          (integrable_of_continuous_sphere (F := fun ω => Yk e' ω * Yk e' ω) (hc'.mul hc')),
          integral_Yk_mul, integral_Yk_mul]
        simp

/-- **Sphere coupling Taylor bound.** -/
theorem sphere_coupling_taylor_le {f : Phys → ℝ} {ρ C : ℝ} {d k : ℕ} (hdk : d < k)
    (hf : ContDiffOn ℝ ((k - d : ℕ)) f (Metric.ball 0 ρ))
    (hb : ∀ x ∈ Metric.ball (0 : Phys) ρ, ‖iteratedFDeriv ℝ (k - d) f x‖ ≤ C)
    (a : Fin (2 * k + 1)) (i : Fin (2 * d + 1)) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    |∫ ω : Metric.sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω * f (r • (ω : Phys))
        ∂sphMeasure| ≤ C * r ^ (k - d) := by
  classical
  set N := k - d - 1 with hN
  have hkd : k - d = N + 1 := by omega
  have hρ : 0 < ρ := hr.trans hrρ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 (mem_ball_self hρ))
  have hmem : ∀ ω : sphere (0 : Phys) 1, r • (ω : Phys) ∈ ball (0 : Phys) ρ := by
    intro ω
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      norm_eq_of_mem_sphere ω, mul_one]
    exact hrρ
  have hcont_smul : Continuous (fun ω : sphere (0 : Phys) 1 => r • (ω : Phys)) :=
    continuous_subtype_val.const_smul r
  have hYk := continuous_Yk_sphere ⟨k, a⟩
  have hYd := continuous_Yk_sphere ⟨d, i⟩
  have hfc : Continuous (fun ω : sphere (0 : Phys) 1 => f (r • (ω : Phys))) :=
    hf.continuousOn.comp_continuous hcont_smul hmem
  -- The Taylor polynomial in monomial form.
  let c : (j : ℕ) → (Fin j → Fin 3) → ℝ := fun j ι => iteratedFDeriv ℝ j f 0 (unitVecs ι)
  have hT_eq : ∀ ω : sphere (0 : Phys) 1, taylorPolyAt f N 0 (r • (ω : Phys)) =
      ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
        ((j ! : ℝ)⁻¹ * r ^ j * c j ι) * peval (angularJetMonomial ι) ω := by
    intro ω
    rw [taylorPolyAt_zero_eq_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ι _ => ?_
    rw [peval_angularJetMonomial]
    have hprod : (∏ t, (r • (ω : Phys)) (ι t)) = r ^ j * ∏ t, (ω : Phys) (ι t) := by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    ring
  have hTc : Continuous (fun ω : sphere (0 : Phys) 1 => taylorPolyAt f N 0 (r • (ω : Phys))) := by
    have : (fun ω : sphere (0 : Phys) 1 => taylorPolyAt f N 0 (r • (ω : Phys))) =
        fun ω : sphere (0 : Phys) 1 => ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
          ((j ! : ℝ)⁻¹ * r ^ j * c j ι) * peval (angularJetMonomial ι) (ω : Phys) := funext hT_eq
    rw [this]
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun ι _ => ?_
    exact continuous_const.mul ((continuous_peval _).comp continuous_subtype_val)
  -- The polynomial part integrates to zero.
  have hT0 : ∫ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω *
      taylorPolyAt f N 0 (r • (ω : Phys)) ∂sphMeasure = 0 := by
    have hpoint : ∀ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω *
        taylorPolyAt f N 0 (r • (ω : Phys)) =
        ∑ j ∈ Finset.range (N + 1), ∑ ι : Fin j → Fin 3,
          ((j ! : ℝ)⁻¹ * r ^ j * c j ι) *
            (Yk ⟨k, a⟩ ω * peval (angularJetMonomial ι) ω * Yk ⟨d, i⟩ ω) := by
      intro ω
      rw [hT_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ι _ => ?_
      ring
    simp_rw [hpoint]
    have hint : ∀ (j : ℕ) (ι : Fin j → Fin 3), Integrable (fun ω : sphere (0 : Phys) 1 =>
        ((j ! : ℝ)⁻¹ * r ^ j * c j ι) *
          (Yk ⟨k, a⟩ ω * peval (angularJetMonomial ι) ω * Yk ⟨d, i⟩ ω)) sphMeasure :=
      fun j ι => integrable_of_continuous_sphere (continuous_const.mul
        ((hYk.mul ((continuous_peval _).comp continuous_subtype_val)).mul hYd))
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun ι _ => hint j ι]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [integral_finsetSum _ fun ι _ => hint j ι]
    refine Finset.sum_eq_zero fun ι _ => ?_
    rw [integral_const_mul]
    have hjN : j ≤ N := Finset.mem_range_succ_iff.mp hj
    rw [integral_Yk_polynomial_Yk (p := j) (angularJetMonomial ι)
      (angularJetMonomial_homogeneous ι).totalDegree_le ⟨k, a⟩ i (by simp; omega), mul_zero]
  -- Split and bound the remainder.
  have hsplit : ∫ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω * f (r • (ω : Phys))
      ∂sphMeasure = ∫ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω *
        (f (r • (ω : Phys)) - taylorPolyAt f N 0 (r • (ω : Phys))) ∂sphMeasure := by
    have h1 := integrable_of_continuous_sphere
      (F := fun ω => Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω * f (r • (ω : Phys))) ((hYk.mul hYd).mul hfc)
    have h2 := integrable_of_continuous_sphere
      (F := fun ω => Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω * taylorPolyAt f N 0 (r • (ω : Phys)))
      ((hYk.mul hYd).mul hTc)
    simp_rw [mul_sub]
    rw [integral_sub h1 h2, hT0, sub_zero]
  rw [hsplit]
  have hrem : ∀ ω : sphere (0 : Phys) 1,
      |f (r • (ω : Phys)) - taylorPolyAt f N 0 (r • (ω : Phys))| ≤ C * r ^ (k - d) := by
    intro ω
    have hf' : ContDiffOn ℝ (N + 1) f (ball (0 : Phys) ρ) := by
      have h := hf
      rw [hkd] at h
      exact_mod_cast h
    have hb' : ∀ x ∈ ball (0 : Phys) ρ, ‖iteratedFDeriv ℝ (N + 1) f x‖ ≤ C := by
      rw [← hkd]; exact hb
    have h := taylor_remainder_ball_le (N := N) hf' hb' (hmem ω)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere ω, mul_one] at h
    rw [hkd]
    exact h
  calc |∫ ω : sphere (0 : Phys) 1, Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω *
        (f (r • (ω : Phys)) - taylorPolyAt f N 0 (r • (ω : Phys))) ∂sphMeasure|
      ≤ ∫ ω : sphere (0 : Phys) 1, |Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω *
        (f (r • (ω : Phys)) - taylorPolyAt f N 0 (r • (ω : Phys)))| ∂sphMeasure :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω : sphere (0 : Phys) 1, (C * r ^ (k - d)) * |Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω|
        ∂sphMeasure := by
        refine integral_mono (integrable_of_continuous_sphere
          ((hYk.mul hYd).mul (hfc.sub hTc)).abs)
          (integrable_of_continuous_sphere (continuous_const.mul (hYk.mul hYd).abs)) fun ω => ?_
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hrem ω) (abs_nonneg _)
    _ = (C * r ^ (k - d)) * ∫ ω : sphere (0 : Phys) 1, |Yk ⟨k, a⟩ ω * Yk ⟨d, i⟩ ω|
        ∂sphMeasure := integral_const_mul _ _
    _ ≤ (C * r ^ (k - d)) * 1 :=
        mul_le_mul_of_nonneg_left (integral_abs_Yk_mul_Yk_le_one _ _)
          (mul_nonneg hC (pow_nonneg hr.le _))
    _ = C * r ^ (k - d) := mul_one _

end ThermalCrystals.Ground
