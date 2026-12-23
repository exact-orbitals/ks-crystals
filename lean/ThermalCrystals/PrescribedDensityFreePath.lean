module

public import ThermalCrystals.PrescribedDensityMass
public import ThermalCrystals.PrescribedDensityComparison
public import ThermalCrystals.PrescribedDensityReciprocal

/-! Along the free part of the homotopy, `t` times the corrected potential for the free density,
the only fixed point is the zero potential. -/

open MeasureTheory Filter
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity

theorem free_path_fixedPoint {L : Lattice} {β c t : ℝ} (hβ : 0 < β)
    (hc : 0 < c) (ht : 0 < t) (ht' : t < 1)
    {r g v e τ : Cell → ℝ} (hv : MemLp v 2 μcell) (B : BlochFDRep L β 0 v r)
    (hr : MemLp r ∞ μcell) (hH : MemH1 (fun x => (r x : ℂ)))
    (lap : IsLaplacian L r g) (hg : MemLp g 2 μcell)
    {m : ℝ} (hm : 0 < m) (floor : ∀ᵐ x ∂μcell, m ≤ r x)
    (orbital : ∀ᵐ x ∂μcell, g x / 4 = v x * r x + τ x - e x)
    (fixed : ∀ᵐ x ∂μcell, v x = t *
      correctedPotential L c (fun _ => freeDensity L β 0) 0 r e τ x) :
    v =ᵐ[μcell] 0 := by
  let d := freeDensity L β 0
  let M := massError L r (fun _ => d)
  let A := ∫ x, r x - d ∂μcell
  let J := ∫ x, v x * (r x - d) ∂μcell
  let D := ∫ x, g x / r x ∂μcell
  have hM : M = L.vol * A := by
    simp [M,A,massError,cellMeasure,integral_smul_measure,(vol_pos L).le]
  have hD : 0 ≤ D := reciprocal_laplacian_nonneg lap hH hg hm floor
  obtain ⟨C⟩ := free_blochFDRep L hβ 0
  have comparison := integrated_density_comparison hβ hv (MemLp.zero' : MemLp (0 : Cell → ℝ) 2 μcell)
    hr (memLp_const d) B C
  have hpair : (∫ x, (v x - 0) * (r x - d) ∂cellMeasure L) = L.vol * J := by
    simp [J,cellMeasure,integral_smul_measure,(vol_pos L).le]
  rw [hpair] at comparison
  have htest : (fun x => (1-t) * (v x * (r x - d))) =ᵐ[μcell]
      fun x => -t/4 * g x + t*d/4 * (g x / r x) + (t*c*M) * (r x - d) := by
    filter_upwards [fixed, orbital, floor] with x hφ hο hx
    have hp := (hm.trans_le hx).ne'
    change v x = t * ((0 / 4 + e x - τ x) / r x + c * M) at hφ
    have hφr : v x * r x = t * (e x - τ x + c * M * r x) := by
      rw [hφ, mul_assoc, add_mul, div_mul_cancel₀ _ hp]
      ring
    field_simp [hp]
    linear_combination 4 * (r x - d) * hφr + 4 * t * (r x - d) * hο
  have hgr : Integrable (fun x => g x / r x) μcell := by
    apply ((hg.integrable (by norm_num)).norm.div_const m).mono'
      (hg.aemeasurable.div hr.aemeasurable).aestronglyMeasurable
    filter_upwards [floor] with x hx
    change ‖g x / r x‖ ≤ ‖g x‖ / m
    rw [norm_div, Real.norm_of_nonneg (hm.trans_le hx).le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hm hx
  have ha : Integrable (fun x => (t*c*M) * (r x - d)) μcell := (lap.1.sub (integrable_const d)).const_mul (t*c*M)
  have hg₁ := lap.2.1.const_mul (-t/4)
  have hg₂ := hgr.const_mul (t*d/4)
  have hG : Integrable (fun x => -t/4*g x + t*d/4*(g x/r x)) μcell := hg₁.add hg₂
  have hint : (∫ x, (1-t) * (v x * (r x - d)) ∂μcell) = _ := integral_congr_ae htest
  rw [integral_const_mul, integral_add hG ha, integral_add hg₁ hg₂,
    integral_const_mul, integral_const_mul, integral_const_mul, laplacian_mean_zero lap] at hint
  change (1-t)*J = -t/4*0 + t*d/4*D + (t*c*M)*A at hint
  rw [hM] at hint
  have hd : 0 < d := freeDensity_pos L hβ 0
  have hterm : 0 ≤ (t*c*(L.vol*A))*A := by
    simpa only [mul_assoc, ← sq] using
      mul_nonneg (mul_nonneg (mul_nonneg ht.le hc.le) (vol_pos L).le) (sq_nonneg A)
  have hJ : 0 ≤ J := by
    have hprod : 0 ≤ (1-t)*J := by nlinarith [mul_nonneg (show 0 ≤ t*d/4 by positivity) hD]
    exact nonneg_of_mul_nonneg_right hprod (by linarith : 0 < 1-t)
  exact comparison.2 (le_antisymm comparison.1 (mul_nonneg (vol_pos L).le hJ))

end ThermalCrystals.PrescribedDensity
