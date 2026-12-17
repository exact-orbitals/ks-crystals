import ThermalCrystals.R1

/-!
# Strong convergence of the singular part of the Bloch potential

The passage to the exact inverse uses the same
Laplacian and density representatives as the grid inverses. The reciprocal
bounds below use only the floors. All norms are on the reduced Haar cell and
none of the constants depend on a quasi-momentum or mesh.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.SmoothApprox

private theorem reciprocal_bound {d : Cell → ℝ} {m : ℝ}
    (hd : AEStronglyMeasurable d μcell) (hm : 0 < m) (hfloor : ∀ᵐ x ∂μcell, m ≤ d x) :
    eLpNorm (fun x => (4 * d x)⁻¹) ∞ μcell ≤ ENNReal.ofReal (4 * m)⁻¹ := by
  have hmeas : AEMeasurable (fun x => 4 * d x) μcell := aemeasurable_const.mul hd.aemeasurable
  have hi : AEStronglyMeasurable (fun x => (4 * d x)⁻¹) μcell := hmeas.inv.aestronglyMeasurable
  rw [eLpNorm_exponent_top hi]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hfloor] with x hx
  have hdpos := hm.trans_le hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)

private theorem mul_inf_bound {q : ℝ≥0∞} (hq : 0 < q) (u w : Cell → ℝ) :
    eLpNorm (fun x => u x * w x) q μcell ≤ eLpNorm u ∞ μcell * eLpNorm w q μcell :=
  eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := u) (f := w) q hq

/-- Uniform bound on the singular mesh terms, including the endpoint `p₀ = 2`. -/
theorem singular_norm_le {L : Lattice} {p : ℝ} {ρ : Cell → ℝ} (A : SmoothApprox L p ρ)
    (hp : 3 / 2 < p) (j : ℕ) :
    eLpNorm (fun x => A.gs j x / (4 * A.ρs j x)) (ENNReal.ofReal (p0 p)) μcell ≤
      ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K := by
  have hq : 0 < ENNReal.ofReal (p0 p) :=
    ENNReal.ofReal_pos.mpr (lt_min (by linarith) (by norm_num))
  simp_rw [div_eq_inv_mul]
  refine (mul_inf_bound hq _ _).trans (mul_le_mul' ?_ ?_)
  · exact reciprocal_bound (A.lap_j j).1.aestronglyMeasurable A.m_pos
      (.of_forall fun x => (A.bounds j x).1)
  · exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left p 2))).trans
      (A.lap_bound j)

/-- For the `SmoothApprox` and target of `NodePassage`, the actual singular
terms converge strongly in `L^(min p 2)`. No second Laplacian witness is chosen. -/
theorem singular_tendsto {L : Lattice} {p : ℝ} {ρ : Cell → ℝ} (A : SmoothApprox L p ρ)
    (hρ : R1Target L p ρ) (hp : 3 / 2 < p) :
    Tendsto (fun j => eLpNorm
      (fun x => A.gs j x / (4 * A.ρs j x) - A.g x / (4 * ρ x))
      (ENNReal.ofReal (p0 p)) μcell) atTop (𝓝 0) := by
  obtain ⟨m, hm, hfloor⟩ := hρ.floor
  let q := ENNReal.ofReal (p0 p)
  let D := ENNReal.ofReal (4 * m)⁻¹
  let B := ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K
  let invρ (x : Cell) := (4 * ρ x)⁻¹
  let s (j : ℕ) (x : Cell) := A.gs j x / (4 * A.ρs j x)
  have hq : 1 ≤ q := by
    have h : (1 : ℝ) ≤ p0 p := le_min (by linarith) (by norm_num)
    simpa [q] using ENNReal.ofReal_le_ofReal h
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hD : eLpNorm invρ ∞ μcell ≤ D := reciprocal_bound hρ.bounded.aestronglyMeasurable hm hfloor
  have hB (j : ℕ) : eLpNorm (s j) q μcell ≤ B := A.singular_norm_le hp j
  have hest (j : ℕ) :
      eLpNorm (fun x => s j x - A.g x / (4 * ρ x)) q μcell ≤
        D * (eLpNorm (A.gs j - A.g) q μcell +
          (4 * B) * eLpNorm (A.ρs j - ρ) ∞ μcell) := by
    let err (x : Cell) := (A.ρs j x - ρ x) * s j x
    have hid : (fun x => s j x - A.g x / (4 * ρ x)) =ᵐ[μcell]
        fun x => invρ x * ((A.gs j x - A.g x) + (-4 : ℝ) * err x) := by
      filter_upwards [hfloor] with x hx
      have h1 := hm.trans_le hx
      have h2 := A.m_pos.trans_le (A.bounds j x).1
      dsimp [err, s, invρ]
      field_simp
      ring
    rw [eLpNorm_congr_ae hid]
    refine (mul_inf_bound hqpos _ _).trans (mul_le_mul' hD ?_)
    change eLpNorm ((A.gs j - A.g) + (-4 : ℝ) • err) q μcell ≤ _
    refine (eLpNorm_add_le hq).trans (add_le_add le_rfl ?_)
    rw [eLpNorm_const_smul]
    have h4 : ‖(-4 : ℝ)‖ₑ = 4 := by rw [← ofReal_norm]; norm_num
    rw [h4, mul_assoc, mul_comm B]
    exact mul_le_mul' le_rfl ((mul_inf_bound hqpos (A.ρs j - ρ) (s j)).trans
      (mul_le_mul' le_rfl (hB j)))
  have hBfin : 4 * B ≠ ∞ := by dsimp [B]; finiteness
  have hprod := ENNReal.Tendsto.const_mul (a := 4 * B) A.unif (Or.inr hBfin)
  rw [mul_zero] at hprod
  have hsum := A.lap_conv.add hprod
  rw [add_zero] at hsum
  have hlim := ENNReal.Tendsto.const_mul (a := D) hsum (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  exact tendsto_const_nhds.squeeze hlim (fun _ => zero_le) hest

/-- The bound on the mesh Laplacians controls this approximation's own
limiting Laplacian in the potential exponent. -/
theorem laplacian_limit_norm_le {L : Lattice} {p : ℝ} {ρ : Cell → ℝ} (A : SmoothApprox L p ρ)
    (hp : 3 / 2 < p) : eLpNorm A.g (ENNReal.ofReal (p0 p)) μcell ≤ ENNReal.ofReal A.K := by
  have hq : 0 < ENNReal.ofReal (p0 p) :=
    ENNReal.ofReal_pos.mpr (lt_min (by linarith) (by norm_num))
  apply eLpNorm_le_of_tendstoInMeasure (f := A.gs) (u := atTop) (.of_forall fun j => ?_)
    (tendstoInMeasure_of_tendsto_eLpNorm hq.ne' A.lap_conv)
    (fun j => (A.lap_j j).2.1.aestronglyMeasurable)
  exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left p 2))).trans
    (A.lap_bound j)

/-- The same mesh-uniform singular bound holds at the limiting density. -/
theorem singular_limit_norm_le {L : Lattice} {p : ℝ} {ρ : Cell → ℝ} (A : SmoothApprox L p ρ)
    (hρ : R1Target L p ρ) (hp : 3 / 2 < p) :
    eLpNorm (fun x => A.g x / (4 * ρ x)) (ENNReal.ofReal (p0 p)) μcell ≤
      ENNReal.ofReal (4 * A.m)⁻¹ * ENNReal.ofReal A.K := by
  let s (j : ℕ) (x : Cell) := A.gs j x / (4 * A.ρs j x)
  have hq : 0 < ENNReal.ofReal (p0 p) :=
    ENNReal.ofReal_pos.mpr (lt_min (by linarith) (by norm_num))
  have hmeas (j : ℕ) : AEStronglyMeasurable (s j) μcell := by
    apply AEMeasurable.aestronglyMeasurable
    exact (A.lap_j j).2.1.aestronglyMeasurable.aemeasurable.div
      (aemeasurable_const.mul (A.lap_j j).1.aestronglyMeasurable.aemeasurable)
  exact eLpNorm_le_of_tendstoInMeasure (f := s) (.of_forall (A.singular_norm_le hp))
    (tendstoInMeasure_of_tendsto_eLpNorm hq.ne' (A.singular_tendsto hρ hp)) hmeas

end ThermalCrystals.SmoothApprox
