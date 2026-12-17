import ThermalCrystals.R1
import ThermalCrystals.WeakCompact
import ThermalCrystals.GridRiemann
import ThermalCrystals.Rellich
import ThermalCrystals.KatoLp

/-!
# Components of passage to the Brillouin-zone inverse

This module checks the limiting potential's function space and the varying-integrand
Riemann-sum step. It does not construct the limiting fibre operators or prove NodePassage.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace ThermalCrystals.Passage

/-- The potential exponent remains strictly above the three-dimensional Kato threshold. -/
theorem p0_gt_three_halves {p : ℝ} (hp : 3 / 2 < p) : 3 / 2 < p0 p := by
  exact lt_min hp (by norm_num)

/-- The residual exponent is strictly larger than the potential exponent. -/
theorem residual_exponent_gt_p0 {p : ℝ} (hp : 3 / 2 < p) :
    p0 p < 3 * p0 p / (2 * (3 - p0 p)) := by
  have hlo := p0_gt_three_halves hp
  have hhi : p0 p ≤ 2 := min_le_right _ _
  apply (lt_div_iff₀ (by linarith : 0 < 2 * (3 - p0 p))).2
  nlinarith

/-- Weak extraction for the actual residual exponent in `NodePassage`. -/
theorem residual_weak_subseq {p C : ℝ} (hp : 3 / 2 < p) {b : ℕ → Cell → ℝ}
    (hb : ∀ j, MemLp (b j) (residExp p) μcell)
    (hC : ∀ j, eLpNorm (b j) (residExp p) μcell ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (b₀ : Cell → ℝ), StrictMono φ ∧
      MemLp b₀ (residExp p) μcell ∧
      eLpNorm b₀ (residExp p) μcell ≤ ENNReal.ofReal C ∧
      ∀ h : Cell → ℝ,
        MemLp h (ENNReal.ofReal ((3 * p0 p / (2 * (3 - p0 p))) /
          ((3 * p0 p / (2 * (3 - p0 p))) - 1))) μcell →
        Tendsto (fun j => ∫ θ, b (φ j) θ * h θ ∂μcell) atTop
          (𝓝 (∫ θ, b₀ θ * h θ ∂μcell)) := by
  exact weak_subseq (by linarith [p0_gt_three_halves hp, residual_exponent_gt_p0 hp]) hb hC

/-- Division by the positive density floor preserves the Laplacian's Lp class. -/
theorem singular_part_memLp {q : ℝ≥0∞} {g ρ : Cell → ℝ} {m : ℝ}
    (hg : MemLp g q μcell) (hρ : AEStronglyMeasurable ρ μcell) (hm : 0 < m)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ ρ θ) :
    MemLp (fun θ => g θ / (4 * ρ θ)) q μcell := by
  have hden : MemLp (fun θ => (4 * ρ θ)⁻¹) ∞ μcell := by
    apply MemLp.of_bound
      (aemeasurable_const.mul hρ.aemeasurable).inv.aestronglyMeasurable (1 / (4 * m))
    filter_upwards [hfloor] with θ hθ
    have hpos : 0 < 4 * ρ θ := by linarith
    change ‖(4 * ρ θ)⁻¹‖ ≤ 1 / (4 * m)
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by positivity : 0 < 4 * m) (by linarith : 4 * m ≤ 4 * ρ θ))
  simpa only [div_eq_mul_inv, Pi.mul_def] using hg.mul hden

/-- The weak residual limit and the limiting singular term give a genuine L^(p0) Kato
potential. No spectral representation
or density equality is inferred here. -/
theorem limit_potential_kato {L : Lattice} {p : ℝ} (hp : 3 / 2 < p)
    {g ρ b : Cell → ℝ} {m : ℝ}
    (hg : MemLp g (ENNReal.ofReal (p0 p)) μcell)
    (hρ : AEStronglyMeasurable ρ μcell) (hm : 0 < m)
    (hfloor : ∀ᵐ θ ∂μcell, m ≤ ρ θ) (hb : MemLp b (residExp p) μcell) :
    MemLp (fun θ => g θ / (4 * ρ θ) + b θ) (ENNReal.ofReal (p0 p)) μcell ∧
      Kato L (fun θ => g θ / (4 * ρ θ) + b θ) := by
  have hb0 : MemLp b (ENNReal.ofReal (p0 p)) μcell :=
    hb.mono_exponent (ENNReal.ofReal_le_ofReal (residual_exponent_gt_p0 hp).le)
  have hv := (singular_part_memLp hg hρ hm hfloor).add hb0
  exact ⟨hv, kato_of_memLp L (p0_gt_three_halves hp) hv⟩

/-- Replacing a grid integrand by another changes the grid average by at most their
uniform error at grid nodes. No integral of an unintegrable function is used. -/
theorem grid_avg_sub_grid_avg_le {G : ℕ} (hG : 0 < G)
    {f g : (Fin 3 → ℝ) → ℝ} {δ : ℝ}
    (hδ : ∀ j : Fin 3 → Fin G, |f (gridPoint G j) - g (gridPoint G j)| ≤ δ) :
    |((G : ℝ) ^ 3)⁻¹ * (∑ j : Fin 3 → Fin G, f (gridPoint G j)) -
      ((G : ℝ) ^ 3)⁻¹ * (∑ j : Fin 3 → Fin G, g (gridPoint G j))| ≤ δ := by
  have hG0 : (0 : ℝ) < G := by exact_mod_cast hG
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hG0.le _))]
  calc
    _ ≤ ((G : ℝ) ^ 3)⁻¹ * ∑ j : Fin 3 → Fin G,
        |f (gridPoint G j) - g (gridPoint G j)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((G : ℝ) ^ 3)⁻¹ * ∑ _j : Fin 3 → Fin G, δ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hδ j) (by positivity)
    _ = δ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp

section InverseMaps

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Uniformly bounded linear maps that tend pointwise to zero tend uniformly on each
compact set. This supplies the compact-test-set argument used when converting weak potential
convergence to form-norm convergence; compactness of the relevant product set is separate. -/
theorem uniform_on_compact_of_pointwise (T : ℕ → E →L[𝕜] F) {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ n, ‖T n‖ ≤ C)
    (hpoint : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 0))
    {S : Set E} (hS : IsCompact S) :
    TendstoUniformlyOn (fun n x => T n x) (fun _ => 0) atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let δ : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, _htS, htfin, hcover⟩ := hS.finite_cover_balls hδ
  have hnet : ∀ᶠ n in atTop, ∀ z ∈ t, ‖T n z‖ < ε / 2 := by
    apply (eventually_all_finite htfin).2
    intro z _
    have ht : Tendsto (fun n => ‖T n z‖) atTop (𝓝 0) := by
      simpa using (hpoint z).norm
    exact (tendsto_order.mp ht).2 (ε / 2) (by positivity)
  filter_upwards [hnet] with n hn x hx
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (hcover hx)
  have hdist : ‖x - z‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hxz
  have hCd : C * δ ≤ ε / 2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (C + 1))).mpr
    nlinarith
  rw [dist_zero_left]
  calc
    ‖T n x‖ ≤ ‖T n z‖ + ‖T n (x - z)‖ := by
      have heq : T n x = T n z + T n (x - z) := by rw [map_sub]; abel
      rw [heq]
      exact norm_add_le _ _
    _ ≤ ‖T n z‖ + C * ‖x - z‖ :=
      add_le_add le_rfl (((T n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg _)))
    _ ≤ ‖T n z‖ + C * δ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist.le hC)
    _ < ε := by linarith [hn z hzt]

end InverseMaps

/-- The Fourier H¹ ball is a compact subset of L² classes. This lifts the
representative-level Rellich theorem, retaining its weighted bound at the limit. -/
theorem isCompact_h1_ball (C : ℝ) :
    IsCompact {F : Lp ℂ 2 μcell | MemH1 (F : Cell → ℂ) ∧
      (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) * ‖coeff (F : Cell → ℂ) n‖ ^ 2) ≤ C} := by
  apply IsSeqCompact.isCompact
  intro f hf
  obtain ⟨φ, hφ, g, hg, hCg, hconv⟩ := rellich (fun j θ => f j θ) C
    (fun j => (hf j).1) (fun j => (hf j).2)
  let G : Lp ℂ 2 μcell := hg.1.toLp g
  have hcoeff : ∀ n, coeff (G : Cell → ℂ) n = coeff g n :=
    fun n => coeff_congr_ae hg.1.coeFn_toLp n
  have hGH1 : MemH1 (G : Cell → ℂ) := by
    refine ⟨Lp.memLp G, ?_⟩
    simpa only [hcoeff] using hg.2
  have hGC : (∑' n, (1 + ∑ i, ((n i : ℝ)) ^ 2) *
      ‖coeff (G : Cell → ℂ) n‖ ^ 2) ≤ C := by
    simpa only [hcoeff] using hCg
  refine ⟨G, ⟨hGH1, hGC⟩, φ, hφ, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  refine hconv.congr fun j => ?_
  rw [Lp.edist_def]
  apply eLpNorm_congr_ae
  filter_upwards [hg.1.coeFn_toLp] with θ hθ
  simp only [Pi.sub_apply, G, hθ, Function.comp_apply]

end ThermalCrystals.Passage
