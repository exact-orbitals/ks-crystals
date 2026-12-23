module

public import ThermalCrystals.Defs
public import ThermalCrystals.WeakCompact
public import ThermalCrystals.GridRiemann
public import ThermalCrystals.Rellich
public import ThermalCrystals.KatoLp

/-!
# Uniform convergence on compact sets, and compactness of the H¹ ball

Three facts used to pass to a limit of potentials: division by a density with a positive lower
bound preserves Lᵖ, bounded linear maps that converge pointwise converge uniformly on compact
sets, and the unit ball of H¹ of the cell is compact in L². -/

open MeasureTheory Filter Topology Set
open scoped ENNReal

@[expose] public noncomputable section

namespace ThermalCrystals.SpectralLimit

/-- If `g` is in Lᵖ and `ρ ≥ m > 0`, then `g / (4ρ)` is in Lᵖ. -/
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

section InverseMaps

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- Uniformly bounded linear maps that tend to zero pointwise tend to zero uniformly on every
compact set. -/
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

/-- A ball of H¹ is a compact subset of L² of the cell (Rellich). -/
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

end ThermalCrystals.SpectralLimit
