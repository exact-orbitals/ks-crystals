module

public import ThermalCrystals.H1Basics

/-! An integrable function on the cell with vanishing Fourier coefficients is zero. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.Uniqueness

/-- An integrable function whose integrals against all continuous functions vanish is zero almost
everywhere. -/
theorem ae_zero_of_continuous_pairings {f : Cell → ℂ} (hf : Integrable f μcell)
    (hzero : ∀ g : Cell → ℝ, Continuous g → (∫ x, g x • f x ∂μcell) = 0) :
    f =ᵐ[μcell] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hf.locallyIntegrable
  intro s hs
  by_cases he : s = ∅
  · simp [he]
  have hsne : s.Nonempty := nonempty_iff_ne_empty.mpr he
  let g : ℕ → Cell → ℝ := fun n x => max (1 - ((n : ℝ) + 1) * Metric.infDist x s) 0
  have hcont (n) : Continuous (g n) :=
    (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt s))).max continuous_const
  have hgb (n : ℕ) (x : Cell) : 0 ≤ g n x ∧ g n x ≤ 1 := by
    refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
    have hd : 0 ≤ Metric.infDist x s := Metric.infDist_nonneg
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) hd]
  have hlim (x : Cell) : Tendsto (fun n => g n x • f x) atTop (𝓝 (s.indicator f x)) := by
    by_cases hx : x ∈ s
    · have hg (n) : g n x = 1 := by simp [g, Metric.infDist_zero_of_mem hx]
      simpa only [hg, one_smul, indicator_of_mem hx] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
    · have hd : 0 < Metric.infDist x s := (hs.isClosed.notMem_iff_infDist_pos hsne).mp hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist x s)
      have hN' : 1 < (N : ℝ) * Metric.infDist x s := (div_lt_iff₀ hd).mp hN
      rw [indicator_of_notMem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hg : g n x = 0 := by
        apply max_eq_right
        nlinarith [mul_le_mul_of_nonneg_right hcast hd.le]
      simp only [hg, zero_smul]
  have hI := tendsto_integral_of_dominated_convergence
    (F := fun n x => g n x • f x) (f := s.indicator f) (fun x => ‖f x‖)
    (fun n => (hcont n).aestronglyMeasurable.smul hf.1) hf.norm
    (fun n => Eventually.of_forall fun x => by
      change ‖g n x • f x‖ ≤ ‖f x‖
      rw [norm_smul, Real.norm_of_nonneg (hgb n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hgb n x).2)
    (Eventually.of_forall hlim)
  change Tendsto (fun n => ∫ x, g n x • f x ∂μcell) atTop
    (𝓝 (∫ x, s.indicator f x ∂μcell)) at hI
  rw [integral_indicator hs.measurableSet] at hI
  have ht (n) : (∫ x, g n x • f x ∂μcell) = 0 := hzero _ (hcont n)
  have hT : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (∫ x in s, f x ∂μcell)) := by
    simpa only [ht] using hI
  exact tendsto_nhds_unique hT tendsto_const_nhds
/-- An integrable function whose Fourier coefficients vanish is zero almost everywhere, because
the trigonometric polynomials are dense in the continuous functions. -/
theorem ae_zero_of_coeff_zero {f : Cell → ℂ} (hf : Integrable f μcell)
    (hcoeff : ∀ n, coeff f n = 0) : f =ᵐ[μcell] 0 := by
  have hgi (g : C(Cell, ℂ)) : Integrable (fun x => g x * f x) μcell :=
    hf.bdd_mul g.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => g.norm_coe_le_norm x)
  let T : C(Cell, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun g => ∫ x, g x * f x ∂μcell
    map_add' := by
      intro g h
      change (∫ x, ((g + h) x) * f x ∂μcell) = _
      simp only [ContinuousMap.add_apply, add_mul]
      exact integral_add (hgi g) (hgi h)
    map_smul' := by
      intro c g
      change (∫ x, (c * g x) * f x ∂μcell) = c * (∫ x, g x * f x ∂μcell)
      simp only [mul_assoc, integral_const_mul] }
  have hB (g : C(Cell, ℂ)) : ‖T g‖ ≤ (∫ x, ‖f x‖ ∂μcell) * ‖g‖ := by
    change ‖∫ x, g x * f x ∂μcell‖ ≤ _
    have hh := norm_integral_le_of_norm_le (f := fun x : Cell => g x * f x) (hf.norm.const_mul ‖g‖)
      (Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _))
    simpa only [integral_const_mul, integral_mul_const, mul_comm] using hh
  let Λ : C(Cell, ℂ) →L[ℂ] ℂ := T.mkContinuous (∫ x, ‖f x‖ ∂μcell) hB
  have hspan : Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin 3))) ≤ Λ.ker := by
    apply Submodule.span_le.mpr
    rintro g ⟨n, rfl⟩
    change (∫ x, UnitAddTorus.mFourier n x * f x ∂μcell) = 0
    simpa only [coeff, neg_neg] using hcoeff (-n)
  have hall : (⊤ : Submodule ℂ C(Cell, ℂ)) ≤ Λ.ker := by
    rw [← UnitAddTorus.span_mFourier_closure_eq_top (d := Fin 3)]
    exact (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := Fin 3)))).topologicalClosure_minimal
      hspan Λ.isClosed_ker
  apply ae_zero_of_continuous_pairings hf
  intro g hg
  let gc : C(Cell, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hg⟩
  have hz := hall (show gc ∈ (⊤ : Submodule ℂ C(Cell, ℂ)) from Submodule.mem_top)
  change (∫ x, (g x : ℂ) * f x ∂μcell) = 0 at hz
  simpa only [Complex.real_smul] using hz
end ThermalCrystals.Uniqueness
