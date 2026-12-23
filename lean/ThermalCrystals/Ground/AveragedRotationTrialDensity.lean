module

public import ThermalCrystals.Ground.ColumnDensityTransport
public import ThermalCrystals.Ground.ColumnWithHoleForm
public import ThermalCrystals.Ground.PointTraceGlue
public import ThermalCrystals.Ground.OneHoleNuclearJetRegularity
public import ThermalCrystals.Ground.NucleiInBall

/-! # Mass and density of a cut-off column -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Spectator Transport FieldWeightedJets


/-- The expected number of spectators in a ball is the mass of the density in the ball. -/
theorem trial_ball_mass_of_column_count {S : Lattice} {n : ℕ}
    (v : ColumnSpace S n) (ρ : Cell → ℝ) (hρ : IsColumnDensity S v ρ) (hρm : Measurable ρ)
    (c : Phys) {R K : ℝ} (hfit : ChartFits S R) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hcount : (∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c R) q) ∂columnLaw S v) ≤
      ENNReal.ofReal K) :
    IntegrableOn (fun x => ρ (reducePosition S x)) (ball c R) ∧
      (∫ x in ball c R, ρ (reducePosition S x)) ≤ K := by
  let U := torusBall S c R
  let B := closedBall c R
  have hchart : MeasurePreserving (chartPoint S c) (cellMeasure S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  have hpre : chartPoint S c ⁻¹' B = U := by
    ext θ
    exact (show θ ∈ chartPoint S c ⁻¹' B ↔ ‖chartPoint S c θ - c‖ ≤ R from
      mem_closedBall_iff_norm).trans (mem_radialCoreBall_iff_chartPoint hfit le_rfl c θ).symm
  have hsub : B ⊆ hardyChartRegion S (centredChart S c) := by
    intro x hx
    exact closedBall_subset_chartRegion hfit c
      (closedBall_subset_closedBall (le_mul_of_one_le_left hR (by norm_num)) hx)
  have hres := hchart.restrict_preimage (show MeasurableSet B from measurableSet_closedBall)
  rw [hpre, Measure.restrict_restrict_of_subset hsub] at hres
  have hproj : MeasurePreserving (reducePosition S) ((volume : Measure Phys).restrict B)
      ((cellMeasure S).restrict U) := by
    refine ⟨measurable_reducePosition S, ?_⟩
    have hid : reducePosition S ∘ chartPoint S c = id := funext (reducePosition_chartPoint S c)
    rw [← hres.map_eq, Measure.map_map (measurable_reducePosition S) hres.measurable, hid,
      Measure.map_id]
  have hInt : IntegrableOn (fun x => ρ (reducePosition S x)) B :=
    hproj.integrable_comp_of_integrable hρ.1.integrableOn
  have hNonneg : 0 ≤ᵐ[(volume : Measure Phys).restrict B] fun x => ρ (reducePosition S x) :=
    hproj.quasiMeasurePreserving.ae (ae_restrict_of_ae (columnDensity_ae_nonneg hρ))
  have hmass : (∫ x in B, ρ (reducePosition S x)) ≤ K := by
    apply (ENNReal.ofReal_le_ofReal_iff hK).mp
    rw [ofReal_integral_eq_lintegral_ofReal hInt hNonneg]
    exact (hproj.lintegral_comp hρm.ennreal_ofReal).le.trans
      ((columnDensity_ball_mass hρ c R).le.trans hcount)
  refine ⟨hInt.mono_set ball_subset_closedBall, ?_⟩
  exact (setIntegral_mono_set hInt hNonneg
    (ae_of_all _ fun _ hx => ball_subset_closedBall hx)).trans hmass

/-- If one column law dominates another, so do the densities almost everywhere. -/
theorem trial_density_le_of_column_sq {S : Lattice} {n : ℕ}
    (v w : ColumnSpace S n) (ρv ρw : Cell → ℝ)
    (hv : IsColumnDensity S v ρv) (hw : IsColumnDensity S w ρw)
    (hρv : Measurable ρv) (hρw : Measurable ρw)
    (hsq : ∀ᵐ p ∂columnMeasure S n, ‖v p‖ ^ 2 ≤ 2 * ‖w p‖ ^ 2) :
    ∀ᵐ θ ∂cellMeasure S, ρv θ ≤ 2 * ρw θ := by
  classical
  let bad := {θ : Cell | 2 * ρw θ < ρv θ}
  let f := bad.indicator fun _ => (1 : ℝ)
  have hb : MeasurableSet bad := measurableSet_lt (measurable_const.mul hρw) hρv
  have hf : Measurable f := measurable_const.indicator hb
  have hf₀ θ : 0 ≤ f θ := indicator_nonneg (fun _ _ => zero_le_one) θ
  have hf₁ θ : |f θ| ≤ 1 := by
    rw [abs_of_nonneg (hf₀ θ)]
    by_cases h : θ ∈ bad
    · rw [show f θ = 1 from indicator_of_mem h _]
    · simp [f, indicator_of_notMem h]
  let A := fun p : ColumnIndex n => ∑ k, f (p.2.2 k).1
  have hA p : 0 ≤ A p := Finset.sum_nonneg fun k _ => hf₀ _
  have hAmeas : Measurable A := measurable_sum_spectators hf
  have hAbound p : ‖A p‖ ≤ (n : ℝ) := by
    rw [Real.norm_of_nonneg (hA p)]
    calc
      _ ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ =>
        (le_abs_self _).trans (hf₁ _)
      _ = _ := by simp
  have hi (u : ColumnSpace S n) :
      Integrable (fun p => A p * ‖u p‖ ^ 2) (columnMeasure S n) :=
    (integrable_norm_sq_Lp u).bdd_mul hAmeas.aestronglyMeasurable (ae_of_all _ hAbound)
  have hbig : Integrable (fun p => A p * (2 * ‖w p‖ ^ 2)) (columnMeasure S n) := by
    convert (hi w).const_mul 2 using 1
    funext p
    ring
  have hle := integral_mono_ae (hi v) hbig (hsq.mono fun p hp => mul_le_mul_of_nonneg_left hp (hA p))
  have hidv := hv.2 f hf ⟨1, hf₁⟩
  have hidw := hw.2 f hf ⟨1, hf₁⟩
  have hlin : (∫ θ, f θ * ρv θ ∂cellMeasure S) ≤ 2 * ∫ θ, f θ * ρw θ ∂cellMeasure S := by
    rw [hidv, hidw, ← integral_const_mul]
    convert hle using 1
    apply integral_congr_ae
    exact ae_of_all _ fun p => by dsimp [A]; ring
  have hiv : Integrable (fun θ => f θ * ρv θ) (cellMeasure S) :=
    hv.1.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun θ => by simpa [Real.norm_eq_abs] using hf₁ θ)
  have hiw : Integrable (fun θ => f θ * ρw θ) (cellMeasure S) :=
    hw.1.bdd_mul hf.aestronglyMeasurable (ae_of_all _ fun θ => by simpa [Real.norm_eq_abs] using hf₁ θ)
  let k := fun θ => f θ * ρv θ - 2 * (f θ * ρw θ)
  have hki : Integrable k (cellMeasure S) := hiv.sub (hiw.const_mul 2)
  have hk θ : 0 ≤ k θ := by
    by_cases h : θ ∈ bad
    · have hbθ : 2 * ρw θ < ρv θ := h
      rw [show k θ = ρv θ - 2 * ρw θ by simp [k, f, indicator_of_mem h]]
      linarith
    · simp [k, f, indicator_of_notMem h]
  have hkint : (∫ θ, k θ ∂cellMeasure S) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hk)
    change (∫ θ, f θ * ρv θ - 2 * (f θ * ρw θ) ∂cellMeasure S) ≤ 0
    rw [integral_sub hiv (hiw.const_mul 2), integral_const_mul]
    exact sub_nonpos.mpr hlin
  have hzero := (integral_eq_zero_iff_of_nonneg hk hki).mp hkint
  filter_upwards [hzero] with θ hz
  by_contra h
  have hbθ : θ ∈ bad := lt_of_not_ge h
  simp [k, f, indicator_of_mem hbθ] at hz
  exact h (by linarith)

/-- A cutoff with values in `[0,1]` that keeps half of the mass at most doubles the squared norm
after normalization. -/
theorem masked_trial_norm_sq_le {S : Lattice} {n : ℕ} (v w : ColumnSpace S n)
    (b : ColumnIndex n → ℝ) {m : ℝ} (hm : 1 / 2 ≤ m ^ 2)
    (hmask : ∀ᵐ p ∂columnMeasure S n, |b p| ≤ 1 ∧ v p = (b p / m) • w p) :
    ∀ᵐ p ∂columnMeasure S n, ‖v p‖ ^ 2 ≤ 2 * ‖w p‖ ^ 2 := by
  have hm₀ : 0 < m ^ 2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hm
  filter_upwards [hmask] with p hp
  rw [hp.2, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hb : b p ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (b p)) hp.1 2
  have hquot : b p ^ 2 / m ^ 2 ≤ 2 := (div_le_iff₀ hm₀).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right hquot (sq_nonneg _)

/-- Domination of the densities almost everywhere for arbitrary representatives; the original
density keeps its values at the nuclei. -/
theorem trial_density_le_of_column_sq_ae {S : Lattice} {n : ℕ}
    (v w : ColumnSpace S n) (ρv ρw : Cell → ℝ)
    (hv : IsColumnDensity S v ρv) (hw : IsColumnDensity S w ρw)
    (hsq : ∀ᵐ p ∂columnMeasure S n, ‖v p‖ ^ 2 ≤ 2 * ‖w p‖ ^ 2) :
    ∀ᵐ θ ∂cellMeasure S, ρv θ ≤ 2 * ρw θ := by
  obtain ⟨v', hv', hev⟩ := hv.1.aestronglyMeasurable.aemeasurable
  obtain ⟨w', hw', hew⟩ := hw.1.aestronglyMeasurable.aemeasurable
  have hDom := trial_density_le_of_column_sq v w v' w'
    (columnDensity_isColumnDensity_congr_ae S v hv hev)
    (columnDensity_isColumnDensity_congr_ae S w hw hew) hv' hw' hsq
  filter_upwards [hev, hew, hDom] with θ hθv hθw hθ
  simpa only [hθv, hθw] using hθ

/-- Near every nucleus of the ball, the density of the cut-off column is at most twice the value of
the original density at the nucleus plus a Hölder term. -/
theorem trial_nuclear_density_of_masked_column {Λ : Lattice} (M : NeutralMotif Λ) {S : Lattice}
    {n : ℕ} (v w : ColumnSpace S n) (ρv ρw : Cell → ℝ)
    (hv : IsColumnDensity S v ρv) (hw : IsColumnDensity S w ρw)
    (b : ColumnIndex n → ℝ) {m : ℝ} (hm : 1 / 2 ≤ m ^ 2)
    (hmask : ∀ᵐ p ∂columnMeasure S n, |b p| ≤ 1 ∧ v p = (b p / m) • w p)
    (c : Phys) {D C r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hholder : NuclearHolder M S c (3 * D) ρw C (1 / 8 : ℝ) r₀) :
    (∀ i ∈ nucleiBall M c (3 * D), ρw (reducePosition S (crystalNucleus M i)) ≤ C) ∧
    (∀ i ∈ nucleiBall M c (3 * D), ∀ᵐ x ∂(volume : Measure Phys),
      ‖x - crystalNucleus M i‖ ≤ r₀ →
        ρv (reducePosition S x) ≤ 2 * ρw (reducePosition S (crystalNucleus M i)) +
          (2 * C) * ‖x - crystalNucleus M i‖ ^ (1 / 8 : ℝ)) := by
  have hdom := ae_reducePosition_of_ae_cellMeasure S
    (trial_density_le_of_column_sq_ae v w ρv ρw hv hw
      (masked_trial_norm_sq_le v w b hm hmask))
  constructor
  · intro i hi
    have h := hholder.1 i (mem_nucleiBall.mp hi) 0 (by simpa using hr₀)
    exact (le_abs_self _).trans (by simpa using h)
  · intro i hi
    filter_upwards [hdom] with x hx hxR
    have h := hholder.2 i (mem_nucleiBall.mp hi) (x - crystalNucleus M i) hxR
    have hpoint : crystalNucleus M i + (x - crystalNucleus M i) = x := by abel
    rw [hpoint] at h
    have hh := (le_abs_self (ρw (reducePosition S x) - ρw (reducePosition S (crystalNucleus M i)))).trans h
    linarith

end ThermalCrystals.Ground.AveragedRotation
