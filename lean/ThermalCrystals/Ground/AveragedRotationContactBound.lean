module

public import ThermalCrystals.Ground.AveragedRotationContactPositive
public import ThermalCrystals.Ground.SurvivingTraceDensity
public import ThermalCrystals.Ground.TwistTrialGeometry
public import ThermalCrystals.Ground.LocalTwistMoment
public import ThermalCrystals.Ground.CutoffIncrement

/-! # The contact at the nuclei of a large ball is bounded below

The contact of a normalized surviving trace, weighted by the nuclear charges and summed over the
nuclei of a ball of radius `3 * D`, is at least a fixed multiple of `D ^ 3`. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting Transport FieldWeightedJets

/-- A smooth cutoff supported between the radii one half and one. -/
def annularCutoff (x : Phys) : ℝ :=
  Real.smoothTransition (8 * ‖x‖ ^ 2 - 2) * Real.smoothTransition (8 - 8 * ‖x‖ ^ 2)

theorem annularCutoff_spec :
    ContDiff ℝ 1 annularCutoff ∧
      (∀ x, 0 ≤ annularCutoff x ∧ annularCutoff x ≤ 1) ∧
      (∀ x, annularCutoff x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1) ∧
      0 < ∫ x, annularCutoff x := by
  have hsq : ContDiff ℝ 1 (fun x : Phys => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hSmooth : ContDiff ℝ 1 annularCutoff :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul hsq).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hsq)))
  have hRange (x : Phys) : 0 ≤ annularCutoff x ∧ annularCutoff x ≤ 1 := by
    unfold annularCutoff
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)⟩
  have hSupp (x : Phys) (hx : annularCutoff x ≠ 0) : 1 / 2 < ‖x‖ ∧ ‖x‖ < 1 := by
    constructor
    · by_contra! h
      have hsqle : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) h 2
      exact hx (by rw [annularCutoff, Real.smoothTransition.zero_of_nonpos
        (show 8 * ‖x‖ ^ 2 - 2 ≤ 0 by linarith), zero_mul])
    · by_contra! h
      have hsqge : (1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ zero_le_one h 2
      exact hx (by rw [annularCutoff, Real.smoothTransition.zero_of_nonpos
        (show 8 - 8 * ‖x‖ ^ 2 ≤ 0 by linarith), mul_zero])
  have hCompact : HasCompactSupport annularCutoff := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) 1) ?_
    intro x hx
    simpa only [mem_closedBall, dist_zero_right] using (hSupp x hx).2.le
  refine ⟨hSmooth, hRange, hSupp, ?_⟩
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (hRange x).1)
    (hSmooth.continuous.integrable_of_hasCompactSupport hCompact)]
  let x₀ : Phys := EuclideanSpace.single (0 : Fin 3) (3 / 4 : ℝ)
  have hn : ‖x₀‖ = 3 / 4 := by
    simp only [x₀, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  have hleft : 1 ≤ 8 * (3 / 4 : ℝ) ^ 2 - 2 := by norm_num
  have hright : 1 ≤ 8 - 8 * (3 / 4 : ℝ) ^ 2 := by norm_num
  have hx₀ : annularCutoff x₀ = 1 := by
    rw [annularCutoff, hn, Real.smoothTransition.one_of_one_le hleft,
      Real.smoothTransition.one_of_one_le hright, one_mul]
  exact hSmooth.continuous.isOpen_support.measure_pos _ ⟨x₀, by simp [Function.mem_support, hx₀]⟩

/-- A smooth cutoff equal to one up to `1` and to zero from `2` on, with a bounded derivative. -/
private theorem exists_field_cutoff :
    ∃ (χ : ℝ → ℝ) (Bχ : ℝ), ContDiff ℝ 1 χ ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s ≤ 1, χ s = 1) ∧ (∀ s, 2 ≤ s → χ s = 0) ∧
      0 ≤ Bχ ∧ ∀ s, |deriv χ s| ≤ Bχ := by
  let χ : ℝ → ℝ := fun s => Real.smoothTransition (2 - s)
  have hχ : ContDiff ℝ 1 χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hOne (s : ℝ) (hs : s ≤ 1) : χ s = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hOff (s : ℝ) (hs : 2 ≤ s) : χ s = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)
  have hcont : Continuous (fun s => |deriv χ s|) := hχ.continuous_deriv_one.abs
  have hIcc : IsCompact (Icc (1 : ℝ) 2) := isCompact_Icc
  obtain ⟨x, _, hMax⟩ := hIcc.exists_isMaxOn ⟨1, le_rfl, by norm_num⟩ hcont.continuousOn
  refine ⟨χ, |deriv χ x|, hχ, fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    hOne, hOff, abs_nonneg _, ?_⟩
  intro s
  by_cases hlo : s < 1
  · have hz : HasDerivAt χ 0 s := (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds hlo] with y hy
      exact hOne y hy.le
    rw [hz.deriv, abs_zero]
    exact abs_nonneg _
  by_cases hhi : 2 < s
  · have hz : HasDerivAt χ 0 s := (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds hhi] with y hy
      exact hOff y hy.le
    rw [hz.deriv, abs_zero]
    exact abs_nonneg _
  exact hMax ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩

set_option maxHeartbeats 2000000 in
/-- **Contact lower bound.** There is `ν > 0` such that for every large `D` and all large `j` the
charge-weighted contacts of the normalized surviving trace at the nuclei of the closed ball of
radius `3 * D` about the centre sum to at least `ν * D ^ 3`. -/
theorem contact_lower_bound {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) :
    ∃ ν > (0 : ℝ), ∀ᶠ D : ℝ in atTop, ∀ᶠ j in atTop,
      let S := Λ.supercell (T.G.size j) (T.G.size_pos j)
      let z := oneHoleMaskedTrace (T.G.ensemble j) c (centreCharge M c) T.δ T.m (T.i j)
      ν * D ^ 3 ≤ ∑ p ∈ nucleiBall M c (3 * D), M.charge p.1 *
        (secondElectronDensity S (T.hn j) T.hr (crystalNucleus M p) z / ‖z‖ ^ 2) := by
  obtain ⟨χ, Bχ, hχ, hRange, hOne, hOff, hBχ, hχ'⟩ := exists_field_cutoff
  obtain ⟨G₁, hG₁, _⟩ := periodicGreen_exists Λ
  obtain ⟨g₁⟩ := green_local_regular hG₁
  obtain ⟨hψ, hψR, hSupp, hψMass⟩ := annularCutoff_spec
  obtain ⟨hf, hrad, hfR, hfOne, hfOff⟩ := twistProfile_spec
  obtain ⟨Ccut, hCcut, hCutoff⟩ := uniform_cutoff_increment annularCutoff hψ hψR hSupp
  obtain ⟨Cmass, hCmass, hMoment⟩ := twist_second_moment hf.continuous
    (fun z => by rw [abs_of_nonneg (hfR z).1]; exact (hfR z).2)
    (r := 1 / 4) (by norm_num) hfOne
  obtain ⟨Cw, hCw, hDensity⟩ :=
    normalizedTrace_density_holder M c T.centre T.hδ T.hr T.hrρ T.hrδ T.m T.G T.hn
      T.i T.hκ T.floor
  obtain ⟨K, t, ν, hK, ht, ht1, hν, hContact⟩ :=
    cutoffTrial_contact_positive T hψ hψR hSupp hψMass (hf.of_le (by simp)) hrad
      (fun z hz => hfOff z ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hz))
      χ hχ hRange hOne hOff hχ' hG₁ g₁ (half_pos T.hr) (half_lt_self T.hr) hCw hCcut hCmass
  refine ⟨ν, hν, ?_⟩
  filter_upwards [hContact, twist_trial_geometry T hSupp twistProfile t ht1,
    eventually_ge_atTop (1024 : ℝ)] with D hContactD hGeometryD hDlarge
  have hD : 1 ≤ D := (by norm_num : (1 : ℝ) ≤ 1024).trans hDlarge
  obtain ⟨hd, hdInt, hdLower⟩ :=
    hMoment (D ^ (4 / 5 : ℝ)) t (Real.one_le_rpow hD (by norm_num)) ht.le ht1
  filter_upwards [hContactD, hGeometryD, hDensity D (zero_lt_one.trans_le hD)]
    with j hContactj hGeometryj hDensityj
  intro S z
  obtain ⟨ρw, hρw, hHolder, hNucleus⟩ := hDensityj
  obtain ⟨ρ, _, _, hApply⟩ := hContactj ρw hρw hHolder
  obtain ⟨hChart, hSet⟩ := hGeometryj
  obtain ⟨hRegular, hSupport⟩ := hSet hd ρ
  obtain ⟨g, hg⟩ := (T.G.ensemble j).exists_greenLocalRepresentative
  refine (hApply g hg hChart hd hdInt hdLower hRegular hSupport
    (hCutoff c D hDlarge)).trans_eq ?_
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hNucleus p hp]

end ThermalCrystals.Ground.AveragedRotation
