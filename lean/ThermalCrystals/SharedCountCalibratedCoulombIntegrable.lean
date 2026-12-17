import ThermalCrystals.SharedCountCoulombFormBound
import ThermalCrystals.SharedCountHardyPoleCover
import ThermalCrystals.SharedCountCalibratedPoleCore

/-!
# Integrability of the Coulomb change of the calibrated trial

This file proves that the gated classical Coulomb change `w.trial.coulomb` of every
calibrated window is integrable for the Gibbs configuration law, and with it the
finiteness statement `CalibratedKetCoulombFinite`.

For almost every configuration the Coulomb change of the blob replacement is minus the
short kernels of the replaced pairs, plus their Ewald means, plus the blob self energy,
plus the near-nuclear loss (`blobCoulombChange_eq_short`). Each part has its own majorant
before any cancellation of opposite charges. Every trial profile is a smear of radius at
most `max (W r) 1`, at every configuration, so the majorants need no property of the gate
support beyond `gate² ≤ 1`.

* `greenPeriodize_truncCoulomb_le_positiveShort`: the kernel comparison. The periodized
  Coulomb kernel truncated at any radius is at most the positive short kernel of one fixed
  smear plus a constant.
* `greenPeriodize_pointShort_le_positiveShort`: the same majorant for the periodized
  point-minus-smear kernel of every smear of bounded radius.
* `pairShort_single_form_real`: the short form of one ordered pair of electrons on the form
  domain `H¹`.
* `GibbsCell.integrable_positiveShort_pair`: the positive short kernel of one ordered pair
  is integrable for the Gibbs configuration law.
* `measurable_pointShort_pairProfile`, `measurable_periodized_pointShort_pairProfile`,
  `measurable_pointShortMass_calProfile`, `measurable_pointShortMass_pairProfile`: joint
  measurability of the kernels and means of the calibrated pair profiles in the radii.
* `blobShortKernels`, `blobShortMeans`, `blobCoulombChange_eq_short`,
  `blobShortKernels_bounds`, `blobShortMeans_abs_le`: the expansion and its two bounds.
* `CalibratedWindow.coulomb_ae_eq`, `CalibratedWindow.measurable_coulombRep`: the measurable
  representative of the Coulomb change.
* `CalibratedWindow.integrable_trial_coulomb`, `calibratedKetCoulombFinite`: the results.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal ContDiff Convolution

namespace ThermalCrystals.PhysicalBoundary
open RadialCountGate BlobBudget TraceForm

open private greenBareCoulomb_locallyIntegrable shortKernel_smeared_smooth shortKernel_support
  from ThermalCrystals.GreenSmearing
open private sectorKin_truncate_re from ThermalCrystals.SharedCountCoulombFormBound

/-! ### The kernel comparison -/

/-- The truncated Coulomb kernel is nonnegative. -/
theorem truncCoulomb_nonneg (R : ℝ) (y : Phys) : 0 ≤ truncCoulomb R y := by
  unfold truncCoulomb
  split_ifs
  · exact inv_nonneg.mpr (norm_nonneg y)
  · exact le_rfl

/-- The truncated Coulomb kernel vanishes off the closed ball of its radius. -/
theorem truncCoulomb_support (R : ℝ) : Function.support (truncCoulomb R) ⊆ closedBall 0 R := by
  intro y hy
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hy (by simp [truncCoulomb, not_lt_of_ge h.le])

/-- The truncated Coulomb kernel is integrable. -/
theorem truncCoulomb_integrable (R : ℝ) : Integrable (truncCoulomb R) volume := by
  have e : truncCoulomb R = (ball (0 : Phys) R).indicator greenBareCoulomb := by
    funext y
    by_cases h : ‖y‖ < R
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr h), truncCoulomb, ite_eq_left h,
        greenBareCoulomb]
    · rw [Set.indicator_of_notMem (fun hy => h (mem_ball_zero_iff.mp hy)), truncCoulomb,
        ite_eq_right h]
  rw [e, integrable_indicator_iff measurableSet_ball]
  exact (greenBareCoulomb_locallyIntegrable.integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

/-- The periodization at the projection of a reduced point is the sum over its lattice
translates. -/
theorem greenPeriodize_toCell (S : Lattice) (f : Phys → ℝ) (x : Fin 3 → ℝ) :
    greenPeriodize S f (toCell x) =
      ∑' m : Fin 3 → ℤ, f (fromCoord S (x + fun i => (m i : ℝ))) := by
  rw [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  rfl

/-- The lattice translates of a point meet the support of a boundedly supported kernel
finitely often, so its periodization is a summable series. -/
theorem summable_translates_of_support (S : Lattice) {f : Phys → ℝ} {R : ℝ}
    (hf : Function.support f ⊆ closedBall 0 R) (x : Fin 3 → ℝ) :
    Summable fun m : Fin 3 → ℤ => f (fromCoord S (x + fun i => (m i : ℝ))) := by
  apply summable_of_ne_finset_zero (s := (translates_finite S x R).toFinset)
  intro m hm
  by_contra hne
  exact hm ((translates_finite S x R).mem_toFinset.mpr (mem_closedBall_zero_iff.mp (hf hne)))

/-- **Kernel comparison.** For one fixed smear `η` and a radius `R`, the periodized Coulomb
kernel truncated at `R` is at most the positive short kernel of `η` plus a constant. The
constant depends on the cell, on the smear and on `R`. -/
theorem greenPeriodize_truncCoulomb_le_positiveShort (S : Lattice) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ : Cell,
      greenPeriodize S (truncCoulomb R) θ ≤ positiveShort S η θ + C := by
  let V : Phys → ℝ :=
    greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η.profile
  have hV : Continuous V := (shortKernel_smeared_smooth hη).continuous
  obtain ⟨U, hU⟩ := (isCompact_closedBall (0 : Phys) R).exists_bound_of_continuousOn
    hV.continuousOn
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (mem_closedBall_self hR.le))
  let bump : ContDiffBump (0 : Phys) := ⟨R, R + 1, hR, by linarith⟩
  have hbc : Continuous (greenPeriodize S bump) :=
    greenPeriodize_continuous S bump.contDiff bump.hasCompactSupport
  obtain ⟨θ₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hbc.continuousOn
  have point (y : Phys) : truncCoulomb R y ≤ shortKernel η.profile y + U * bump y := by
    by_cases hy : ‖y‖ < R
    · have h1 : bump y = 1 := bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy.le)
      have h2 : V y ≤ U := (le_abs_self _).trans (hU y (mem_closedBall_zero_iff.mpr hy.le))
      have h3 : shortKernel η.profile y = ‖y‖⁻¹ - V y := rfl
      rw [truncCoulomb, ite_eq_left hy, h1, h3]
      linarith only [h2]
    · have hy0 : y ≠ 0 := by
        rintro rfl
        exact hy (by simpa using hR)
      rw [truncCoulomb, ite_eq_right hy]
      exact add_nonneg (shortKernel_bounds newtonEnclosedMassLaw hη hy0).1
        (mul_nonneg hU0 bump.nonneg)
  have hbump : Function.support (bump : Phys → ℝ) ⊆ closedBall 0 (R + 1) := by
    rw [bump.support_eq]
    exact ball_subset_closedBall
  refine ⟨U * greenPeriodize S bump θ₀, mul_nonneg hU0 ?_, fun θ => ?_⟩
  · obtain ⟨x, hx⟩ := toCell_surjective θ₀
    rw [← hx, greenPeriodize_toCell]
    exact tsum_nonneg fun m => bump.nonneg
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  have s1 := summable_translates_of_support S (truncCoulomb_support R) x
  have s2 := summable_translates_of_support S
    (shortKernel_support newtonEnclosedMassLaw hη) x
  have s3 := summable_translates_of_support S hbump x
  have key : greenPeriodize S (truncCoulomb R) (toCell x) ≤
      greenPeriodize S (shortKernel η.profile) (toCell x) +
        U * greenPeriodize S bump (toCell x) := by
    rw [greenPeriodize_toCell, greenPeriodize_toCell, greenPeriodize_toCell, ← tsum_mul_left,
      ← s2.tsum_add (s3.mul_left U)]
    exact s1.tsum_le_tsum (fun m => point _) (s2.add (s3.mul_left U))
  calc greenPeriodize S (truncCoulomb R) (toCell x)
      ≤ greenPeriodize S (shortKernel η.profile) (toCell x) +
          U * greenPeriodize S bump (toCell x) := key
    _ ≤ positiveShort S η (toCell x) + U * greenPeriodize S bump θ₀ :=
        add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (hmax (mem_univ _)) hU0)

/-- **The short kernel of a bounded smear.** For one fixed smear `η` and a radius `R`, the
periodized point-minus-smear kernel of every smear of radius at most `R` is at most the
positive short kernel of `η` plus one constant. -/
theorem greenPeriodize_pointShort_le_positiveShort (S : Lattice) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → a ≤ R → ∀ θ : Cell,
      greenPeriodize S (pointShort σ) θ ≤ positiveShort S η θ + C := by
  obtain ⟨C, hC, h⟩ := greenPeriodize_truncCoulomb_le_positiveShort S η hη hR
  exact ⟨C, hC, fun a σ hσ haR θ =>
    (greenPeriodize_pointShort_le_truncCoulomb S hσ haR θ).trans (h θ)⟩

/-- The Ewald mean of a smear of radius at most `R` is at most the integral of the Coulomb
kernel truncated at `R`. -/
theorem pointShortMass_le_truncCoulomb {a R : ℝ} {σ : Phys → ℝ} (hσ : GreenSmear a σ)
    (haR : a ≤ R) : pointShortMass σ ≤ ∫ y, truncCoulomb R y :=
  integral_mono (pointShort_integrable newtonEnclosedMassLaw hσ) (truncCoulomb_integrable R)
    (pointShort_le_truncCoulomb hσ haR)

/-! ### Gibbs integrability of the short pair kernel -/

/-- **One short pair on the form domain.** For one smear and one ordered pair of distinct
electrons, the short pair form of every `H¹` vector is integrable and at most half of its
kinetic form plus a multiple of its mass. The constant depends on the cell and on the
smear, not on the particle number. -/
theorem pairShort_single_form_real (S : Lattice) (η : NeutralSmear) {a₀ : ℝ}
    (hη : GreenSmear a₀ η.profile) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ (N : ℕ) (i j : Fin N), j ≠ i → ∀ u : SpaceSpinL2 S N,
      sectorMemH1 S u →
      Integrable (fun x => positiveShort S η ((x i).1 - (x j).1) * ‖u x‖^2)
        (fermionConfigMeasure S N) ∧
      (∫ x, positiveShort S η ((x i).1 - (x j).1) * ‖u x‖^2 ∂fermionConfigMeasure S N) ≤
        (1/2 : ℝ) * (sectorKin S u u).re + b * ‖u‖^2 := by
  obtain ⟨D, hD, htag⟩ := pairShort_tag_cutoffs S η hη newtonEnclosedMassLaw
  refine ⟨D, hD, fun N i j hji u hu => ?_⟩
  refine sector_nonneg_form_of_cutoffs S u hu
    (fun x => positiveShort S η ((x i).1 - (x j).1)) (fun x => le_max_right _ _) (1/2) D ?_
  intro k v
  obtain ⟨hi, hle⟩ := htag N k u i j hji
  refine ⟨hi, hle.trans ?_⟩
  have hgrad : (sectorKin S v v).re = (∑ i', ∑ d, ‖sectorGradient S v i' d‖^2)/2 :=
    sectorKin_truncate_re S k u
  have hone : (∑ d, ‖sectorGradient S v i d‖^2) ≤ ∑ i', ∑ d, ‖sectorGradient S v i' d‖^2 :=
    Finset.single_le_sum (f := fun i' => ∑ d, ‖sectorGradient S v i' d‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hgrad]
  linarith only [hone]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}

/-- **Gibbs integrability of the short pair kernel.** For one smear and one ordered pair of
distinct electrons, the positive short kernel at their displacement is integrable for the
Gibbs configuration law. Each level pays half of its kinetic energy plus a constant, and
the mean kinetic energy of the Gibbs state is finite. -/
theorem GibbsCell.integrable_positiveShort_pair (B : GibbsCell M β l hl) (η : NeutralSmear)
    {a₀ : ℝ} (hη : GreenSmear a₀ η.profile) {i j : Fin (M.q*l^3)} (hji : j ≠ i) :
    Integrable (fun x : SectorConfig (M.q*l^3) =>
      positiveShort (Λ.supercell l hl) η ((x i).1 - (x j).1)) B.configurationLaw := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let μ := fermionConfigMeasure S N
  let F : SectorConfig N → ℝ := fun x => positiveShort S η ((x i).1 - (x j).1)
  have hFm : Measurable F := (positiveShort_measurable S η hη).comp
    ((measurable_fst.comp (measurable_pi_apply i)).sub
      (measurable_fst.comp (measurable_pi_apply j)))
  have hF0 (x : SectorConfig N) : 0 ≤ F x := le_max_right _ _
  obtain ⟨b, -, hform⟩ := pairShort_single_form_real S η hη
  have hβ : 0 < β := B.temperature ▸ B.levels.beta_pos
  obtain ⟨_, hk⟩ := physical_mean_kinetic M hβ newtonEnclosedMassLaw euclidean_newton_poisson
    euclidean_harmonic_weyl (fun _ _ => 0)
  have hs : Summable fun n => canonicalGibbs B.levels n * B.levelKineticEnergy n :=
    (hk l hl B).1
  let g : ℕ → ℝ := fun n =>
    (1/2 : ℝ) * (canonicalGibbs B.levels n * B.levelKineticEnergy n) +
      b * canonicalGibbs B.levels n
  have hg : Summable g := (hs.mul_left _).add ((canonicalGibbs_summable B.levels).mul_left b)
  have level (n : ℕ) : ENNReal.ofReal (canonicalGibbs B.levels n) *
      ∫⁻ x, ENNReal.ofReal (‖B.ψ n x‖^2) * ENNReal.ofReal (F x) ∂μ ≤ ENNReal.ofReal (g n) := by
    obtain ⟨hi, hle⟩ := hform N i j hji (B.ψ n) (B.graph n).memH1
    rw [B.ortho.norm_eq_one n, one_pow, mul_one] at hle
    have e : ∫⁻ x, ENNReal.ofReal (‖B.ψ n x‖^2) * ENNReal.ofReal (F x) ∂μ =
        ENNReal.ofReal (∫ x, F x * ‖B.ψ n x‖^2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (ae_of_all _ fun x => mul_nonneg (hF0 x) (sq_nonneg _))]
      refine lintegral_congr fun x => ?_
      rw [mul_comm, ENNReal.ofReal_mul (hF0 x)]
    have c0 := (canonicalGibbs_pos B.levels n).le
    rw [e, ← ENNReal.ofReal_mul c0]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hle c0
    change canonicalGibbs B.levels n * (∫ x, F x * ‖B.ψ n x‖^2 ∂μ) ≤
      (1/2 : ℝ) * (canonicalGibbs B.levels n * (sectorKin S (B.ψ n) (B.ψ n)).re) +
        b * canonicalGibbs B.levels n
    linarith only [h]
  refine ⟨hFm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hF0),
    B.lintegral_observable _ hFm.ennreal_ofReal]
  exact (tsum_le_tsum level).trans_lt hg.tsum_ofReal_lt_top

/-! ### Measurability in the blob radii -/

/-- The convolution of two calibrated profiles is jointly measurable in the two radii and
the argument. -/
theorem measurable_pairProfile_calProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (fun p : (ℝ × ℝ) × Phys =>
      blobPairProfile (calProfile u p.1.1) (calProfile u p.1.2) p.2) := by
  let k : ((ℝ × ℝ) × Phys) × Phys → ℝ := fun p =>
    calProfile u p.1.1.1 p.2 * calProfile u p.1.1.2 (p.1.2 - p.2)
  have hk : Measurable k :=
    ((measurable_calProfile hu).comp
      ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).mul
    ((measurable_calProfile hu).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd)))
  change Measurable (fun p : (ℝ × ℝ) × Phys =>
    ∫ t, calProfile u p.1.1 t * calProfile u p.1.2 (p.2 - t))
  exact (hk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The point-minus-smear kernel of the convolution of two calibrated profiles is jointly
measurable in the two radii and the evaluation point. -/
theorem measurable_pointShort_pairProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (fun p : (ℝ × ℝ) × Phys =>
      pointShort (blobPairProfile (calProfile u p.1.1) (calProfile u p.1.2)) p.2) := by
  let k : ((ℝ × ℝ) × Phys) × Phys → ℝ := fun p =>
    ‖p.2‖⁻¹ * blobPairProfile (calProfile u p.1.1.1) (calProfile u p.1.1.2) (p.1.2 - p.2)
  have hf : Measurable (fun p : ((ℝ × ℝ) × Phys) × Phys => (p.1.1, p.1.2 - p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hc := (measurable_pairProfile_calProfile hu).comp hf
  have hk : Measurable k := (measurable_norm.inv.comp measurable_snd).mul hc
  change Measurable (fun p : (ℝ × ℝ) × Phys => ‖p.2‖⁻¹ -
    ∫ t, ‖t‖⁻¹ * blobPairProfile (calProfile u p.1.1) (calProfile u p.1.2) (p.2 - t))
  exact (measurable_norm.inv.comp measurable_snd).sub
    (hk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The Ewald mean of a calibrated profile is measurable in its radius. -/
theorem measurable_pointShortMass_calProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (fun a : ℝ => pointShortMass (calProfile u a)) :=
  ((measurable_pointShort_calProfile hu).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- The Ewald mean of the convolution of two calibrated profiles is measurable in the two
radii. -/
theorem measurable_pointShortMass_pairProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (fun p : ℝ × ℝ =>
      pointShortMass (blobPairProfile (calProfile u p.1) (calProfile u p.2))) :=
  ((measurable_pointShort_pairProfile hu).stronglyMeasurable.integral_prod_right'
    (ν := volume)).measurable

/-- Periodized short kernels of the calibrated pair profiles are measurable in the old
configuration. -/
theorem measurable_periodized_pointShort_pairProfile (S : Lattice) {u : Phys → ℝ}
    (hu : Measurable u) {X : Type*} [MeasurableSpace X] {a b : X → ℝ} (ha : Measurable a)
    (hb : Measurable b) {θ : X → Cell} (hθ : Measurable θ) :
    Measurable (fun x => greenPeriodize S
      (pointShort (blobPairProfile (calProfile u (a x)) (calProfile u (b x)))) (θ x)) := by
  have hf : Measurable (fun p : X × Phys => ((a p.1, b p.1), p.2)) :=
    ((ha.comp measurable_fst).prodMk (hb.comp measurable_fst)).prodMk measurable_snd
  have hg := (measurable_pointShort_pairProfile hu).comp hf
  have h := BlobBudget.measurable_periodized_family (X := X) S
    (g := fun x => pointShort (blobPairProfile (calProfile u (a x)) (calProfile u (b x))))
    hg hθ
  simpa only [greenPeriodize_eq_periodizedSmear] using h

/-- A sum over a finite set that depends measurably on the point is measurable. -/
theorem measurable_sum_mem {X ι : Type*} [MeasurableSpace X] [Fintype ι] (I : X → Finset ι)
    (hI : ∀ i, MeasurableSet {x | i ∈ I x}) {f : ι → X → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun x => ∑ i ∈ I x, f i x := by
  classical
  have e : (fun x => ∑ i ∈ I x, f i x) =
      fun x => ∑ i, ({x | i ∈ I x} : Set X).indicator (f i) x := by
    funext x
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => (hf i).indicator (hI i)

/-! ### The expansion of the Coulomb change and its bounds -/

/-- **The short kernels of the blob replacement** at a configuration `x`: the periodized
point-minus-smear kernels of the replaced pairs and of the replaced–exterior pairs. Off
the coincidence set every term is nonnegative. -/
def blobShortKernels (S : Lattice) {N : ℕ} (I : Finset (Fin N)) (ρ : Fin N → Phys → ℝ)
    (x : SectorConfig N) : ℝ :=
  (∑ p ∈ labelPairs I, greenPeriodize S (pointShort (blobPairProfile (ρ p.1) (ρ p.2)))
      ((x p.2).1 - (x p.1).1)) +
    ∑ i ∈ I, ∑ k ∈ Iᶜ, greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1)

/-- **The Ewald means of the blob replacement**: the means of the pair, exterior and
nuclear short kernels, with their signs. -/
def blobShortMeans (S : Lattice) {N : ℕ} (I : Finset (Fin N)) (ρ : Fin N → Phys → ℝ) : ℝ :=
  (∑ p ∈ labelPairs I, pointShortMass (blobPairProfile (ρ p.1) (ρ p.2)) / S.vol) +
    (∑ i ∈ I, ∑ _k ∈ Iᶜ, pointShortMass (ρ i) / S.vol) -
    ∑ i ∈ I, (N : ℝ) * (pointShortMass (ρ i) / S.vol)

/-- **Expansion of the Coulomb change.** With a common pointwise split representative, at
every configuration with distinct electrons away from the nuclei, the classical Coulomb
change is minus the short kernels, plus the Ewald means, plus the blob self energy, plus
the near-nuclear loss. -/
theorem blobCoulombChange_eq_short (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G Ĝ : Cell → ℝ}
    (rep : GreenPointSplitRep (Λ.supercell l hl) G Ĝ) (x : SectorConfig (M.q*l^3))
    (I : Finset (Fin (M.q*l^3))) (ρ : Fin (M.q*l^3) → Phys → ℝ) (rad : Fin (M.q*l^3) → ℝ)
    (hρ : ∀ i ∈ I, GreenSmear (rad i) (ρ i))
    (dist : ∀ i k, i ≠ k → (x k).1 - (x i).1 ≠ 0)
    (nuc : ∀ i j s, (x i).1 - nucleusCell M l hl j s ≠ 0)
    (agree : ∀ i k, i ≠ k → G ((x k).1 - (x i).1) = Ĝ ((x k).1 - (x i).1))
    (agreeN : ∀ i j s,
      G ((x i).1 - nucleusCell M l hl j s) = Ĝ ((x i).1 - nucleusCell M l hl j s)) :
    blobCoulombChange M l hl G I ρ x =
      -blobShortKernels (Λ.supercell l hl) I ρ x + blobShortMeans (Λ.supercell l hl) I ρ +
        blobSelfEnergy M l hl G I ρ + nuclearShortLoss M l hl I ρ x := by
  classical
  let _ := M.fintypeSite
  set S := Λ.supercell l hl
  obtain ⟨-, split⟩ := rep
  have pt : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → ∀ θ : Cell, θ ≠ 0 → G θ = Ĝ θ →
      smearPotential S G σ θ - G θ =
        -greenPeriodize S (pointShort σ) θ + pointShortMass σ / S.vol := by
    intro a σ hσ θ hθ hGθ
    rw [hGθ, split a σ hσ θ hθ]
    ring
  have T1 : (∑ p ∈ labelPairs I, (smearPotential S G (blobPairProfile (ρ p.1) (ρ p.2))
        ((x p.2).1 - (x p.1).1) - G ((x p.2).1 - (x p.1).1))) =
      -(∑ p ∈ labelPairs I, greenPeriodize S (pointShort (blobPairProfile (ρ p.1) (ρ p.2)))
        ((x p.2).1 - (x p.1).1)) +
        ∑ p ∈ labelPairs I, pointShortMass (blobPairProfile (ρ p.1) (ρ p.2)) / S.vol := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨m1, m2⟩ := Finset.mem_product.mp h1
    exact pt _ _ (greenSmear_convolution_data (hρ _ m1) (hρ _ m2)) _ (dist _ _ h2.ne)
      (agree _ _ h2.ne)
  have T2 : (∑ i ∈ I, ∑ k ∈ Iᶜ, (smearPotential S G (ρ i) ((x k).1 - (x i).1) -
        G ((x k).1 - (x i).1))) =
      -(∑ i ∈ I, ∑ k ∈ Iᶜ, greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1)) +
        ∑ i ∈ I, ∑ _k ∈ Iᶜ, pointShortMass (ρ i) / S.vol := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have ne : i ≠ k := by
      rintro rfl
      exact (Finset.mem_compl.mp hk) hi
    exact pt _ _ (hρ i hi) _ (dist _ _ ne) (agree _ _ ne)
  have T3 : (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (smearPotential S G (ρ i) ((x i).1 - nucleusCell M l hl j s) -
          G ((x i).1 - nucleusCell M l hl j s))) =
      -nuclearShortLoss M l hl I ρ x +
        ∑ i ∈ I, ((M.q*l^3 : ℕ) : ℝ) * (pointShortMass (ρ i) / S.vol) := by
    unfold nuclearShortLoss
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← nuclear_charge_total M l, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pt _ _ (hρ i hi) _ (nuc i j s) (agreeN i j s)]
    ring
  have e : blobCoulombChange M l hl G I ρ x =
      (∑ p ∈ labelPairs I, (smearPotential S G (blobPairProfile (ρ p.1) (ρ p.2))
        ((x p.2).1 - (x p.1).1) - G ((x p.2).1 - (x p.1).1))) +
      blobSelfEnergy M l hl G I ρ +
      (∑ i ∈ I, ∑ k ∈ Iᶜ, (smearPotential S G (ρ i) ((x k).1 - (x i).1) -
        G ((x k).1 - (x i).1))) -
      (∑ i ∈ I, ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
        (smearPotential S G (ρ i) ((x i).1 - nucleusCell M l hl j s) -
          G ((x i).1 - nucleusCell M l hl j s))) := rfl
  rw [e, T1, T2, T3, blobShortKernels, blobShortMeans]
  ring

/-- A sum over a subset of a finite type of terms between `0` and `c`. -/
private theorem sum_mem_bounds {ι : Type*} [Fintype ι] (s : Finset ι) (f : ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ c) :
    0 ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ Fintype.card ι * c := by
  refine ⟨Finset.sum_nonneg fun i hi => (h i hi).1, ?_⟩
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, c := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card ι * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) hc

/-- **The short kernels are nonnegative and dominated.** At a configuration with distinct
electrons, if every replaced profile is a smear of radius at most `R₁` and `T` dominates
the periodized short kernel of every smear of radius at most `R₁ + R₁`, then the short
kernels lie between zero and twice the sum of `T` over all ordered pairs. -/
theorem blobShortKernels_bounds (S : Lattice) {N : ℕ} (x : SectorConfig N) (I : Finset (Fin N))
    (ρ : Fin N → Phys → ℝ) (rad : Fin N → ℝ) {R₁ : ℝ} (T : Cell → ℝ)
    (hρ : ∀ i ∈ I, GreenSmear (rad i) (ρ i)) (hR : ∀ i ∈ I, rad i ≤ R₁)
    (hT0 : ∀ θ, 0 ≤ T θ)
    (hT : ∀ (a : ℝ) (σ : Phys → ℝ), GreenSmear a σ → a ≤ R₁ + R₁ → ∀ θ : Cell,
      greenPeriodize S (pointShort σ) θ ≤ T θ)
    (dist : ∀ i k, i ≠ k → (x k).1 - (x i).1 ≠ 0) :
    0 ≤ blobShortKernels S I ρ x ∧
      blobShortKernels S I ρ x ≤
        2 * ∑ i, ∑ k, if i ≠ k then T ((x k).1 - (x i).1) else 0 := by
  classical
  let h : Fin N × Fin N → ℝ := fun p => if p.1 ≠ p.2 then T ((x p.2).1 - (x p.1).1) else 0
  have h0 (p : Fin N × Fin N) : 0 ≤ h p := by
    dsimp only [h]
    split_ifs
    · exact hT0 _
    · exact le_rfl
  have pair (p : Fin N × Fin N) (hp : p ∈ labelPairs I) :
      0 ≤ greenPeriodize S (pointShort (blobPairProfile (ρ p.1) (ρ p.2)))
        ((x p.2).1 - (x p.1).1) ∧
      greenPeriodize S (pointShort (blobPairProfile (ρ p.1) (ρ p.2)))
        ((x p.2).1 - (x p.1).1) ≤ h p := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨m1, m2⟩ := Finset.mem_product.mp h1
    have hs := greenSmear_convolution_data (hρ _ m1) (hρ _ m2)
    refine ⟨greenPeriodize_pointShort_nonneg S hs (dist _ _ h2.ne), ?_⟩
    have e : h p = T ((x p.2).1 - (x p.1).1) := ite_eq_left h2.ne
    rw [e]
    exact hT _ _ hs (add_le_add (hR _ m1) (hR _ m2)) _
  have ext (i : Fin N) (hi : i ∈ I) (k : Fin N) (hk : k ∈ Iᶜ) :
      0 ≤ greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1) ∧
      greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1) ≤ h (i, k) := by
    have ne : i ≠ k := by
      rintro rfl
      exact (Finset.mem_compl.mp hk) hi
    have hs := hρ i hi
    refine ⟨greenPeriodize_pointShort_nonneg S hs (dist _ _ ne), ?_⟩
    have e : h (i, k) = T ((x k).1 - (x i).1) := ite_eq_left ne
    rw [e]
    exact hT _ _ hs (by linarith only [hs.radius_pos, hR i hi]) _
  have total : (∑ p : Fin N × Fin N, h p) =
      ∑ i, ∑ k, if i ≠ k then T ((x k).1 - (x i).1) else 0 := Fintype.sum_prod_type _
  have A0 : 0 ≤ ∑ p ∈ labelPairs I, greenPeriodize S
      (pointShort (blobPairProfile (ρ p.1) (ρ p.2))) ((x p.2).1 - (x p.1).1) :=
    Finset.sum_nonneg fun p hp => (pair p hp).1
  have A1 : (∑ p ∈ labelPairs I, greenPeriodize S
      (pointShort (blobPairProfile (ρ p.1) (ρ p.2))) ((x p.2).1 - (x p.1).1)) ≤ ∑ p, h p :=
    (Finset.sum_le_sum fun p hp => (pair p hp).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => h0 p)
  have B0 : 0 ≤ ∑ i ∈ I, ∑ k ∈ Iᶜ, greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => (ext i hi k hk).1
  have B1 : (∑ i ∈ I, ∑ k ∈ Iᶜ, greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1)) ≤
      ∑ p, h p := by
    rw [Fintype.sum_prod_type]
    calc (∑ i ∈ I, ∑ k ∈ Iᶜ, greenPeriodize S (pointShort (ρ i)) ((x k).1 - (x i).1))
        ≤ ∑ i ∈ I, ∑ k ∈ Iᶜ, h (i, k) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => (ext i hi k hk).2
      _ ≤ ∑ i ∈ I, ∑ k, h (i, k) := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => h0 _
      _ ≤ ∑ i, ∑ k, h (i, k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            Finset.sum_nonneg fun k _ => h0 _
  rw [← total]
  unfold blobShortKernels
  constructor
  · linarith only [A0, B0]
  · linarith only [A1, B1]

/-- **The Ewald means are bounded.** If every replaced profile is a smear of radius at most
`R₁`, the Ewald means are bounded by a multiple of the integral of the Coulomb kernel
truncated at `R₁ + R₁`. -/
theorem blobShortMeans_abs_le (S : Lattice) {N : ℕ} (I : Finset (Fin N))
    (ρ : Fin N → Phys → ℝ) (rad : Fin N → ℝ) {R₁ : ℝ}
    (hρ : ∀ i ∈ I, GreenSmear (rad i) (ρ i)) (hR : ∀ i ∈ I, rad i ≤ R₁) :
    |blobShortMeans S I ρ| ≤
      2 * ((N : ℝ) * ((N : ℝ) * ((∫ y, truncCoulomb (R₁ + R₁) y) / S.vol))) := by
  classical
  have volpos : 0 < S.vol := abs_pos.mpr S.det_ne_zero
  set J : ℝ := (∫ y, truncCoulomb (R₁ + R₁) y) / S.vol
  have hJ0 : 0 ≤ J := div_nonneg (integral_nonneg (truncCoulomb_nonneg _)) volpos.le
  have hNJ : 0 ≤ (N : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) hJ0
  have one (a : ℝ) (σ : Phys → ℝ) (hσ : GreenSmear a σ) (ha : a ≤ R₁ + R₁) :
      0 ≤ pointShortMass σ / S.vol ∧ pointShortMass σ / S.vol ≤ J :=
    ⟨div_nonneg (pointShortMass_nonneg newtonEnclosedMassLaw hσ) volpos.le,
      div_le_div_of_nonneg_right (pointShortMass_le_truncCoulomb hσ ha) volpos.le⟩
  have single (i : Fin N) (hi : i ∈ I) :
      0 ≤ pointShortMass (ρ i) / S.vol ∧ pointShortMass (ρ i) / S.vol ≤ J :=
    one _ _ (hρ i hi) (by linarith only [(hρ i hi).radius_pos, hR i hi])
  obtain ⟨a0, a1⟩ := sum_mem_bounds (labelPairs I)
    (fun p => pointShortMass (blobPairProfile (ρ p.1) (ρ p.2)) / S.vol) hJ0 (fun p hp => by
      obtain ⟨h1, -⟩ := Finset.mem_filter.mp hp
      obtain ⟨m1, m2⟩ := Finset.mem_product.mp h1
      exact one _ _ (greenSmear_convolution_data (hρ _ m1) (hρ _ m2))
        (add_le_add (hR _ m1) (hR _ m2)))
  obtain ⟨b0, b1⟩ := sum_mem_bounds I (fun i => ∑ _k ∈ Iᶜ, pointShortMass (ρ i) / S.vol) hNJ
    (fun i hi => by
      have h := sum_mem_bounds Iᶜ (fun _ => pointShortMass (ρ i) / S.vol) hJ0
        (fun _ _ => single i hi)
      rwa [Fintype.card_fin] at h)
  obtain ⟨c0, c1⟩ := sum_mem_bounds I (fun i => (N : ℝ) * (pointShortMass (ρ i) / S.vol)) hNJ
    (fun i hi => ⟨mul_nonneg (Nat.cast_nonneg _) (single i hi).1,
      mul_le_mul_of_nonneg_left (single i hi).2 (Nat.cast_nonneg _)⟩)
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at a1
  rw [Fintype.card_fin] at b1 c1
  unfold blobShortMeans
  rw [abs_le]
  constructor
  · linarith only [a0, b0, c1, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hNJ]
  · linarith only [a1, b1, c0]

/-! ### The calibrated window -/

namespace CalibratedWindow
variable {W : ℝ} {d : CalibratedData W} (w : CalibratedWindow d M β)

/-- The radius of every trial profile is at most `max (W r) 1`. -/
theorem trial_radius_le (x : SectorConfig w.D.N) (i : Fin w.D.N) :
    w.trial.radius x i ≤ max (W * w.D.r) 1 := by
  change (if 0 < w.clip x i then w.clip x i else 1) ≤ _
  split_ifs
  · exact le_max_of_le_left (min_le_right _ _)
  · exact le_max_right _ _

/-- **The measurable representative of the gated Coulomb change**: the gated short kernels
and Ewald means, plus the gated self energy, plus the gated near-nuclear loss. -/
def coulombRep (x : SectorConfig w.D.N) : ℝ :=
  (w.D.gate x)^2 * (-blobShortKernels w.D.S (w.D.inside x) (w.trial.profile x) x +
    blobShortMeans w.D.S (w.D.inside x) (w.trial.profile x)) +
    w.trial.self x + w.trial.nuclear x

/-- **The gated Coulomb change is almost everywhere its representative.** -/
theorem coulomb_ae_eq : w.trial.coulomb =ᵐ[w.D.ν] w.coulombRep := by
  obtain ⟨Ĝ, hĜ⟩ := greenPointSplitRep_exists w.D.B.green_eq
  filter_upwards [w.D.B.ae_blob_sampling hĜ.1] with x ⟨dist, nuc, agree, agreeN⟩
  have h := blobCoulombChange_eq_short M w.D.l w.D.hl hĜ x (w.D.inside x) (w.trial.profile x)
    (w.trial.radius x) (w.trial.smear x) dist nuc agree agreeN
  simp only [ReplacementTrial.coulomb, coulombRep, ReplacementTrial.self,
    ReplacementTrial.nuclear, h]
  ring

/-- Membership of a label in the inside set is a measurable event. -/
theorem measurableSet_mem_inside (i : Fin w.D.N) :
    MeasurableSet {x : SectorConfig w.D.N | i ∈ w.D.inside x} := by
  classical
  have e : {x : SectorConfig w.D.N | i ∈ w.D.inside x} =
      (fun x : SectorConfig w.D.N => (x i).1) ⁻¹' radialCoreBall w.D.S w.D.z w.D.t := by
    ext x
    simp [CountWindow.inside, radialCoreLabels]
  rw [e]
  exact (measurable_fst.comp (measurable_pi_apply i)) (measurableSet_radialCoreBall _ _ _)

/-- Membership of a label outside the inside set is a measurable event. -/
theorem measurableSet_mem_inside_compl (k : Fin w.D.N) :
    MeasurableSet {x : SectorConfig w.D.N | k ∈ (w.D.inside x)ᶜ} := by
  have e : {x : SectorConfig w.D.N | k ∈ (w.D.inside x)ᶜ} =
      {x : SectorConfig w.D.N | k ∈ w.D.inside x}ᶜ := by
    ext x
    simp
  rw [e]
  exact (w.measurableSet_mem_inside k).compl

/-- Membership of an ordered pair in the inside pairs is a measurable event. -/
theorem measurableSet_mem_labelPairs (p : Fin w.D.N × Fin w.D.N) :
    MeasurableSet {x : SectorConfig w.D.N | p ∈ labelPairs (w.D.inside x)} := by
  have e : {x : SectorConfig w.D.N | p ∈ labelPairs (w.D.inside x)} =
      ({x : SectorConfig w.D.N | p.1 ∈ w.D.inside x} ∩
        {x : SectorConfig w.D.N | p.2 ∈ w.D.inside x}) ∩ {_x : SectorConfig w.D.N | p.1 < p.2} := by
    ext x
    simp [labelPairs]
  rw [e]
  exact ((w.measurableSet_mem_inside p.1).inter (w.measurableSet_mem_inside p.2)).inter
    (MeasurableSet.const _)

/-- The short kernels of the calibrated trial are measurable in the old configuration. -/
theorem measurable_shortKernels : Measurable fun x : SectorConfig w.D.N =>
    blobShortKernels w.D.S (w.D.inside x) (w.trial.profile x) x := by
  have hu : Measurable d.u := d.hu.root_test.1.continuous.measurable
  have mi (i : Fin w.D.N) : Measurable fun x : SectorConfig w.D.N => (x i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  have mc (i : Fin w.D.N) : Measurable fun x : SectorConfig w.D.N => w.clip x i :=
    (BlobBudget.continuous_clippedRadius _ _ _ _).measurable.comp (w.mL.comp (mi i))
  have e : (fun x : SectorConfig w.D.N =>
      blobShortKernels w.D.S (w.D.inside x) (w.trial.profile x) x) =
      fun x => (∑ p ∈ labelPairs (w.D.inside x), greenPeriodize w.D.S (pointShort
          (blobPairProfile (calProfile d.u (w.clip x p.1)) (calProfile d.u (w.clip x p.2))))
          ((x p.2).1 - (x p.1).1)) +
        ∑ i ∈ w.D.inside x, ∑ k ∈ (w.D.inside x)ᶜ,
          greenPeriodize w.D.S (pointShort (calProfile d.u (w.clip x i)))
            ((x k).1 - (x i).1) := by
    funext x
    simp only [blobShortKernels, CalibratedWindow.profile_eq]
  rw [e]
  refine (measurable_sum_mem _ w.measurableSet_mem_labelPairs fun p => ?_).add
    (measurable_sum_mem _ w.measurableSet_mem_inside fun i =>
      measurable_sum_mem _ w.measurableSet_mem_inside_compl fun k => ?_)
  · exact measurable_periodized_pointShort_pairProfile w.D.S hu (mc p.1) (mc p.2)
      ((mi p.2).sub (mi p.1))
  · exact measurable_periodized_pointShort_calProfile w.D.S hu (mc i) ((mi k).sub (mi i))

/-- The Ewald means of the calibrated trial are measurable in the old configuration. -/
theorem measurable_shortMeans : Measurable fun x : SectorConfig w.D.N =>
    blobShortMeans w.D.S (w.D.inside x) (w.trial.profile x) := by
  have hu : Measurable d.u := d.hu.root_test.1.continuous.measurable
  have mc (i : Fin w.D.N) : Measurable fun x : SectorConfig w.D.N => w.clip x i :=
    (BlobBudget.continuous_clippedRadius _ _ _ _).measurable.comp
      (w.mL.comp (measurable_fst.comp (measurable_pi_apply i)))
  have e : (fun x : SectorConfig w.D.N =>
      blobShortMeans w.D.S (w.D.inside x) (w.trial.profile x)) =
      fun x => (∑ p ∈ labelPairs (w.D.inside x), pointShortMass
          (blobPairProfile (calProfile d.u (w.clip x p.1)) (calProfile d.u (w.clip x p.2))) /
            w.D.S.vol) +
        (∑ i ∈ w.D.inside x, ∑ _k ∈ (w.D.inside x)ᶜ,
          pointShortMass (calProfile d.u (w.clip x i)) / w.D.S.vol) -
        ∑ i ∈ w.D.inside x,
          (w.D.N : ℝ) * (pointShortMass (calProfile d.u (w.clip x i)) / w.D.S.vol) := by
    funext x
    simp only [blobShortMeans, CalibratedWindow.profile_eq]
  rw [e]
  refine ((measurable_sum_mem _ w.measurableSet_mem_labelPairs fun p => ?_).add
    (measurable_sum_mem _ w.measurableSet_mem_inside fun i =>
      measurable_sum_mem _ w.measurableSet_mem_inside_compl fun k => ?_)).sub
    (measurable_sum_mem _ w.measurableSet_mem_inside fun i => ?_)
  · exact ((measurable_pointShortMass_pairProfile hu).comp
      ((mc p.1).prodMk (mc p.2))).div_const _
  · exact ((measurable_pointShortMass_calProfile hu).comp (mc i)).div_const _
  · exact (((measurable_pointShortMass_calProfile hu).comp (mc i)).div_const _).const_mul _

/-- **The representative of the gated Coulomb change is measurable.** -/
theorem measurable_coulombRep : Measurable w.coulombRep :=
  (((w.D.gate.continuous.measurable.pow_const 2).mul
    (w.measurable_shortKernels.neg.add w.measurable_shortMeans)).add
      w.measurable_self).add w.measurable_nuclear

end CalibratedWindow

variable {W : ℝ} {d : CalibratedData W}

/-- **The gated Coulomb change of the calibrated trial is integrable** for the Gibbs
configuration law. Almost everywhere it is minus the gated short kernels, plus the gated
Ewald means, plus the gated self energy, plus the gated near-nuclear loss. The short
kernels are dominated by the positive short kernel of one fixed smear at every ordered pair
of electrons, which is integrable by the kinetic energy of the Gibbs state. The means are
bounded, and the self energy and the near-nuclear loss are integrable. -/
theorem CalibratedWindow.integrable_trial_coulomb (w : CalibratedWindow d M β) :
    Integrable w.trial.coulomb w.D.ν := by
  obtain ⟨Ĝ, hĜ⟩ := greenPointSplitRep_exists w.D.B.green_eq
  obtain ⟨-, a₀, η, hη, -⟩ := physical_smear_geometry Λ (d := 1) one_pos
  set R₁ : ℝ := max (W * w.D.r) 1
  have hR₁ : 0 < R₁ := lt_max_of_lt_right one_pos
  obtain ⟨C, hC, hker⟩ :=
    greenPeriodize_pointShort_le_positiveShort w.D.S η hη (add_pos hR₁ hR₁)
  let T : Cell → ℝ := fun θ => positiveShort w.D.S η θ + C
  have hT0 (θ : Cell) : 0 ≤ T θ := add_nonneg (le_max_right _ _) hC
  let Cm : ℝ := 2 * ((w.D.N : ℝ) * ((w.D.N : ℝ) *
    ((∫ y, truncCoulomb (R₁ + R₁) y) / w.D.S.vol)))
  obtain ⟨CH, hH⟩ := calibrated_hardy_loss_of_cover (d := d) (M := M) (β := β)
    (fun w x hx => calibrated_nuclearShortLoss_le_nuclearTruncField w x hx)
    (fun w => w.measurable_nuclear.aestronglyMeasurable)
  have iN : Integrable w.trial.nuclear w.D.ν := (hH w).1
  obtain ⟨Cs, hS⟩ := calibrated_self_energy Λ d
  have iS : Integrable w.trial.self w.D.ν := (hS M β w).1
  have iT : Integrable (fun x : SectorConfig w.D.N =>
      ∑ i, ∑ k, if i ≠ k then T ((x k).1 - (x i).1) else 0) w.D.ν := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => ?_
    by_cases hik : i = k
    · simp only [hik, ne_eq, not_true_eq_false, ite_false]
      exact integrable_zero _ _ _
    · simp only [ne_eq, hik, not_false_eq_true, ite_true]
      exact (w.D.B.integrable_positiveShort_pair η hη (i := k) (j := i) hik).add
        (integrable_const C)
  have major : Integrable (fun x : SectorConfig w.D.N =>
      2 * (∑ i, ∑ k, if i ≠ k then T ((x k).1 - (x i).1) else 0) + Cm +
        |w.trial.self x| + |w.trial.nuclear x|) w.D.ν :=
    (((iT.const_mul 2).add (integrable_const Cm)).add iS.abs).add iN.abs
  refine major.mono' (w.measurable_coulombRep.aestronglyMeasurable.congr w.coulomb_ae_eq.symm) ?_
  filter_upwards [w.D.B.ae_blob_sampling hĜ.1] with x ⟨dist, nuc, agree, agreeN⟩
  have hR (i : Fin w.D.N) (_ : i ∈ w.D.inside x) : w.trial.radius x i ≤ R₁ :=
    w.trial_radius_le x i
  have h := blobCoulombChange_eq_short M w.D.l w.D.hl hĜ x (w.D.inside x) (w.trial.profile x)
    (w.trial.radius x) (w.trial.smear x) dist nuc agree agreeN
  obtain ⟨k0, k1⟩ := blobShortKernels_bounds w.D.S x (w.D.inside x) (w.trial.profile x)
    (w.trial.radius x) T (w.trial.smear x) hR hT0 hker dist
  have m1 := blobShortMeans_abs_le w.D.S (w.D.inside x) (w.trial.profile x)
    (w.trial.radius x) (w.trial.smear x) hR
  have g0 : 0 ≤ (w.D.gate x)^2 := sq_nonneg _
  have g1 : (w.D.gate x)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (w.D.gate_le x)
  set K := blobShortKernels w.D.S (w.D.inside x) (w.trial.profile x) x
  set Mn := blobShortMeans w.D.S (w.D.inside x) (w.trial.profile x)
  have e : w.trial.coulomb x =
      (w.D.gate x)^2 * (-K + Mn) + w.trial.self x + w.trial.nuclear x := by
    simp only [ReplacementTrial.coulomb, ReplacementTrial.self, ReplacementTrial.nuclear, h]
    ring
  have inner : |(w.D.gate x)^2 * (-K + Mn)| ≤ K + |Mn| := by
    rw [abs_mul, abs_of_nonneg g0]
    have t : |-K + Mn| ≤ K + |Mn| := (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg k0])
    exact (mul_le_of_le_one_left (abs_nonneg _) g1).trans t
  rw [Real.norm_eq_abs, e]
  have three := abs_add_three ((w.D.gate x)^2 * (-K + Mn)) (w.trial.self x) (w.trial.nuclear x)
  change |Mn| ≤ Cm at m1
  linarith only [three, inner, k1, m1]

/-- **Finiteness of the Coulomb ket data.** At every calibrated window the gated classical
Coulomb change is integrable for the Gibbs law, and both parts of the Coulomb ket trace are
finite once the kinetic ket trace is. -/
theorem calibratedKetCoulombFinite : CalibratedKetCoulombFinite d M β :=
  calibratedKetCoulombFinite_of (fun _ _ B => B.coulombFormBound)
    (fun w => w.integrable_trial_coulomb)

end ThermalCrystals.PhysicalBoundary
