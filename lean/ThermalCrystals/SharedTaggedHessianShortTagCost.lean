import ThermalCrystals.SharedTaggedHessianShortAnchorCost
import ThermalCrystals.GibbsFarFieldTagged

/-! # The tag short pole Hardy bound (`ShortTagPoleCost`)

At the tag itself the short pole potential `Φ_x(x₀)` is a frozen many-pole
field: by the chart bounds of `SharedTaggedHessianShortAnchorCost`,

`(1 + n_U) θ(x₀)² Φ_x(x₀)² ≤ Σ_p Ω_p(x) χ(x₀)² |p - x₀|⁻²`,

with `χ = ballCount y (a/4)` the physical cutoff of the tag profile, poles `p`
in the window `U' = countWindow y a`, and coefficients
`Ω_p = 2(2 + n_{-0})(n_{-0} + K) c_p` that do not depend on the tag `x₀`.
On each frozen slice the Hardy inequality (`frozen_many_pole_hardy`) bounds
`∫ χ² |p - x₀|⁻² |ψ|²` by `4 ∫ |∇₀(χψ)|²`. The cutoff derivative is paid by the
count moment after the tag symmetrization (K3); the tag gradient is
symmetrized over the tags (fermionic antisymmetry, `lintegral_first_tag_perm`)
and paid by the count-weighted kinetic energy of `wideCost` once `k ≥ 1`. The
Fourier gradient of the Hardy inequality, `hardySectorGradient`, is
`WardPilot.first` by definition (`wardFirst_eq_hardySectorGradient`). -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic SharedWard

/-! ## Tag exchange of the Fourier gradient -/

section GradPerm
variable {S : Lattice} {N : ℕ}

/-- The tagged Fourier gradient of a fermion column, weighted by a tagged
measurable weight and a permutation-invariant observable, does not depend on
the tag. -/
theorem lintegral_first_tag_perm (hN : 1 ≤ N)
    (θ : Cell → ℝ≥0∞) (hθ : Measurable θ)
    (F : SectorConfig N → ℝ≥0∞) (hF : Measurable F)
    (hFperm : ∀ x (σ : Equiv.Perm (Fin N)), F (x ∘ σ) = F x)
    (ψ : SpaceSpinL2 S N) (hψ : ψ ∈ FermionSpace S N) (h1 : sectorMemH1 S ψ) (j : Fin 3) (i : Fin N) :
    (∫⁻ x, θ (x i).1 * F x * ‖WardPilot.first S ψ i j x‖ₑ^2 ∂fermionConfigMeasure S N) =
      ∫⁻ x, θ (x ⟨0, hN⟩).1 * F x * ‖WardPilot.first S ψ ⟨0, hN⟩ j x‖ₑ^2 ∂fermionConfigMeasure S N := by
  let i0 : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap i i0
  let D : Fin N → SpaceSpinL2 S N := fun k => WardPilot.first S ψ k j
  have mp : MeasurePreserving (fun x : SectorConfig N => x ∘ σ)
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) :=
    measurePreserving_arrowCongr' (fun _ => spaceSpinMeasure S) (fun _ => spaceSpinMeasure S)
      σ.symm (MeasurableEquiv.refl (Cell × Fin 2)) (fun _ => MeasurePreserving.id _)
  have ae : ∀ᵐ q ∂fermionConfigMeasure S N, D i0 (q ∘ σ) = permSign σ * D i q := by
    have h := fermionPerm_apply_ae σ (D i0)
    rw [tag_jet_perm S hψ D (fun p => Complex.I * (S.momentum 0 p j : ℂ))
      (fun k s n => first_coefficient S ψ h1 k j s n) σ i0] at h
    filter_upwards [h, Lp.coeFn_smul (permSign σ) (D (σ i0))] with q h₁ h₂
    rw [← h₁, h₂]
    simp [σ]
  have norm_sign : ‖permSign σ‖ₑ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [permSign, h]
  have hmeas : Measurable (fun x : SectorConfig N => θ (x i0).1 * F x * ‖D i0 x‖ₑ^2) :=
    ((hθ.comp (measurable_fst.comp (measurable_pi_apply i0))).mul hF).mul
      ((Lp.stronglyMeasurable (D i0)).measurable.eNorm.pow_const 2)
  calc (∫⁻ x, θ (x i).1 * F x * ‖D i x‖ₑ^2 ∂fermionConfigMeasure S N)
      = ∫⁻ x, θ ((x ∘ σ) i0).1 * F (x ∘ σ) * ‖D i0 (x ∘ σ)‖ₑ^2 ∂fermionConfigMeasure S N := by
        apply lintegral_congr_ae
        filter_upwards [ae] with x hx
        rw [hFperm, hx, eNorm_mul, norm_sign, one_mul]
        simp [σ, i0]
    _ = _ := mp.lintegral_comp hmeas

end GradPerm

/-! ## Weighted frozen Hardy for one pole -/

section FrozenPole

theorem frozenGrad_sq_le (χ : Phys → ℝ) (y : Phys) (w : ℂ) (dw : Fin 3 → ℂ) :
    ‖(WithLp.toLp 2 (fun j => gradient χ y j * Complex.reCLM w + χ y * Complex.reCLM (dw j)) : Phys)‖^2 +
      ‖(WithLp.toLp 2 (fun j => gradient χ y j * Complex.imCLM w + χ y * Complex.imCLM (dw j)) : Phys)‖^2 ≤
      2 * ‖fderiv ℝ χ y‖^2 * ‖w‖^2 + 2 * χ y^2 * ∑ j, ‖dw j‖^2 := by
  have hg : ‖fderiv ℝ χ y‖ = ‖gradient χ y‖ :=
    ((InnerProductSpace.toDual ℝ Phys).symm.norm_map _).symm
  rw [hg, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Complex.reCLM_apply, Complex.imCLM_apply]
  have hw : ‖w‖^2 = w.re^2 + w.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hd : ‖dw j‖^2 = (dw j).re^2 + (dw j).im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hw, hd]
  set g := (gradient χ y).ofLp j
  nlinarith [sq_nonneg (g * w.re - χ y * (dw j).re), sq_nonneg (g * w.im - χ y * (dw j).im)]

theorem chartTag_update {n : ℕ} (S : Lattice) (i : Fin (n+1)) (z : Frozen n) (y y' : Phys) :
    chartTag S i (z, y) = Function.update (chartTag S i (z, y')) i (S.lift id y, z.1) := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp [chartTag, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · rw [Function.update_of_ne (Fin.succAbove_ne i k)]
    simp [chartTag, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem chartTag_self' {n : ℕ} (S : Lattice) (i : Fin (n+1)) (z : Frozen n) (y : Phys) :
    chartTag S i (z,y) i = (S.lift id y, z.1) := by
  simp [chartTag, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- **Weighted frozen Hardy inequality for one pole.** A weight and a pole
that do not depend on the tag `i` pass through the Hardy inequality of the
tag slice. -/
theorem frozen_pole_weighted {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin N)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u)
    (Ω : SectorConfig N → ℝ≥0∞) (hΩm : Measurable Ω) (hΩ : ∀ x r, Ω (Function.update x i r) = Ω x)
    (A : SectorConfig N → Phys) (hAm : Measurable A) (hA : ∀ x r, A (Function.update x i r) = A x) :
    ∫⁻ x, Ω x * ENNReal.ofReal (χ (hardyChartPosition S b (x i).1)^2 *
        ‖A x - hardyChartPosition S b (x i).1‖⁻¹^2) * ENNReal.ofReal (‖u x‖^2) ∂fermionConfigMeasure S N ≤
      4 * ∫⁻ x, Ω x * (ENNReal.ofReal (2*‖fderiv ℝ χ (hardyChartPosition S b (x i).1)‖^2) *
          ENNReal.ofReal (‖u x‖^2) + ENNReal.ofReal (2*χ (hardyChartPosition S b (x i).1)^2) *
          ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2)) ∂fermionConfigMeasure S N := by
  cases N with
  | zero => exact i.elim0
  | succ n =>
  have zero (y : Phys) (hy : y ∉ hardyChartRegion S b) : χ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (inside h))
  have gzero (y : Phys) (hy : y ∉ hardyChartRegion S b) : fderiv ℝ χ y = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hy (inside h))
  have cχ : Continuous χ := smooth.continuous
  have cdχ : Continuous (fderiv ℝ χ) := smooth.continuous_fderiv (by simp)
  have hreg : MeasurableSet (hardyChartRegion S b) :=
    (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
      (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
  have pres := chartTag_preserving S b i
  have mC := pres.measurable
  have mpos : Measurable fun x : SectorConfig (n+1) => hardyChartPosition S b (x i).1 :=
    (measurePreserving_hardyChartPosition S b).measurable.comp (measurable_fst.comp (measurable_pi_apply i))
  have mU : Measurable fun x : SectorConfig (n+1) => ENNReal.ofReal (‖u x‖^2) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have mD : Measurable fun x : SectorConfig (n+1) =>
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2) :=
    (Finset.measurable_sum _ fun j _ =>
      (Lp.stronglyMeasurable (hardySectorGradient S u i j)).measurable.norm.pow_const 2).ennreal_ofReal
  let L : SectorConfig (n+1) → ℝ≥0∞ := fun x => Ω x * ENNReal.ofReal (χ (hardyChartPosition S b (x i).1)^2 *
        ‖A x - hardyChartPosition S b (x i).1‖⁻¹^2) * ENNReal.ofReal (‖u x‖^2)
  let R : SectorConfig (n+1) → ℝ≥0∞ := fun x => Ω x * (ENNReal.ofReal (2*‖fderiv ℝ χ (hardyChartPosition S b (x i).1)‖^2) *
          ENNReal.ofReal (‖u x‖^2) + ENNReal.ofReal (2*χ (hardyChartPosition S b (x i).1)^2) *
          ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2))
  have mL : Measurable L := (hΩm.mul (ENNReal.measurable_ofReal.comp
    (((cχ.measurable.comp mpos).pow_const 2).mul ((hAm.sub mpos).norm.inv.pow_const 2)))).mul mU
  have mR : Measurable R := hΩm.mul ((((cdχ.norm.pow 2).const_mul 2).measurable.ennreal_ofReal.comp mpos |>.mul mU).add
    ((((cχ.pow 2).const_mul 2).measurable.ennreal_ofReal.comp mpos).mul mD))
  change ∫⁻ x, L x ∂_ ≤ 4 * ∫⁻ x, R x ∂_
  have hmR : Measurable fun z : Frozen n => ∫⁻ y, R (chartTag S i (z, y)) ∂(volume.restrict (hardyChartRegion S b)) :=
    (mR.comp mC).lintegral_prod_right'
  rw [← pres.lintegral_comp mL, ← pres.lintegral_comp mR,
    lintegral_prod (fun p => L (chartTag S i p)) (mL.comp mC).aemeasurable,
    lintegral_prod (fun p => R (chartTag S i p)) (mR.comp mC).aemeasurable,
    ← lintegral_const_mul _ hmR]
  apply lintegral_mono_ae
  filter_upwards [TaggedHessian.frozen_many_pole_hardy S b i χ smooth compact inside u hu] with z hz
  obtain ⟨hint, hbd⟩ := hz ({()} : Finset Unit) (fun _ => A (chartTag S i (z, 0))) (fun _ => 1)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, mul_one, one_pow] at hint hbd
  set Ωz := Ω (chartTag S i (z, 0))
  set Az := A (chartTag S i (z, 0))
  set Uz := fun y => u (chartTag S i (z, y))
  have hΩz (y : Phys) : Ω (chartTag S i (z, y)) = Ωz := by
    rw [chartTag_update S i z y 0, hΩ]
  have hAz (y : Phys) : A (chartTag S i (z, y)) = Az := by
    rw [chartTag_update S i z y 0, hA]
  have hpos (y : Phys) (hy : y ∈ hardyChartRegion S b) :
      hardyChartPosition S b ((chartTag S i (z, y)) i).1 = y := by
    rw [chartTag_self']; exact chartPos_of_mem S b hy
  -- the integrand of the right side vanishes off the chart
  let Gχ : Phys → ℝ≥0∞ := fun y => ENNReal.ofReal (2*‖fderiv ℝ χ y‖^2) * ENNReal.ofReal (‖Uz y‖^2) +
    ENNReal.ofReal (2*χ y^2) * ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j (chartTag S i (z, y))‖^2)
  have mUz : Measurable fun y => ENNReal.ofReal (‖Uz y‖^2) := mU.comp (mC.comp (measurable_const.prodMk measurable_id))
  have mDz : Measurable fun y => ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j (chartTag S i (z, y))‖^2) :=
    mD.comp (mC.comp (measurable_const.prodMk measurable_id))
  have mG : Measurable Gχ := ((((cdχ.norm.pow 2).const_mul 2).measurable.ennreal_ofReal).mul mUz).add
    ((((cχ.pow 2).const_mul 2).measurable.ennreal_ofReal).mul mDz)
  have rhs : ∫⁻ y, R (chartTag S i (z, y)) ∂(volume.restrict (hardyChartRegion S b)) = Ωz * ∫⁻ y, Gχ y := by
    rw [← lintegral_const_mul _ mG, ← lintegral_indicator hreg]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ hardyChartRegion S b
    · rw [Set.indicator_of_mem hy]
      simp only [R, Gχ, hΩz, hpos y hy]
      rfl
    · rw [Set.indicator_of_notMem hy]
      simp only [Gχ]
      rw [gzero y hy, zero y hy, norm_zero]
      simp
  have mV : Measurable fun y : Phys => ENNReal.ofReal ((1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.div (measurable_id.sub measurable_const).norm).pow_const 2
      |>.mul ((cχ.measurable.pow_const 2).mul
        ((Lp.stronglyMeasurable u).measurable.comp (mC.comp (measurable_const.prodMk measurable_id))
          |>.norm.pow_const 2)))
  have lhs : ∫⁻ y, L (chartTag S i (z, y)) ∂(volume.restrict (hardyChartRegion S b)) ≤
      Ωz * ∫⁻ y, ENNReal.ofReal ((1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2)) := by
    calc ∫⁻ y, L (chartTag S i (z, y)) ∂(volume.restrict (hardyChartRegion S b))
        = ∫⁻ y in hardyChartRegion S b, Ωz * ENNReal.ofReal ((1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2)) := by
          refine setLIntegral_congr_fun hreg fun y hy => ?_
          simp only [L, hΩz, hAz, hpos y hy]
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [one_div, norm_sub_rev]
          ring
      _ ≤ ∫⁻ y, Ωz * ENNReal.ofReal ((1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2)) := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul _ mV
  refine lhs.trans ?_
  rw [rhs, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y => by positivity)]
  set Gre := fun y : Phys => (WithLp.toLp 2 (fun j => gradient χ y j * Complex.reCLM (Uz y) +
    χ y * Complex.reCLM (hardySectorGradient S u i j (chartTag S i (z, y)))) : Phys)
  set Gim := fun y : Phys => (WithLp.toLp 2 (fun j => gradient χ y j * Complex.imCLM (Uz y) +
    χ y * Complex.imCLM (hardySectorGradient S u i j (chartTag S i (z, y)))) : Phys)
  have i1 : 0 ≤ ∫ y, ‖Gre y‖^2 := integral_nonneg fun _ => sq_nonneg _
  have i2 : 0 ≤ ∫ y, ‖Gim y‖^2 := integral_nonneg fun _ => sq_nonneg _
  have step : ENNReal.ofReal (∫ y, (1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2)) ≤ 4 * ∫⁻ y, Gχ y := by
    refine (ENNReal.ofReal_le_ofReal hbd).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add i1 i2, ENNReal.ofReal_ofNat]
    refine mul_le_mul' le_rfl ?_
    refine (add_le_add (ofReal_integral_le_lintegral_of_ae_nonneg (μ := volume) (fun y => ‖Gre y‖^2)
      (ae_of_all _ fun _ => sq_nonneg _))
      (ofReal_integral_le_lintegral_of_ae_nonneg (μ := volume) (fun y => ‖Gim y‖^2)
        (ae_of_all _ fun _ => sq_nonneg _))).trans ?_
    refine (le_lintegral_add _ _).trans (lintegral_mono fun y => ?_)
    simp only [Gχ]
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := frozenGrad_sq_le χ y (Uz y) (fun j => hardySectorGradient S u i j (chartTag S i (z, y)))
    calc _ ≤ _ := h
      _ = _ := by ring
  calc Ωz * ENNReal.ofReal (∫ y, (1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2))
      ≤ Ωz * (4 * ∫⁻ y, Gχ y) := mul_le_mul' le_rfl step
    _ = 4 * (Ωz * ∫⁻ y, Gχ y) := by ring

end FrozenPole

/-! ## The tag cutoff in the window chart -/

section Cutoff
variable {S : Lattice} {a : ℝ}

/-- A derivative bound of the tag cutoff, uniform in the centre. -/
theorem ballCount_fderiv_bound {c : ℝ} (hc : 0 < c) :
    ∃ L ≥ (0:ℝ), ∀ y v : Phys, ‖fderiv ℝ (ballCount y c) v‖ ≤ L := by
  have hs := ballCount_smooth (0:Phys) c
  have hcd : Continuous (fderiv ℝ (ballCount (0:Phys) c)) := hs.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (ballCount (0:Phys) c) :=
    (isCompact_closedBall (0:Phys) (2*c)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support 0 hc)
  obtain ⟨L, hL⟩ := hcd.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ))
  refine ⟨max L 0, le_max_right _ _, fun y v => ?_⟩
  rw [ballCount_translate y c, fderiv_comp_sub]
  exact (hL _).trans (le_max_left _ _)

theorem WindowFit.cutoff_inside (hW : WindowFit S a) (ha : 0 < a) (y : Phys) :
    tsupport (ballCount y (a/4)) ⊆ hardyChartRegion S (windowChartBase S y) := by
  intro v hv
  have hv' := ballCount_support y (div_pos ha four_pos) hv
  rw [mem_closedBall, dist_eq_norm] at hv'
  exact (windowChart_pos S y v (hW.coord (v - y) (by linarith))).2

theorem cutoff_compact (y : Phys) {a : ℝ} (ha : 0 < a) : HasCompactSupport (ballCount y (a/4)) :=
  (isCompact_closedBall y (2*(a/4))).of_isClosed_subset (isClosed_tsupport _)
    (ballCount_support y (div_pos ha four_pos))

/-- Off the window of radius `a/4` the cutoff and its derivative vanish at the
chart position. -/
theorem WindowFit.cutoff_off (_hW : WindowFit S a) (ha : 0 < a) (y : Phys) {c : Cell}
    (hc : c ∉ countWindow S y (a/4)) :
    hardyChartPosition S (windowChartBase S y) c ∉ tsupport (ballCount y (a/4)) := by
  intro h
  apply hc
  refine ⟨hardyChartPosition S (windowChartBase S y) c, ballCount_support y (div_pos ha four_pos) h, ?_⟩
  exact lift_hardyChartPosition S _ c

/-- **The tag profile is the physical cutoff read in the window chart.** -/
theorem WindowFit.profile_eq_chart (hW : WindowFit S a) (ha : 0 < a) (y : Phys) (c : Cell) :
    (physicalCountProfile S y (div_pos ha four_pos)).val c =
      ballCount y (a/4) (hardyChartPosition S (windowChartBase S y) c) := by
  have left : ∀ v ∈ closedBall y (2*(a/4)),
      hardyChartPosition S (windowChartBase S y) (greenProjection S v) = v :=
    fun v hv => hW.pos y (closedBall_subset_closedBall (by linarith) hv)
  rw [(countProfile_chart S y (div_pos ha four_pos) _ left c 0).1]
  by_cases hc : c ∈ greenProjection S '' closedBall y (2*(a/4))
  · rw [Set.indicator_of_mem hc]
  · rw [Set.indicator_of_notMem hc]
    exact (image_eq_zero_of_notMem_tsupport (hW.cutoff_off ha y hc)).symm

end Cutoff

/-! ## The symmetric pole weight and its two costs -/

section Costs

/-- The symmetric pole weight `2(2 + n)(n + Z)²` of the window count `n`. -/
def tagPoleWeight {N : ℕ} (U : Set Cell) (Z : ℝ) (x : SectorConfig N) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * (2 + taggedCount U x) * (taggedCount U x + Z)^2)

theorem tagPoleWeight_measurable {N : ℕ} {U : Set Cell} (hU : MeasurableSet U) (Z : ℝ) :
    Measurable (tagPoleWeight (N := N) U Z) := by
  have h := measurable_taggedCount (N := N) hU
  exact ENNReal.measurable_ofReal.comp (((h.const_add 2).const_mul 2).mul ((h.add_const Z).pow_const 2))

theorem tagPoleWeight_perm {N : ℕ} (U : Set Cell) (Z : ℝ) (x : SectorConfig N) (σ : Equiv.Perm (Fin N)) :
    tagPoleWeight U Z (x ∘ σ) = tagPoleWeight U Z x := by
  simp only [tagPoleWeight, taggedCount_perm]

theorem sq_enorm_eq_ofReal {α : Type*} {E : Type*} [NormedAddCommGroup E] (f : α → E) (x : α) :
    ENNReal.ofReal (‖f x‖^2) = ‖f x‖ₑ^2 := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l} {a : ℝ}

/-- **The cutoff-derivative cost.** -/
theorem WindowFit.tagDeriv_column (B : GibbsCell M β l hl) (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (y : Phys) {Z : ℝ} (hZ : 0 ≤ Z) {L : ℝ} (hL : ∀ v, ‖fderiv ℝ (ballCount y (a/4)) v‖ ≤ L)
    (m : ℕ) (hm : 4 ≤ m) (t : ℕ) :
    ((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, tagPoleWeight (countWindow (Λ.supercell l hl) y a) Z x *
        (ENNReal.ofReal (2*‖fderiv ℝ (ballCount y (a/4))
          (hardyChartPosition (Λ.supercell l hl) (windowChartBase (Λ.supercell l hl) y)
            (x ⟨0, particles_pos M hl⟩).1)‖^2) * ENNReal.ofReal (‖B.ψ t x‖^2))
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      ENNReal.ofReal (8 * L^2 * (1 + Z)^2 *
        WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) m (B.ψ t)) := by
  let S := Λ.supercell l hl
  let i0 : Fin (M.q*l^3) := ⟨0, particles_pos M hl⟩
  let U' := countWindow S y a
  let W4 := countWindow S y (a/4)
  let V := countWindow S y (2*a)
  let P := hardyChartPosition S (windowChartBase S y)
  have hU'm : MeasurableSet U' := measurableSet_radialCoreBall _ _ _
  have hW4m : MeasurableSet W4 := measurableSet_radialCoreBall _ _ _
  have hVm : MeasurableSet V := measurableSet_radialCoreBall _ _ _
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set Cst := 8 * L^2 * (1 + Z)^2
  have hCst : 0 ≤ Cst := by positivity
  let θ'' : Cell → ℝ≥0∞ := fun c => ENNReal.ofReal (2 * L^2 * W4.indicator (fun _ => (1:ℝ)) c)
  have hθ''m : Measurable θ'' :=
    ENNReal.measurable_ofReal.comp ((measurable_const.indicator hW4m).const_mul _)
  have p1 : ∀ x, tagPoleWeight U' Z x * (ENNReal.ofReal (2*‖fderiv ℝ (ballCount y (a/4)) (P (x i0).1)‖^2) *
      ENNReal.ofReal (‖B.ψ t x‖^2)) ≤ θ'' (x i0).1 * tagPoleWeight U' Z x * ‖B.ψ t x‖ₑ^2 := by
    intro x
    rw [sq_enorm_eq_ofReal, ← mul_assoc, mul_comm (tagPoleWeight U' Z x)]
    gcongr
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : (x i0).1 ∈ W4
    · rw [Set.indicator_of_mem hx, mul_one]
      have := pow_le_pow_left₀ (norm_nonneg _) (hL (P (x i0).1)) 2
      linarith
    · rw [Set.indicator_of_notMem hx, fderiv_of_notMem_tsupport (𝕜 := ℝ) (hW.cutoff_off ha y hx)]
      simp
  have p2 : ∀ x, (∑ i, θ'' (x i).1) * tagPoleWeight U' Z x * ‖B.ψ t x‖ₑ^2 ≤
      ENNReal.ofReal Cst * (ENNReal.ofReal ((1 + taggedCount V x)^m) * ‖B.ψ t x‖ₑ^2) := by
    intro x
    rw [← mul_assoc]
    gcongr ?_ * _
    have hs : ∑ i, θ'' (x i).1 = ENNReal.ofReal (2 * L^2 * taggedCount W4 x) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by
        have := Set.indicator_nonneg (s := W4) (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1)) (x i).1; positivity,
        taggedCount_eq_sum, Finset.mul_sum]
    have hn4 := taggedCount_mono (countWindow_mono S y (show a/4 ≤ a by linarith)) x
    have hnV := taggedCount_mono (countWindow_mono S y (show a ≤ 2*a by linarith)) x
    have hn40 := (taggedCount_le W4 x).1
    rw [hs, tagPoleWeight, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCst]
    apply ENNReal.ofReal_le_ofReal
    set n := taggedCount U' x
    set n4 := taggedCount W4 x
    set nV := taggedCount V x
    have hn0 : 0 ≤ n := hn40.trans hn4
    have h1 : (n + Z)^2 ≤ ((1 + Z) * (1 + n))^2 := pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    have h2 : n4 * (2 + n) * (n + Z)^2 ≤ (1 + n) * (2 * (1 + n)) * ((1 + Z) * (1 + n))^2 :=
      mul_le_mul (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) h1 (sq_nonneg _)
        (by positivity)
    have h3 : (1 + n)^4 ≤ (1 + nV)^m :=
      (pow_le_pow_left₀ (by linarith) (by linarith) 4).trans (pow_le_pow_right₀ (by linarith) hm)
    calc 2 * L^2 * n4 * (2 * (2 + n) * (n + Z)^2) = 4 * L^2 * (n4 * (2 + n) * (n + Z)^2) := by ring
      _ ≤ 4 * L^2 * ((1 + n) * (2 * (1 + n)) * ((1 + Z) * (1 + n))^2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cst * (1 + n)^4 := by simp only [Cst]; ring
      _ ≤ Cst * (1 + nV)^m := mul_le_mul_of_nonneg_left h3 hCst
  calc _ ≤ ((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, θ'' (x i0).1 * tagPoleWeight U' Z x * ‖B.ψ t x‖ₑ^2
        ∂fermionConfigMeasure S (M.q*l^3) := mul_le_mul' le_rfl (lintegral_mono p1)
    _ = ∫⁻ x, (∑ i, θ'' (x i).1) * tagPoleWeight U' Z x * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S (M.q*l^3) :=
        B.lintegral_tag_symmetrize θ'' hθ''m _ (tagPoleWeight_measurable hU'm Z) (tagPoleWeight_perm U' Z) t
    _ ≤ ∫⁻ x, ENNReal.ofReal Cst * (ENNReal.ofReal ((1 + taggedCount V x)^m) * ‖B.ψ t x‖ₑ^2)
        ∂fermionConfigMeasure S (M.q*l^3) := lintegral_mono p2
    _ = ENNReal.ofReal (Cst * WardPilot.moment S V m (B.ψ t)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, moment_lintegral_eq hVm,
          ← ENNReal.ofReal_mul hCst]

/-- **The tag-gradient cost.** After the tag exchange of the Fourier
gradient, the cut tag gradient weighted by the pole weight is paid by the
count-weighted kinetic energy of the wide profile, for `k ≥ 1`. -/
theorem WindowFit.tagGrad_column (B : GibbsCell M β l hl) (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (y : Phys) {Z : ℝ} (hZ : 0 ≤ Z) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, tagPoleWeight (countWindow (Λ.supercell l hl) y a) Z x *
        (ENNReal.ofReal (2*((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val
            (x ⟨0, particles_pos M hl⟩).1)^2) *
          ENNReal.ofReal (∑ j, ‖WardPilot.first (Λ.supercell l hl) (B.ψ t) ⟨0, particles_pos M hl⟩ j x‖^2))
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      ENNReal.ofReal (8 * (1 + Z)^2 * WardPilot.weightedKinetic (Λ.supercell l hl)
        (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
        (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t)) := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let i0 : Fin N := ⟨0, particles_pos M hl⟩
  let U' := countWindow S y a
  have hU'm : MeasurableSet U' := measurableSet_radialCoreBall _ _ _
  let θ := physicalCountProfile S y (div_pos ha four_pos)
  let η := (physicalCountProfile S y (mul_pos two_pos ha)).val
  set Cst := 8 * (1 + Z)^2
  have hCst : 0 ≤ Cst := by positivity
  have fit4 : 2*(a/4) < greenInjectivityRadius S := by linarith [hW.fit]
  have fit1 : 2*a < greenInjectivityRadius S := by linarith [hW.fit]
  have fit2 : 2*(2*a) < greenInjectivityRadius S := by linarith [hW.fit]
  have hη0 (c : Cell) : 0 ≤ η c := (countProfile_le_window S y _ fit2 c).1.1
  have hηU' (c : Cell) : U'.indicator (fun _ => (1:ℝ)) c ≤ η c := by
    by_cases hc : c ∈ U'
    · rw [Set.indicator_of_mem hc, wideProfile_plateau S y ha fit2 c hc]
    · rw [Set.indicator_of_notMem hc]; exact hη0 c
  have hθη (c : Cell) : θ.val c^2 ≤ η c := by
    obtain ⟨⟨h0, h1⟩, h2⟩ := countProfile_le_window S y (div_pos ha four_pos) fit4 c
    have h3 : (countWindow S y (a/4)).indicator (1 : Cell → ℝ) c ≤ U'.indicator (fun _ => (1:ℝ)) c :=
      Set.indicator_le_indicator_of_subset (countWindow_mono S y (by linarith)) (fun _ => zero_le_one) c
    nlinarith [hηU' c]
  let θ3 : Cell → ℝ≥0∞ := fun c => ENNReal.ofReal (2 * θ.val c^2)
  have hθ3m : Measurable θ3 := ENNReal.measurable_ofReal.comp ((θ.val.continuous.measurable.pow_const 2).const_mul 2)
  have h1 : sectorMemH1 S (B.ψ t) := (B.graph t).memH1
  let G := tagPoleWeight (N := N) U' Z
  have hGm : Measurable G := tagPoleWeight_measurable hU'm Z
  have bound (i : Fin N) (x : SectorConfig N) :
      θ3 (x i).1 * G x ≤ ENNReal.ofReal (Cst * WardPilot.weight η η k i x) := by
    show ENNReal.ofReal _ * ENNReal.ofReal _ ≤ _
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [weight_eq]
    have hn := (taggedCount_le U' x).1
    have hsum : taggedCount U' x ≤ ∑ m, η (x m).1 := by
      rw [taggedCount_eq_sum]; exact Finset.sum_le_sum fun m _ => hηU' _
    have hs0 : 0 ≤ ∑ m, η (x m).1 := Finset.sum_nonneg fun m _ => hη0 _
    set n := taggedCount U' x
    set σ := ∑ m, η (x m).1
    have g1 : (n + Z)^2 ≤ ((1 + Z) * (1 + n))^2 := pow_le_pow_left₀ (by linarith) (by nlinarith) 2
    have g2 : 2 * (2 + n) * (n + Z)^2 ≤ 4 * (1 + Z)^2 * (1 + σ)^(k+2) := by
      calc 2 * (2 + n) * (n + Z)^2 ≤ 2 * (2 * (1 + n)) * ((1 + Z) * (1 + n))^2 :=
            mul_le_mul (by linarith) g1 (sq_nonneg _) (by positivity)
        _ = 4 * (1 + Z)^2 * (1 + n)^3 := by ring
        _ ≤ 4 * (1 + Z)^2 * (1 + σ)^3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)
        _ ≤ 4 * (1 + Z)^2 * (1 + σ)^(k+2) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
    have hθ2 := hθη (x i).1
    calc 2 * θ.val (x i).1 ^ 2 * (2 * (2 + n) * (n + Z) ^ 2)
        ≤ 2 * η (x i).1 * (4 * (1 + Z)^2 * (1 + σ)^(k+2)) :=
          mul_le_mul (by linarith) g2 (by positivity) (by linarith [hη0 (x i).1])
      _ = Cst * (η (x i).1 * (1 + σ)^(k+2)) := by simp only [Cst]; ring
  -- the tag-0 integrand as a sum over directions
  have e0 : ∀ x, G x * (ENNReal.ofReal (2*(θ.val (x i0).1)^2) *
      ENNReal.ofReal (∑ j, ‖WardPilot.first S (B.ψ t) i0 j x‖^2)) =
      ∑ j, θ3 (x i0).1 * G x * ‖WardPilot.first S (B.ψ t) i0 j x‖ₑ^2 := by
    intro x
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq_enorm_eq_ofReal (fun x => WardPilot.first S (B.ψ t) i0 j x) x]
    ring
  have mj (i : Fin N) (j : Fin 3) : Measurable fun x : SectorConfig N =>
      θ3 (x i).1 * G x * ‖WardPilot.first S (B.ψ t) i j x‖ₑ^2 :=
    ((hθ3m.comp (measurable_fst.comp (measurable_pi_apply i))).mul hGm).mul
      ((Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2)
  have perm (j : Fin 3) : ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, θ3 (x i0).1 * G x * ‖WardPilot.first S (B.ψ t) i0 j x‖ₑ^2
      ∂fermionConfigMeasure S N =
      ∑ i, ∫⁻ x, θ3 (x i).1 * G x * ‖WardPilot.first S (B.ψ t) i j x‖ₑ^2 ∂fermionConfigMeasure S N := by
    rw [Finset.sum_congr rfl fun i _ => lintegral_first_tag_perm (particles_pos M hl) θ3 hθ3m G hGm
      (tagPoleWeight_perm U' Z) (B.ψ t) (B.donorKets_fermionic t) h1 j i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have col (i : Fin N) (j : Fin 3) :
      ∫⁻ x, θ3 (x i).1 * G x * ‖WardPilot.first S (B.ψ t) i j x‖ₑ^2 ∂fermionConfigMeasure S N ≤
      ENNReal.ofReal (Cst * WardPilot.pair S (WardPilot.weight η η k i)
        (WardPilot.first S (B.ψ t) i j) (WardPilot.first S (B.ψ t) i j)) := by
    rw [pair_self, ENNReal.ofReal_mul hCst, ofReal_integral_eq_lintegral_ofReal
      (weight_integrable η η k i _) (ae_of_all _ fun q => mul_nonneg
        ((hη0 _).trans (weight_lower η η hη0 hη0 k i q)) (sq_nonneg _)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    rw [ENNReal.ofReal_mul ((hη0 _).trans (weight_lower η η hη0 hη0 k i x)), ← mul_assoc,
      sq_enorm_eq_ofReal (fun x => WardPilot.first S (B.ψ t) i j x) x, ← ENNReal.ofReal_mul hCst]
    exact mul_le_mul' (bound i x) le_rfl
  have hpair (i : Fin N) (j : Fin 3) : 0 ≤ WardPilot.pair S (WardPilot.weight η η k i)
      (WardPilot.first S (B.ψ t) i j) (WardPilot.first S (B.ψ t) i j) := by
    rw [pair_self]
    exact integral_nonneg fun q => mul_nonneg ((hη0 _).trans (weight_lower η η hη0 hη0 k i q)) (sq_nonneg _)
  calc ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, G x * (ENNReal.ofReal (2*(θ.val (x i0).1)^2) *
          ENNReal.ofReal (∑ j, ‖WardPilot.first S (B.ψ t) i0 j x‖^2)) ∂fermionConfigMeasure S N
      = ∑ j, ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, θ3 (x i0).1 * G x * ‖WardPilot.first S (B.ψ t) i0 j x‖ₑ^2
          ∂fermionConfigMeasure S N := by
        simp_rw [e0]
        rw [lintegral_finsetSum _ fun j _ => mj i0 j, Finset.mul_sum]
    _ = ∑ j, ∑ i, ∫⁻ x, θ3 (x i).1 * G x * ‖WardPilot.first S (B.ψ t) i j x‖ₑ^2
          ∂fermionConfigMeasure S N := Finset.sum_congr rfl fun j _ => perm j
    _ ≤ ∑ j, ∑ i, ENNReal.ofReal (Cst * WardPilot.pair S (WardPilot.weight η η k i)
          (WardPilot.first S (B.ψ t) i j) (WardPilot.first S (B.ψ t) i j)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => col i j
    _ = _ := by
        rw [Finset.sum_comm, WardPilot.weightedKinetic, Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hCst (Finset.sum_nonneg fun j _ => hpair i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg hCst (hpair i j)]

/-- Symmetric bound for the pole weights after integration in the tag. -/
def tagPolePowerWeight {N : ℕ} (U : Set Cell) (Z : ℝ) (d : ℕ) (x : SectorConfig N) : ℝ≥0∞ :=
  ENNReal.ofReal (2*(2+taggedCount U x)^d*(taggedCount U x + Z)^2)

/-- The old-position short pole with any nonnegative integer power of
the local count is bounded by a cut gradient and a cutoff derivative. -/
theorem WindowFit.tagPole_hardy_power (B : GibbsCell M β l hl) (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2 * ρ ≤ a) (y : Phys) (d : ℕ) {Z : ℝ}
    (hZb : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Z) (t : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x)^d *
          ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
          (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      4 * ∫⁻ x, tagPolePowerWeight (countWindow (Λ.supercell l hl) y a) Z d x *
        (ENNReal.ofReal (2*‖fderiv ℝ (ballCount y (a/4))
            (hardyChartPosition (Λ.supercell l hl) (windowChartBase (Λ.supercell l hl) y)
              (x ⟨0, particles_pos M hl⟩).1)‖^2) * ENNReal.ofReal (‖B.ψ t x‖^2) +
          ENNReal.ofReal (2*(ballCount y (a/4) (hardyChartPosition (Λ.supercell l hl)
              (windowChartBase (Λ.supercell l hl) y) (x ⟨0, particles_pos M hl⟩).1))^2) *
          ENNReal.ofReal (∑ j, ‖hardySectorGradient (Λ.supercell l hl) (B.ψ t) ⟨0, particles_pos M hl⟩ j x‖^2))
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  classical
  let _ := M.fintypeSite
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let i0 : Fin N := ⟨0, particles_pos M hl⟩
  let U := countWindow S y (a/2)
  let U' := countWindow S y a
  let P := hardyChartPosition S (windowChartBase S y)
  let χ := ballCount y (a/4)
  let w := positiveShort S η
  have hP : Measurable P := (measurePreserving_hardyChartPosition S _).measurable
  have hU'm : MeasurableSet U' := measurableSet_radialCoreBall _ _ _
  have hUU' : U ⊆ U' := countWindow_mono S y (by linarith)
  have fit4 : 2*(a/4) < greenInjectivityRadius S := by linarith [hW.fit]
  let R : (Fin 3 → Fin l) × M.Site → Cell := fun k => shortNucleusCell M l hl k.1 k.2
  let c : Fin N → SectorConfig N → ℝ := fun i x => U'.indicator (fun _ => (1:ℝ)) (x i).1
  let c' : (Fin 3 → Fin l) × M.Site → ℝ := fun k => U'.indicator (fun _ => (1:ℝ)) (R k)
  let Zc : (Fin 3 → Fin l) × M.Site → ℝ := fun k => M.charge k.2
  let m0 : SectorConfig N → ℝ := fun x => ∑ i ∈ Finset.univ.erase i0, c i x
  let Kn : ℝ := ∑ k, Zc k * c' k
  let Wt : SectorConfig N → ℝ := fun x => 2 * (2 + m0 x)^d * (m0 x + Kn)
  have hc0 (i) (x) : 0 ≤ c i x := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hc'0 (k) : 0 ≤ c' k := Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hZ0 (k) : 0 ≤ Zc k := (M.charge_pos k.2).le
  have hm00 (x) : 0 ≤ m0 x := Finset.sum_nonneg fun i _ => hc0 i x
  have hKn0 : 0 ≤ Kn := Finset.sum_nonneg fun k _ => mul_nonneg (hZ0 k) (hc'0 k)
  have hKn : Kn = windowNuclearCharge M l hl U' := by
    unfold windowNuclearCharge
    show ∑ k, Zc k * c' k = _
    rw [← Finset.univ_product_univ, Finset.sum_product]
    rfl
  have hWt0 (x) : 0 ≤ Wt x := by have := hm00 x; positivity
  have hm0n (x) : m0 x ≤ taggedCount U' x := by
    rw [taggedCount_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hc0 i x
  -- independence of the tag
  have hcu (i : Fin N) (hi : i ∈ Finset.univ.erase i0) (x : SectorConfig N) (r : Cell × Fin 2) :
      c i (Function.update x i0 r) = c i x := by
    simp only [c, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hm0u (x : SectorConfig N) (r : Cell × Fin 2) : m0 (Function.update x i0 r) = m0 x :=
    Finset.sum_congr rfl fun i hi => hcu i hi x r
  have hm0m : Measurable m0 := Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hU'm).comp (measurable_fst.comp (measurable_pi_apply i))
  have hWtm : Measurable Wt := (((hm0m.const_add 2).pow_const d).const_mul 2).mul (hm0m.add_const Kn)
  -- the pole slots
  let Ωe : Fin N → SectorConfig N → ℝ≥0∞ := fun i x => ENNReal.ofReal (Wt x * c i x)
  let Ωn : (Fin 3 → Fin l) × M.Site → SectorConfig N → ℝ≥0∞ := fun k x => ENNReal.ofReal (Wt x * (Zc k * c' k))
  let Pz : SectorConfig N → Phys := fun x => P (x i0).1
  let Hk : SectorConfig N → Phys → ℝ≥0∞ := fun x A => ENNReal.ofReal (χ (Pz x)^2 * ‖A - Pz x‖⁻¹^2)
  let ρψ : SectorConfig N → ℝ≥0∞ := fun x => ENNReal.ofReal (‖B.ψ t x‖^2)
  let R0 : SectorConfig N → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (2*‖fderiv ℝ χ (Pz x)‖^2) * ρψ x +
      ENNReal.ofReal (2*(χ (Pz x))^2) * ENNReal.ofReal (∑ j, ‖hardySectorGradient S (B.ψ t) i0 j x‖^2)
  have hR0 : Measurable R0 := by
    have hcd : Continuous (fderiv ℝ χ) := (ballCount_smooth y (a/4)).continuous_fderiv (by simp)
    have hPz : Measurable Pz := hP.comp (measurable_fst.comp (measurable_pi_apply i0))
    have hρ : Measurable ρψ := ((Lp.stronglyMeasurable (B.ψ t)).measurable.norm.pow_const 2).ennreal_ofReal
    have hD : Measurable fun x : SectorConfig N =>
        ENNReal.ofReal (∑ j, ‖hardySectorGradient S (B.ψ t) i0 j x‖^2) :=
      (Finset.measurable_sum _ fun j _ =>
        (Lp.stronglyMeasurable (hardySectorGradient S (B.ψ t) i0 j)).measurable.norm.pow_const 2).ennreal_ofReal
    exact ((((hcd.norm.pow 2).const_mul 2).measurable.ennreal_ofReal.comp hPz).mul hρ).add
      ((((((ballCount_smooth y (a/4)).continuous.pow 2).const_mul 2).measurable.ennreal_ofReal).comp hPz).mul hD)
  have hH1 : sectorMemH1 S (B.ψ t) := (B.graph t).memH1
  have hFe (i : Fin N) (hi : i ∈ Finset.univ.erase i0) :
      ∫⁻ x, Ωe i x * Hk x (P (x i).1) * ρψ x ∂fermionConfigMeasure S N ≤
        4 * ∫⁻ x, Ωe i x * R0 x ∂fermionConfigMeasure S N :=
    frozen_pole_weighted S (windowChartBase S y) i0 χ (ballCount_smooth y (a/4)) (cutoff_compact y ha)
      (hW.cutoff_inside ha y) (B.ψ t) hH1 (Ωe i)
      (ENNReal.measurable_ofReal.comp (hWtm.mul ((measurable_const.indicator hU'm).comp
        (measurable_fst.comp (measurable_pi_apply i)))))
      (fun x r => by simp only [Ωe, Wt, hm0u x r, hcu i hi x r])
      (fun x => P (x i).1) (hP.comp (measurable_fst.comp (measurable_pi_apply i)))
      (fun x r => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hFn (k : (Fin 3 → Fin l) × M.Site) :
      ∫⁻ x, Ωn k x * Hk x (P (R k)) * ρψ x ∂fermionConfigMeasure S N ≤
        4 * ∫⁻ x, Ωn k x * R0 x ∂fermionConfigMeasure S N :=
    frozen_pole_weighted S (windowChartBase S y) i0 χ (ballCount_smooth y (a/4)) (cutoff_compact y ha)
      (hW.cutoff_inside ha y) (B.ψ t) hH1 (Ωn k)
      (ENNReal.measurable_ofReal.comp (hWtm.mul_const _))
      (fun x r => by simp only [Ωn, Wt, hm0u x r])
      (fun _ => P (R k)) measurable_const (fun _ _ => rfl)
  -- pointwise
  have point (x : SectorConfig N) :
      ENNReal.ofReal ((1 + taggedCount U x)^d *
          ((physicalCountProfile S y (div_pos ha four_pos)).val (x i0).1)^2 *
          (shortPole M l hl w x (x i0).1)^2) * ‖B.ψ t x‖ₑ^2 ≤
        (∑ i ∈ Finset.univ.erase i0, Ωe i x * Hk x (P (x i).1) * ρψ x) +
          ∑ k, Ωn k x * Hk x (P (R k)) * ρψ x := by
    rw [← sq_enorm_eq_ofReal (fun x => B.ψ t x) x]
    change _ * ρψ x ≤ _
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
    refine mul_le_mul' ?_ le_rfl
    rw [hW.profile_eq_chart ha y]
    by_cases hθ : χ (Pz x) = 0
    · change ENNReal.ofReal (_ * χ (Pz x)^2 * _) ≤ _
      rw [hθ]; simp
    have hx0 : (x i0).1 ∈ U := by
      have h := (countProfile_le_window S y (div_pos ha four_pos) fit4 (x i0).1).2
      rw [hW.profile_eq_chart ha y] at h
      by_contra hn
      have hn' : (x i0).1 ∉ countWindow S y (a/4) := fun h' =>
        hn (countWindow_mono S y (show a/4 ≤ a/2 by linarith) h')
      rw [Set.indicator_of_notMem hn'] at h
      have h0 := (ballCount_range y (a/4) (Pz x)).1
      exact hθ (le_antisymm h h0)
    have bound := two_pole_sq_le (Finset.univ.erase i0) Finset.univ
      (fun i => w ((x i).1 - (x i0).1)) (fun i => c i x) (fun i => ‖P (x i).1 - P (x i0).1‖⁻¹)
      (fun k => w ((x i0).1 - R k)) Zc c' (fun k => ‖P (R k) - P (x i0).1‖⁻¹)
      (fun i _ => by
        refine ⟨positiveShort_nonneg' S η _, ?_⟩
        by_cases hi : (x i).1 ∈ U'
        · simp only [c, Set.indicator_of_mem hi, one_mul]
          exact hW.positiveShort_le η hη hN hρa ha y hi (hUU' hx0)
        · simp only [c, Set.indicator_of_notMem hi, zero_mul]
          by_contra hne
          exact hi ((positiveShort_window S η hη hN (by linarith) hx0).1
            (fun h0 => hne (le_of_eq h0)))) (fun i _ => hc0 i x)
      (fun k _ => by
        refine ⟨positiveShort_nonneg' S η _, ?_⟩
        by_cases hk : R k ∈ U'
        · simp only [c', Set.indicator_of_mem hk, one_mul]
          rw [norm_sub_rev]
          exact hW.positiveShort_le η hη hN hρa ha y (hUU' hx0) hk
        · simp only [c', Set.indicator_of_notMem hk, zero_mul]
          by_contra hne
          exact hk ((positiveShort_window S η hη hN (by linarith) hx0).2
            (fun h0 => hne (le_of_eq h0)))) (fun k _ => hc'0 k) (fun k _ => hZ0 k)
    have e : shortPole M l hl w x (x i0).1 = ∑ i ∈ Finset.univ.erase i0, w ((x i).1 - (x i0).1) +
        ∑ k, Zc k * w ((x i0).1 - R k) := by
      unfold shortPole
      rw [← Finset.univ_product_univ, Finset.sum_product]
    have hnU : 1 + taggedCount U x ≤ 2 + m0 x := by
      rw [taggedCount_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h1 : U.indicator (fun _ => (1:ℝ)) (x i0).1 ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
      have h2 : ∑ i ∈ Finset.univ.erase i0, U.indicator (fun _ => (1:ℝ)) (x i).1 ≤ m0 x :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset hUU' (fun _ => zero_le_one) _
      linarith
    rw [e]
    set Q1 := ∑ i ∈ Finset.univ.erase i0, c i x * ‖P (x i).1 - P (x i0).1‖⁻¹^2
    set Q2 := ∑ k, Zc k * c' k * ‖P (R k) - P (x i0).1‖⁻¹^2
    have hQ1 : 0 ≤ Q1 := Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i x) (sq_nonneg _)
    have hQ2 : 0 ≤ Q2 := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hZ0 k) (hc'0 k)) (sq_nonneg _)
    have hU0 := (taggedCount_le U x).1
    have real : (1 + taggedCount U x)^d * χ (Pz x)^2 *
        (∑ i ∈ Finset.univ.erase i0, w ((x i).1 - (x i0).1) + ∑ k, Zc k * w ((x i0).1 - R k))^2 ≤
        (∑ i ∈ Finset.univ.erase i0, Wt x * c i x * (χ (Pz x)^2 * ‖P (x i).1 - Pz x‖⁻¹^2)) +
          ∑ k, Wt x * (Zc k * c' k) * (χ (Pz x)^2 * ‖P (R k) - Pz x‖⁻¹^2) := by
      have rhs : (∑ i ∈ Finset.univ.erase i0, Wt x * c i x * (χ (Pz x)^2 * ‖P (x i).1 - Pz x‖⁻¹^2)) +
          ∑ k, Wt x * (Zc k * c' k) * (χ (Pz x)^2 * ‖P (R k) - Pz x‖⁻¹^2) =
          (2 + m0 x)^d * χ (Pz x)^2 * (2 * (m0 x + Kn) * (Q1 + Q2)) := by
        simp only [Q1, Q2, Finset.mul_sum, mul_add]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by simp only [Wt, Pz]; ring
        · exact Finset.sum_congr rfl fun k _ => by simp only [Wt, Pz]; ring
      rw [rhs]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hnU d) (sq_nonneg _)) bound (sq_nonneg _)
        (by have := hm00 x; positivity)
    refine (ENNReal.ofReal_le_ofReal real).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => by have := hWt0 x; have := hc0 i x; positivity)
        (Finset.sum_nonneg fun k _ => by have := hWt0 x; have := hZ0 k; have := hc'0 k; positivity),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hWt0 x; have := hc0 i x; positivity),
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hWt0 x; have := hZ0 k; have := hc'0 k; positivity)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ =>
        ENNReal.ofReal_mul (by have := hWt0 x; have := hc0 i x; positivity)
    · exact Finset.sum_congr rfl fun k _ =>
        ENNReal.ofReal_mul (by have := hWt0 x; have := hZ0 k; have := hc'0 k; positivity)
  -- the total slot weight
  have total (x : SectorConfig N) :
      (∑ i ∈ Finset.univ.erase i0, Ωe i x) + ∑ k, Ωn k x ≤ tagPolePowerWeight U' Z d x := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := hWt0 x; have := hc0 i x; positivity),
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hWt0 x; have := hZ0 k; have := hc'0 k; positivity),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => by have := hWt0 x; have := hc0 i x; positivity)
        (Finset.sum_nonneg fun k _ => by have := hWt0 x; have := hZ0 k; have := hc'0 k; positivity),
      ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    apply ENNReal.ofReal_le_ofReal
    have h1 := hm0n x
    have h2 : Kn ≤ Z := hKn ▸ hZb
    have h0 := hm00 x
    have hp : 0 ≤ 2 + taggedCount U' x := by linarith
    change 2 * (2 + m0 x)^d * (m0 x + Kn) * (m0 x + Kn) ≤ 2 * (2 + taggedCount U' x)^d * (taggedCount U' x + Z)^2
    have h3 : (m0 x + Kn) * (m0 x + Kn) ≤ (taggedCount U' x + Z)^2 := by nlinarith
    calc 2 * (2 + m0 x)^d * (m0 x + Kn) * (m0 x + Kn) = 2 * (2 + m0 x)^d * ((m0 x + Kn) * (m0 x + Kn)) := by ring
      _ ≤ 2 * (2 + taggedCount U' x)^d * (taggedCount U' x + Z)^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d) (by norm_num)) h3 (by nlinarith) (by positivity)
  have mE (i : Fin N) : Measurable fun x => Ωe i x * Hk x (P (x i).1) * ρψ x := by
    have hPz : Measurable Pz := hP.comp (measurable_fst.comp (measurable_pi_apply i0))
    exact ((ENNReal.measurable_ofReal.comp (hWtm.mul ((measurable_const.indicator hU'm).comp
      (measurable_fst.comp (measurable_pi_apply i))))).mul (ENNReal.measurable_ofReal.comp
      ((((ballCount_smooth y (a/4)).continuous.measurable.comp hPz).pow_const 2).mul
        (((hP.comp (measurable_fst.comp (measurable_pi_apply i))).sub hPz).norm.inv.pow_const 2)))).mul
      ((Lp.stronglyMeasurable (B.ψ t)).measurable.norm.pow_const 2).ennreal_ofReal
  have mNk (k : (Fin 3 → Fin l) × M.Site) : Measurable fun x => Ωn k x * Hk x (P (R k)) * ρψ x := by
    have hPz : Measurable Pz := hP.comp (measurable_fst.comp (measurable_pi_apply i0))
    exact ((ENNReal.measurable_ofReal.comp (hWtm.mul_const _)).mul (ENNReal.measurable_ofReal.comp
      ((((ballCount_smooth y (a/4)).continuous.measurable.comp hPz).pow_const 2).mul
        ((measurable_const.sub hPz).norm.inv.pow_const 2)))).mul
      ((Lp.stronglyMeasurable (B.ψ t)).measurable.norm.pow_const 2).ennreal_ofReal
  have mΩe (i : Fin N) : Measurable (Ωe i) := ENNReal.measurable_ofReal.comp (hWtm.mul
    ((measurable_const.indicator hU'm).comp (measurable_fst.comp (measurable_pi_apply i))))
  have mΩn (k) : Measurable (Ωn k) := ENNReal.measurable_ofReal.comp (hWtm.mul_const _)
  calc _ ≤ ∫⁻ x, (∑ i ∈ Finset.univ.erase i0, Ωe i x * Hk x (P (x i).1) * ρψ x) +
          ∑ k, Ωn k x * Hk x (P (R k)) * ρψ x ∂fermionConfigMeasure S N := lintegral_mono point
    _ = (∑ i ∈ Finset.univ.erase i0, ∫⁻ x, Ωe i x * Hk x (P (x i).1) * ρψ x ∂fermionConfigMeasure S N) +
          ∑ k, ∫⁻ x, Ωn k x * Hk x (P (R k)) * ρψ x ∂fermionConfigMeasure S N := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => mE i),
          lintegral_finsetSum _ fun i _ => mE i, lintegral_finsetSum _ fun k _ => mNk k]
    _ ≤ (∑ i ∈ Finset.univ.erase i0, 4 * ∫⁻ x, Ωe i x * R0 x ∂fermionConfigMeasure S N) +
          ∑ k, 4 * ∫⁻ x, Ωn k x * R0 x ∂fermionConfigMeasure S N :=
        add_le_add (Finset.sum_le_sum fun i hi => hFe i hi) (Finset.sum_le_sum fun k _ => hFn k)
    _ = 4 * ∫⁻ x, ((∑ i ∈ Finset.univ.erase i0, Ωe i x) + ∑ k, Ωn k x) * R0 x ∂fermionConfigMeasure S N := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        congr 1
        simp_rw [add_mul, Finset.sum_mul]
        symm
        have mER (i : Fin N) : Measurable fun x => Ωe i x * R0 x := (mΩe i).mul hR0
        have mNR (k : (Fin 3 → Fin l) × M.Site) : Measurable fun x => Ωn k x * R0 x := (mΩn k).mul hR0
        rw [lintegral_add_left (Finset.measurable_sum _ fun i _ => mER i),
          lintegral_finsetSum _ fun i _ => mER i, lintegral_finsetSum _ fun k _ => mNR k]
    _ ≤ _ := by
        gcongr with x
        exact total x

/-- **The frozen many-pole Hardy bound at the tag.** The weighted squared
short pole potential at the tag is bounded by the cut tag gradient and the
cutoff derivative, weighted by the symmetric pole weight. -/
theorem WindowFit.tagPole_hardy (B : GibbsCell M β l hl) (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2 * ρ ≤ a) (y : Phys) {Z : ℝ}
    (hZb : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Z) (t : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x) *
          ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
          (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      4 * ∫⁻ x, tagPoleWeight (countWindow (Λ.supercell l hl) y a) Z x *
        (ENNReal.ofReal (2*‖fderiv ℝ (ballCount y (a/4))
            (hardyChartPosition (Λ.supercell l hl) (windowChartBase (Λ.supercell l hl) y)
              (x ⟨0, particles_pos M hl⟩).1)‖^2) * ENNReal.ofReal (‖B.ψ t x‖^2) +
          ENNReal.ofReal (2*(ballCount y (a/4) (hardyChartPosition (Λ.supercell l hl)
              (windowChartBase (Λ.supercell l hl) y) (x ⟨0, particles_pos M hl⟩).1))^2) *
          ENNReal.ofReal (∑ j, ‖hardySectorGradient (Λ.supercell l hl) (B.ψ t) ⟨0, particles_pos M hl⟩ j x‖^2))
        ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) := by
  simpa only [pow_one,tagPolePowerWeight,tagPoleWeight] using
    hW.tagPole_hardy_power B ha η hη hN hρa y 1 hZb t

/-- **One Gibbs column of the tag cost.** For `k ≥ 1` the tag short pole mass
is paid by the count-weighted kinetic energy and the count moment of the wide
profile. -/
theorem WindowFit.tag_column_le (B : GibbsCell M β l hl) (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (hN : NewtonEnclosedMassLaw)
    (hρa : 2 * ρ ≤ a) (y : Phys) {Z : ℝ} (hZ : 0 ≤ Z)
    (hZb : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Z)
    {L : ℝ} (hL : ∀ v, ‖fderiv ℝ (ballCount y (a/4)) v‖ ≤ L) (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ((M.q*l^3 : ℕ) : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (countWindow (Λ.supercell l hl) y (a/2)) x) *
          ((physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
          (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      ENNReal.ofReal (32 * (1 + L^2) * (1 + Z)^2 *
        (WardPilot.weightedKinetic (Λ.supercell l hl)
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t) +
         WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t))) := by
  let S := Λ.supercell l hl
  let N := M.q*l^3
  let i0 : Fin N := ⟨0, particles_pos M hl⟩
  let U' := countWindow S y a
  let G := tagPoleWeight (N := N) U' Z
  have hGm : Measurable G := tagPoleWeight_measurable (measurableSet_radialCoreBall _ _ _) Z
  let P := hardyChartPosition S (windowChartBase S y)
  have hP : Measurable P := (measurePreserving_hardyChartPosition S _).measurable
  let χ := ballCount y (a/4)
  let D : SectorConfig N → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (2*‖fderiv ℝ χ (P (x i0).1)‖^2) * ENNReal.ofReal (‖B.ψ t x‖^2)
  let Gr : SectorConfig N → ℝ≥0∞ := fun x => ENNReal.ofReal (2*(χ (P (x i0).1))^2) *
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S (B.ψ t) i0 j x‖^2)
  have hD : Measurable D := by
    have hcd : Continuous (fderiv ℝ χ) := (ballCount_smooth y (a/4)).continuous_fderiv (by simp)
    have hPz : Measurable fun x : SectorConfig N => P (x i0).1 :=
      hP.comp (measurable_fst.comp (measurable_pi_apply i0))
    exact (((hcd.norm.pow 2).const_mul 2).measurable.ennreal_ofReal.comp hPz).mul
      ((Lp.stronglyMeasurable (B.ψ t)).measurable.norm.pow_const 2).ennreal_ofReal
  have hmD : Measurable fun x => G x * D x := hGm.mul hD
  have hH : ∫⁻ x, ENNReal.ofReal ((1 + taggedCount (countWindow S y (a/2)) x) *
          ((physicalCountProfile S y (div_pos ha four_pos)).val (x i0).1)^2 *
          (shortPole M l hl (positiveShort S η) x (x i0).1)^2) * ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure S N ≤
      4 * ∫⁻ x, G x * (D x + Gr x) ∂fermionConfigMeasure S N :=
    hW.tagPole_hardy B ha η hη hN hρa y hZb t
  have hDc : ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, G x * D x ∂fermionConfigMeasure S N ≤
      ENNReal.ofReal (8 * L^2 * (1 + Z)^2 * WardPilot.moment S (countWindow S y (2*a)) (2*(k+2)+1) (B.ψ t)) :=
    hW.tagDeriv_column B ha y hZ hL (2*(k+2)+1) (by omega) t
  have eG : ∫⁻ x, G x * Gr x ∂fermionConfigMeasure S N =
      ∫⁻ x, G x * (ENNReal.ofReal (2*((physicalCountProfile S y (div_pos ha four_pos)).val (x i0).1)^2) *
        ENNReal.ofReal (∑ j, ‖WardPilot.first S (B.ψ t) i0 j x‖^2)) ∂fermionConfigMeasure S N := by
    refine lintegral_congr fun x => ?_
    rw [hW.profile_eq_chart ha y]
    rfl
  have hGc : ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, G x * Gr x ∂fermionConfigMeasure S N ≤
      ENNReal.ofReal (8 * (1 + Z)^2 * WardPilot.weightedKinetic S
        (physicalCountProfile S y (mul_pos two_pos ha)).val
        (physicalCountProfile S y (mul_pos two_pos ha)).val k (B.ψ t)) := by
    rw [eG]; exact hW.tagGrad_column B ha y hZ k hk t
  have fit2 : 2*(2*a) < greenInjectivityRadius S := by linarith [hW.fit]
  have hw : 0 ≤ WardPilot.weightedKinetic S (physicalCountProfile S y (mul_pos two_pos ha)).val
      (physicalCountProfile S y (mul_pos two_pos ha)).val k (B.ψ t) :=
    weightedKinetic_nonneg _ _ _ (fun x => (countProfile_le_window _ y _ fit2 x).1.1)
      (fun x => (countProfile_le_window _ y _ fit2 x).1.1) k
  have hm : 0 ≤ WardPilot.moment S (countWindow S y (2*a)) (2*(k+2)+1) (B.ψ t) := moment_nonneg _ _ _
  calc _ ≤ ((N : ℕ) : ℝ≥0∞) * (4 * ∫⁻ x, G x * (D x + Gr x) ∂fermionConfigMeasure S N) :=
        mul_le_mul' le_rfl hH
    _ = 4 * (((N : ℕ) : ℝ≥0∞) * ∫⁻ x, G x * D x ∂fermionConfigMeasure S N +
          ((N : ℕ) : ℝ≥0∞) * ∫⁻ x, G x * Gr x ∂fermionConfigMeasure S N) := by
        simp_rw [mul_add]
        rw [lintegral_add_left hmD]
        ring
    _ ≤ 4 * (ENNReal.ofReal (8 * L^2 * (1 + Z)^2 * WardPilot.moment S (countWindow S y (2*a)) (2*(k+2)+1) (B.ψ t)) +
          ENNReal.ofReal (8 * (1 + Z)^2 * WardPilot.weightedKinetic S
            (physicalCountProfile S y (mul_pos two_pos ha)).val
            (physicalCountProfile S y (mul_pos two_pos ha)).val k (B.ψ t))) :=
        mul_le_mul' le_rfl (add_le_add hDc hGc)
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (1+Z)) (sq_nonneg L)) hw, mul_nonneg (sq_nonneg (1+Z)) hm]

end Costs

/-! ## `ShortTagPoleCost` -/

/-- **`ShortTagPoleCost` holds at every order `k ≥ 1`.** The tag short pole
mass, times the window mass of new positions, is paid by `wideCost`. -/
theorem shortTagPoleCost_proved {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (hN : NewtonEnclosedMassLaw)
    (k : ℕ) (hk : 1 ≤ k) : ShortTagPoleCost Λ M β wideCost k := by
  refine ⟨1, one_pos, fun a ha _ η r hη hr => ?_⟩
  have hρa : 2 * r ≤ a := by linarith [hη.radius_pos]
  obtain ⟨Z, hZ, hZb⟩ := windowNuclearCharge_bound M (ρ := 2*a) (by positivity)
  obtain ⟨L, hL0, hL⟩ := ballCount_fderiv_bound (div_pos ha four_pos)
  obtain ⟨V, hV0, hV⟩ := countWindow_measure_bound Λ ha
  set Cst := 2 * V * (32 * (1 + L^2) * (1 + Z)^2)
  have hCst : 0 ≤ Cst := by positivity
  refine ⟨0, Cst, hCst, ?_⟩
  filter_upwards [eventually_windowFit Λ ha] with l hW hl B y J
  have hW := hW hl
  have fit2 : 2*(2*a) < greenInjectivityRadius (Λ.supercell l hl) := by linarith [hW.fit]
  have hwK (t : ℕ) : 0 ≤ WardPilot.weightedKinetic (Λ.supercell l hl)
      (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
      (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t) :=
    weightedKinetic_nonneg _ _ _ (fun x => (countProfile_le_window _ y _ fit2 x).1.1)
      (fun x => (countProfile_le_window _ y _ fit2 x).1.1) k
  have hmom (t : ℕ) : 0 ≤ WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a))
      (2*(k+2)+1) (B.ψ t) := moment_nonneg _ _ _
  have hmU : spaceSpinMeasure (Λ.supercell l hl) (Prod.fst ⁻¹' countWindow (Λ.supercell l hl) y (a/2)) ≤
      ENNReal.ofReal (2 * V) := by
    rw [spaceSpin_window, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl (hV l hl y)
  calc _ ≤ ∑ t ∈ Finset.range J, ENNReal.ofReal (canonicalGibbs B.levels t) *
        ENNReal.ofReal (Cst * (WardPilot.weightedKinetic (Λ.supercell l hl)
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t) +
          WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t))) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul' le_rfl ?_
        rw [show Cst * (WardPilot.weightedKinetic (Λ.supercell l hl)
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t) +
          WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t)) =
          (2 * V) * (32 * (1 + L^2) * (1 + Z)^2 * (WardPilot.weightedKinetic (Λ.supercell l hl)
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t) +
          WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t)))
          by simp only [Cst]; ring, ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' hmU (hW.tag_column_le B ha η hη hN hρa y hZ (hZb l hl y) (hL y) k hk t)
    _ = ENNReal.ofReal (∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        (Cst * (WardPilot.weightedKinetic (Λ.supercell l hl)
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val
          (physicalCountProfile (Λ.supercell l hl) y (mul_pos two_pos ha)).val k (B.ψ t) +
          WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y (2*a)) (2*(k+2)+1) (B.ψ t)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun t _ =>
          mul_nonneg (canonicalGibbs_pos _ _).le (mul_nonneg hCst (add_nonneg (hwK t) (hmom t)))]
        exact Finset.sum_congr rfl fun t _ => (ENNReal.ofReal_mul (canonicalGibbs_pos _ _).le).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        change _ ≤ 0 + Cst * ShellAnchorData.wideCost B y ha J k
        rw [zero_add, ShellAnchorData.wideCost, Finset.mul_sum]
        exact le_of_eq (Finset.sum_congr rfl fun t _ => by ring)

/-! ## The uniform tagged Hessian from the moment and the field energy -/

/-- **`ShortPoleRelocation` for `wideCost`, `k ≥ 1`.** -/
theorem shortPoleRelocation_wideCost {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (k : ℕ) (hk : 1 ≤ k) :
    ShortPoleRelocation Λ M β wideCost k :=
  shortPoleRelocation_of_parts
    (fun _ ha => wideCost_eventually_nonneg ha |>.mono fun _ h hl' B y J => h hl' B y J k)
    (shortAnchorPoleCost_proved newtonEnclosedMassLaw k)
    (shortTagPoleCost_proved newtonEnclosedMassLaw k hk)

/-- **`ShortRelocationProfile` for `wideCost`, `k ≥ 1`.** -/
theorem shortRelocationProfile_wideCost {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} (k : ℕ) (hk : 1 ≤ k) :
    ShortRelocationProfile Λ M β wideCost k :=
  shortRelocationProfile_of_pole newtonEnclosedMassLaw (shortPoleRelocation_wideCost k hk)

/-- **The Coulomb relocation cost from the count-weighted field energy.** -/
theorem coulombRelocationCost_of_countWeighted {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hf : CountWeightedFieldEnergy Λ M β wideCost k) :
    CoulombRelocationCost Λ M β wideCost k :=
  coulombRelocationCost_of_weighted (shortRelocationProfile_wideCost k hk) hf

end ThermalCrystals.PhysicalBoundary
