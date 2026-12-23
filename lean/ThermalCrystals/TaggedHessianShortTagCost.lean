module

public import ThermalCrystals.TaggedHessianShortAnchorCost
public import ThermalCrystals.GibbsFarFieldTagged
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.CountReplacementCoulomb
public import ThermalCrystals.FinitePoleHardy

/-! # The short-range potential at the old position

Let `χ = ballCount y (a/4)`, `U = countWindow y (a/2)` and `U' = countWindow y a`, and let `n` be
the number of electrons other than electron 0 in `U'`. The short-range potential of electron 0
satisfies

`(1 + n_U)^d χ(x₀)² Φ_x(x₀)² ≤ ∑_p Ω_p(x) χ(x₀)² |p - x₀|⁻²`,

where `p` runs over the other electrons and the nuclei in `U'` and `Ω_p = 2 (2 + n)^d (n + K) c_p`
does not depend on `x₀`. For fixed other electrons, Hardy's inequality bounds `∫ χ² |p - x₀|⁻²
|ψ|²` by `4 ∫ |∇₀(χ ψ)|²`. The term with the derivative of `χ` is a moment of the count, and the
term with `∇₀ψ` is a weighted kinetic energy. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.Interacting
open TaggedHessian Spectator RadialCountCutoff SmoothMultiplier ForceBalance

/-! ### Hardy's inequality with a weight -/

section FrozenPole

theorem chartTag_update {n : ℕ} (S : Lattice) (i : Fin (n+1)) (z : TagFibre n) (y y' : Phys) :
    chartTag S i (z, y) = Function.update (chartTag S i (z, y')) i (S.lift id y, z.1) := by
  funext j
  rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
  · simp [chartTag, placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · rw [Function.update_of_ne (Fin.succAbove_ne i k)]
    simp [chartTag, placeTag, MeasurableEquiv.piFinSuccAbove_symm_apply]

/-- **Hardy's inequality in one electron with a weight.** The weight and the pole may depend on
the other electrons. -/
theorem fibre_pole_weighted {N : ℕ} (S : Lattice) (b : Fin 3 → ℝ) (i : Fin N)
    (χ : Phys → ℝ) (smooth : ContDiff ℝ ∞ χ) (compact : HasCompactSupport χ)
    (inside : tsupport χ ⊆ hardyChartRegion S b) (u : SpaceSpinL2 S N) (hu : sectorMemH1 S u)
    (Ω : SectorConfig N → ℝ≥0∞) (hΩm : Measurable Ω) (hΩ : ∀ x r, Ω (Function.update x i r) = Ω x)
    (A : SectorConfig N → Phys) (hAm : Measurable A) (hA : ∀ x r, A (Function.update x i r) = A x) :
    ∫⁻ x, Ω x * ENNReal.ofReal (χ (chartLift S b (x i).1)^2 *
        ‖A x - chartLift S b (x i).1‖⁻¹^2) * ENNReal.ofReal (‖u x‖^2) ∂fermionConfigMeasure S N ≤
      4 * ∫⁻ x, Ω x * (ENNReal.ofReal (2*‖fderiv ℝ χ (chartLift S b (x i).1)‖^2) *
          ENNReal.ofReal (‖u x‖^2) + ENNReal.ofReal (2*χ (chartLift S b (x i).1)^2) *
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
  have mpos : Measurable fun x : SectorConfig (n+1) => chartLift S b (x i).1 :=
    (measurePreserving_hardyChartPosition S b).measurable.comp (measurable_fst.comp (measurable_pi_apply i))
  have mU : Measurable fun x : SectorConfig (n+1) => ENNReal.ofReal (‖u x‖^2) :=
    ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).ennreal_ofReal
  have mD : Measurable fun x : SectorConfig (n+1) =>
      ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2) :=
    (Finset.measurable_sum _ fun j _ =>
      (Lp.stronglyMeasurable (hardySectorGradient S u i j)).measurable.norm.pow_const 2).ennreal_ofReal
  let L : SectorConfig (n+1) → ℝ≥0∞ := fun x => Ω x * ENNReal.ofReal (χ (chartLift S b (x i).1)^2 *
        ‖A x - chartLift S b (x i).1‖⁻¹^2) * ENNReal.ofReal (‖u x‖^2)
  let R : SectorConfig (n+1) → ℝ≥0∞ := fun x => Ω x * (ENNReal.ofReal (2*‖fderiv ℝ χ (chartLift S b (x i).1)‖^2) *
          ENNReal.ofReal (‖u x‖^2) + ENNReal.ofReal (2*χ (chartLift S b (x i).1)^2) *
          ENNReal.ofReal (∑ j, ‖hardySectorGradient S u i j x‖^2))
  have mL : Measurable L := (hΩm.mul (ENNReal.measurable_ofReal.comp
    (((cχ.measurable.comp mpos).pow_const 2).mul ((hAm.sub mpos).norm.inv.pow_const 2)))).mul mU
  have mR : Measurable R := hΩm.mul ((((cdχ.norm.pow 2).const_mul 2).measurable.ennreal_ofReal.comp mpos |>.mul mU).add
    ((((cχ.pow 2).const_mul 2).measurable.ennreal_ofReal.comp mpos).mul mD))
  change ∫⁻ x, L x ∂_ ≤ 4 * ∫⁻ x, R x ∂_
  have hmR : Measurable fun z : TagFibre n => ∫⁻ y, R (chartTag S i (z, y)) ∂(volume.restrict (hardyChartRegion S b)) :=
    (mR.comp mC).lintegral_prod_right'
  rw [← pres.lintegral_comp mL, ← pres.lintegral_comp mR,
    lintegral_prod (fun p => L (chartTag S i p)) (mL.comp mC).aemeasurable,
    lintegral_prod (fun p => R (chartTag S i p)) (mR.comp mC).aemeasurable,
    ← lintegral_const_mul _ hmR]
  apply lintegral_mono_ae
  filter_upwards [TaggedHessian.fibre_many_pole_hardy S b i χ smooth compact inside u hu] with z hz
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
      chartLift S b ((chartTag S i (z, y)) i).1 = y := by
    rw [chartTag_self]; exact hardyChartPosition_lift S b hy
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
    have h := fibreGrad_sq_le χ y (Uz y) (fun j => hardySectorGradient S u i j (chartTag S i (z, y)))
    calc _ ≤ _ := h
      _ = _ := by ring
  calc Ωz * ENNReal.ofReal (∫ y, (1 / ‖y - Az‖)^2 * (χ y^2 * ‖Uz y‖^2))
      ≤ Ωz * (4 * ∫⁻ y, Gχ y) := mul_le_mul' le_rfl step
    _ = 4 * (Ωz * ∫⁻ y, Gχ y) := by ring

end FrozenPole

/-! ### The cutoff in the chart centred at `y` -/

section Cutoff
variable {S : Lattice} {a : ℝ}

/-- The derivative of the cutoff is bounded uniformly in the centre. -/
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

/-- Outside the ball of radius `a/4` the chart position does not lie in the support of the
cutoff. -/
theorem chartLift_notMem_tsupport_ballCount (ha : 0 < a) (y : Phys) {c : Cell}
    (hc : c ∉ countWindow S y (a/4)) :
    chartLift S (windowChartBase S y) c ∉ tsupport (ballCount y (a/4)) := by
  intro h
  apply hc
  refine ⟨chartLift S (windowChartBase S y) c, ballCount_support y (div_pos ha four_pos) h, ?_⟩
  exact lift_hardyChartPosition S _ c

/-- The smooth indicator function on the unit cell is the cutoff at the chart position. -/
theorem WindowFit.profile_eq_chart (hW : WindowFit S a) (ha : 0 < a) (y : Phys) (c : Cell) :
    (countProfile_cartesian S y (div_pos ha four_pos)).val c =
      ballCount y (a/4) (chartLift S (windowChartBase S y) c) := by
  have left : ∀ v ∈ closedBall y (2*(a/4)),
      chartLift S (windowChartBase S y) (greenProjection S v) = v :=
    fun v hv => hW.pos y (closedBall_subset_closedBall (by linarith) hv)
  rw [(countProfile_chart S y (div_pos ha four_pos) _ left c 0).1]
  by_cases hc : c ∈ greenProjection S '' closedBall y (2*(a/4))
  · rw [Set.indicator_of_mem hc]
  · rw [Set.indicator_of_notMem hc]
    exact (image_eq_zero_of_notMem_tsupport (chartLift_notMem_tsupport_ballCount ha y hc)).symm

end Cutoff

/-! ### Hardy's inequality for the short-range potential -/

section Costs

theorem sq_enorm_eq_ofReal {α : Type*} {E : Type*} [NormedAddCommGroup E] (f : α → E) (x : α) :
    ENNReal.ofReal (‖f x‖^2) = ‖f x‖ₑ^2 := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l} {a : ℝ}

/-- The weight `2 (2 + n)^d (n + Z)²`, with `n` the number of electrons in `U`. -/
def tagPolePowerWeight {N : ℕ} (U : Set Cell) (Z : ℝ) (d : ℕ) (x : SectorConfig N) : ℝ≥0∞ :=
  ENNReal.ofReal (2*(2+electronCount U x)^d*(electronCount U x + Z)^2)

/-- **The short-range potential at the old position.** The squared potential, times a power of the
count, is bounded by a term with the derivative of the cutoff and a term with the gradient in
electron 0. -/
theorem WindowFit.tagPole_hardy_power (B : GibbsCell M β l hl) (hW : WindowFit (Λ.supercell l hl) a) (ha : 0 < a)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (hρa : 2 * ρ ≤ a) (y : Phys) (d : ℕ) {Z : ℝ}
    (hZb : windowNuclearCharge M l hl (countWindow (Λ.supercell l hl) y a) ≤ Z) (t : ℕ) :
    ∫⁻ x, ENNReal.ofReal ((1 + electronCount (countWindow (Λ.supercell l hl) y (a/2)) x)^d *
          ((countProfile_cartesian (Λ.supercell l hl) y (div_pos ha four_pos)).val (x ⟨0, particles_pos M hl⟩).1)^2 *
          (shortPole M l hl (positiveShort (Λ.supercell l hl) η) x (x ⟨0, particles_pos M hl⟩).1)^2) *
        ‖B.ψ t x‖ₑ^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3) ≤
      4 * ∫⁻ x, tagPolePowerWeight (countWindow (Λ.supercell l hl) y a) Z d x *
        (ENNReal.ofReal (2*‖fderiv ℝ (ballCount y (a/4))
            (chartLift (Λ.supercell l hl) (windowChartBase (Λ.supercell l hl) y)
              (x ⟨0, particles_pos M hl⟩).1)‖^2) * ENNReal.ofReal (‖B.ψ t x‖^2) +
          ENNReal.ofReal (2*(ballCount y (a/4) (chartLift (Λ.supercell l hl)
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
  let P := chartLift S (windowChartBase S y)
  let χ := ballCount y (a/4)
  let w := positiveShort S η
  have hP : Measurable P := (measurePreserving_hardyChartPosition S _).measurable
  have hU'm : MeasurableSet U' := measurableSet_radialCoreBall _ _ _
  have hUU' : U ⊆ U' := countWindow_mono S y (by linarith)
  have fit4 : 2*(a/4) < greenInjectivityRadius S := by linarith [hW.fit]
  let R : (Fin 3 → Fin l) × M.Site → Cell := fun k => nucleusCell M l hl k.1 k.2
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
  have hm0n (x) : m0 x ≤ electronCount U' x := by
    rw [electronCount_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ => hc0 i x
  -- -- the weights do not depend on electron 0
  have hcu (i : Fin N) (hi : i ∈ Finset.univ.erase i0) (x : SectorConfig N) (r : Cell × Fin 2) :
      c i (Function.update x i0 r) = c i x := by
    simp only [c, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hm0u (x : SectorConfig N) (r : Cell × Fin 2) : m0 (Function.update x i0 r) = m0 x :=
    Finset.sum_congr rfl fun i hi => hcu i hi x r
  have hm0m : Measurable m0 := Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hU'm).comp (measurable_fst.comp (measurable_pi_apply i))
  have hWtm : Measurable Wt := (((hm0m.const_add 2).pow_const d).const_mul 2).mul (hm0m.add_const Kn)
  -- -- the electrons and nuclei as poles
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
    fibre_pole_weighted S (windowChartBase S y) i0 χ (ballCount_smooth y (a/4)) (cutoff_compact y ha)
      (hW.cutoff_inside ha y) (B.ψ t) hH1 (Ωe i)
      (ENNReal.measurable_ofReal.comp (hWtm.mul ((measurable_const.indicator hU'm).comp
        (measurable_fst.comp (measurable_pi_apply i)))))
      (fun x r => by simp only [Ωe, Wt, hm0u x r, hcu i hi x r])
      (fun x => P (x i).1) (hP.comp (measurable_fst.comp (measurable_pi_apply i)))
      (fun x r => by simp only [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have hFn (k : (Fin 3 → Fin l) × M.Site) :
      ∫⁻ x, Ωn k x * Hk x (P (R k)) * ρψ x ∂fermionConfigMeasure S N ≤
        4 * ∫⁻ x, Ωn k x * R0 x ∂fermionConfigMeasure S N :=
    fibre_pole_weighted S (windowChartBase S y) i0 χ (ballCount_smooth y (a/4)) (cutoff_compact y ha)
      (hW.cutoff_inside ha y) (B.ψ t) hH1 (Ωn k)
      (ENNReal.measurable_ofReal.comp (hWtm.mul_const _))
      (fun x r => by simp only [Ωn, Wt, hm0u x r])
      (fun _ => P (R k)) measurable_const (fun _ _ => rfl)
  -- pointwise
  have point (x : SectorConfig N) :
      ENNReal.ofReal ((1 + electronCount U x)^d *
          ((countProfile_cartesian S y (div_pos ha four_pos)).val (x i0).1)^2 *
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
        refine ⟨positiveShort_nonneg S η _, ?_⟩
        by_cases hi : (x i).1 ∈ U'
        · simp only [c, Set.indicator_of_mem hi, one_mul]
          exact hW.positiveShort_le η hη hρa ha y hi (hUU' hx0)
        · simp only [c, Set.indicator_of_notMem hi, zero_mul]
          by_contra hne
          exact hi ((positiveShort_window S η hη (by linarith) hx0).1
            (fun h0 => hne (le_of_eq h0)))) (fun i _ => hc0 i x)
      (fun k _ => by
        refine ⟨positiveShort_nonneg S η _, ?_⟩
        by_cases hk : R k ∈ U'
        · simp only [c', Set.indicator_of_mem hk, one_mul]
          rw [norm_sub_rev]
          exact hW.positiveShort_le η hη hρa ha y (hUU' hx0) hk
        · simp only [c', Set.indicator_of_notMem hk, zero_mul]
          by_contra hne
          exact hk ((positiveShort_window S η hη (by linarith) hx0).2
            (fun h0 => hne (le_of_eq h0)))) (fun k _ => hc'0 k) (fun k _ => hZ0 k)
    have e : shortPole M l hl w x (x i0).1 = ∑ i ∈ Finset.univ.erase i0, w ((x i).1 - (x i0).1) +
        ∑ k, Zc k * w ((x i0).1 - R k) := by
      unfold shortPole
      rw [← Finset.univ_product_univ, Finset.sum_product]
    have hnU : 1 + electronCount U x ≤ 2 + m0 x := by
      rw [electronCount_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have h1 : U.indicator (fun _ => (1:ℝ)) (x i0).1 ≤ 1 := Set.indicator_le_self' (fun _ _ => zero_le_one) _
      have h2 : ∑ i ∈ Finset.univ.erase i0, U.indicator (fun _ => (1:ℝ)) (x i).1 ≤ m0 x :=
        Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset hUU' (fun _ => zero_le_one) _
      linarith
    rw [e]
    set Q1 := ∑ i ∈ Finset.univ.erase i0, c i x * ‖P (x i).1 - P (x i0).1‖⁻¹^2
    set Q2 := ∑ k, Zc k * c' k * ‖P (R k) - P (x i0).1‖⁻¹^2
    have hQ1 : 0 ≤ Q1 := Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i x) (sq_nonneg _)
    have hQ2 : 0 ≤ Q2 := Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hZ0 k) (hc'0 k)) (sq_nonneg _)
    have hU0 := (electronCount_le U x).1
    have real : (1 + electronCount U x)^d * χ (Pz x)^2 *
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
  -- -- the sum of the weights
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
    have hp : 0 ≤ 2 + electronCount U' x := by linarith
    change 2 * (2 + m0 x)^d * (m0 x + Kn) * (m0 x + Kn) ≤ 2 * (2 + electronCount U' x)^d * (electronCount U' x + Z)^2
    have h3 : (m0 x + Kn) * (m0 x + Kn) ≤ (electronCount U' x + Z)^2 := by nlinarith
    calc 2 * (2 + m0 x)^d * (m0 x + Kn) * (m0 x + Kn) = 2 * (2 + m0 x)^d * ((m0 x + Kn) * (m0 x + Kn)) := by ring
      _ ≤ 2 * (2 + electronCount U' x)^d * (electronCount U' x + Z)^2 :=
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

end Costs

end ThermalCrystals.Interacting
