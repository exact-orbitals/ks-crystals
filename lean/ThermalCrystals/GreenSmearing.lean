import ThermalCrystals.PeriodicGreenSymbol
import ThermalCrystals.Uniqueness.Fourier
import ThermalCrystals.MollifierFloor
import ThermalCrystals.Inputs.NewtonPotentialPoisson
import ThermalCrystals.CoulombHardy
import Common.EqualNormIsometry

/-!
# Exact Green smearing in physical measure

Smear in physical
coordinates, periodize the compact short kernel, and remove its physical average.
-/

open MeasureTheory Set Metric Filter Complex Topology
open scoped ContDiff Convolution ENNReal Laplacian

noncomputable section

namespace ThermalCrystals

/-- A smooth radial probability supported in an open physical ball. -/
structure GreenSmear (a : ℝ) (η : Phys → ℝ) : Prop where
  radius_pos : 0 < a
  smooth : ContDiff ℝ ∞ η
  radial : ∀ x y, ‖x‖ = ‖y‖ → η x = η y
  nonneg : ∀ x, 0 ≤ η x
  support_ball : Function.support η ⊆ ball 0 a
  integrable : Integrable η volume
  mass_one : (∫ x, η x) = 1

/-- The bare Coulomb function. Its value at the pole follows the field convention in Lean. -/
def greenBareCoulomb (x : Phys) : ℝ := ‖x‖⁻¹

/-- The double smear of a Euclidean probability density in physical volume. -/
def greenDoubleSmear (η : Phys → ℝ) : Phys → ℝ :=
  η ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η

/-- The short part of the bare Coulomb potential with both charges smeared. -/
def shortKernel (η : Phys → ℝ) (x : Phys) : ℝ :=
  greenBareCoulomb x -
    (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η) x

/-- The physical zero-mode integral of the short kernel. -/
def shortKernelMass (η : Phys → ℝ) : ℝ := ∫ x, shortKernel η x

/-- Enclosed mass of a Euclidean density in a closed ball centered at the origin. -/
def greenEnclosedMass (ρ : Phys → ℝ) (r : ℝ) : ℝ := ∫ y in closedBall 0 r, ρ y

private theorem GreenSmear.compact {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    HasCompactSupport η :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a)
    (hη.support_ball.trans ball_subset_closedBall)

private theorem greenBareCoulomb_locallyIntegrable :
    LocallyIntegrable greenBareCoulomb volume := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
    (by norm_num [Phys]) (by norm_num [Phys]) ?_ measurable_norm.inv.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simp [greenBareCoulomb, Real.rpow_neg_one])

private theorem greenDoubleSmear_radial {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (x y : Phys) (hxy : ‖x‖ = ‖y‖) :
    greenDoubleSmear η x = greenDoubleSmear η y := by
  obtain ⟨U, hUy⟩ := RealAnalysis.EqualNormIsometry.exists_linearIsometryEquiv_of_norm_eq hxy
  unfold greenDoubleSmear
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← RealAnalysis.EqualNormIsometry.integral_comp_linearIsometryEquiv U (fun z => η z * η (y - z))]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change η z * η (x - z) = η (U z) * η (y - U z)
    rw [← hUy, ← map_sub, hη.radial (U z) z (U.norm_map z),
      hη.radial (U (x - z)) (x - z) (U.norm_map _)]

/-- The convolution of a smear with itself is a radial smooth unit probability
supported at twice its radius. -/
theorem greenDoubleSmear_data {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    GreenSmear (2 * a) (greenDoubleSmear η) where
  radius_pos := by linarith [hη.radius_pos]
  smooth := hη.compact.contDiff_convolution_right _ hη.integrable.locallyIntegrable hη.smooth
  radial := greenDoubleSmear_radial hη
  nonneg x := by
    simp only [greenDoubleSmear, convolution_def, ContinuousLinearMap.mul_apply']
    exact integral_nonneg (fun y => mul_nonneg (hη.nonneg y) (hη.nonneg (x - y)))
  support_ball := by
    intro x hx
    have hm := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hm
    have hy' := mem_ball_zero_iff.mp (hη.support_ball hy)
    have hz' := mem_ball_zero_iff.mp (hη.support_ball hz)
    exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
  integrable := hη.integrable.integrable_convolution _ hη.integrable
  mass_one := by
    rw [greenDoubleSmear, integral_convolution _ hη.integrable hη.integrable, hη.mass_one]
    norm_num

/-- Newton's shell law for a smooth radial compact unit probability
in physical coordinates. The shell identity is the explicit spherical Coulomb
average used in the bare Coulomb comparison. The derivative clause is the
enclosed-mass law along a unit radial ray. -/
def NewtonEnclosedMassLaw : Prop :=
  ∀ {a : ℝ} {ρ : Phys → ℝ}, GreenSmear a ρ →
    (∀ x : Phys, x ≠ 0 →
      (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x =
        ∫ y, ρ y / max ‖x‖ ‖y‖) ∧
    (∀ e : Phys, ‖e‖ = 1 → ∀ r : ℝ, 0 < r →
      HasDerivAt (fun t => (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) (t • e))
        (-(greenEnclosedMass ρ r) / r ^ 2) r)

private theorem shortKernel_smeared_smooth {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    ContDiff ℝ ∞ (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η) :=
  (greenDoubleSmear_data hη).compact.contDiff_convolution_right _
    greenBareCoulomb_locallyIntegrable (greenDoubleSmear_data hη).smooth

/-- Away from the pole the short kernel is nonnegative and bounded by the bare one. -/
theorem shortKernel_bounds (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {x : Phys} (hx : x ≠ 0) :
    0 ≤ shortKernel η x ∧ shortKernel η x ≤ greenBareCoulomb x := by
  let ρ := greenDoubleSmear η
  have hρ := greenDoubleSmear_data hη
  have hx' := norm_pos_iff.mpr hx
  have h := (hNewton hρ).1 x hx
  have hb : ∀ y, 0 ≤ ρ y / max ‖x‖ ‖y‖ ∧ ρ y / max ‖x‖ ‖y‖ ≤ ‖x‖⁻¹ * ρ y := by
    intro y
    have hp := hx'.trans_le (le_max_left ‖x‖ ‖y‖)
    refine ⟨div_nonneg (hρ.nonneg y) hp.le, ?_⟩
    rw [div_eq_mul_inv, mul_comm ‖x‖⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hx' (le_max_left _ _)) (hρ.nonneg y)
  have hi : Integrable (fun y => ρ y / max ‖x‖ ‖y‖) volume :=
    (hρ.integrable.const_mul ‖x‖⁻¹).mono'
      ((hρ.smooth.continuous.div (continuous_const.max continuous_norm)
        (fun y => (hx'.trans_le (le_max_left _ ‖y‖)).ne')).aestronglyMeasurable)
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]
        exact (hb y).2))
  have hl : 0 ≤ (∫ y, ρ y / max ‖x‖ ‖y‖) := integral_nonneg (fun y => (hb y).1)
  have hu := integral_mono hi (hρ.integrable.const_mul ‖x‖⁻¹) (fun y => (hb y).2)
  rw [integral_const_mul, hρ.mass_one, mul_one] at hu
  simp only [shortKernel, h, greenBareCoulomb, sub_nonneg]
  exact ⟨hu, sub_le_self _ hl⟩

/-- A radial compact smear agrees with the point potential outside its support. -/
theorem shortKernel_zero_outside (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {x : Phys} (hx : 2 * a ≤ ‖x‖) :
    shortKernel η x = 0 := by
  have hρ := greenDoubleSmear_data hη
  have hxp : 0 < ‖x‖ := (by linarith [hη.radius_pos] : 0 < 2 * a).trans_le hx
  rw [shortKernel, (hNewton hρ).1 x (norm_pos_iff.mp hxp), greenBareCoulomb]
  have he (y : Phys) :
      greenDoubleSmear η y / max ‖x‖ ‖y‖ = ‖x‖⁻¹ * greenDoubleSmear η y := by
    by_cases hy : ‖y‖ ≤ ‖x‖
    · rw [max_eq_left hy, div_eq_mul_inv, mul_comm]
    · have hy' : greenDoubleSmear η y = 0 := Function.notMem_support.mp (fun hh =>
        hy ((mem_ball_zero_iff.mp (hρ.support_ball hh)).le.trans hx))
      rw [hy', zero_div, mul_zero]
  simp_rw [he]
  rw [integral_const_mul, hρ.mass_one, mul_one, sub_self]

/-- With the positive radial coordinate, the radial derivative is
`-(1 - m(r)) / r²`, where `m(r)` is the enclosed mass of the double smear. -/
theorem shortKernel_derivative (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {e : Phys} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => shortKernel η (t • e))
      (-(1 - greenEnclosedMass (greenDoubleSmear η) r) / r ^ 2) r := by
  have hv : HasDerivAt (fun t : ℝ => greenBareCoulomb (t • e)) (-(r ^ 2)⁻¹) r := by
    apply (hasDerivAt_inv hr.ne').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    change 0 < t at ht
    simp [greenBareCoulomb, norm_smul, he, Real.norm_eq_abs, abs_of_pos ht]
  convert hv.sub ((hNewton (greenDoubleSmear_data hη)).2 e he r hr) using 1
  · rfl
  · simp only [div_eq_mul_inv]
    ring

/-- The short-kernel integral is honest on physical space. The only exceptional
point is a Lebesgue-null singleton. -/
theorem shortKernel_integrable (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) : Integrable (shortKernel η) volume := by
  let S : Set Phys := closedBall 0 (2 * a)
  have hf : Measurable (shortKernel η) :=
    measurable_norm.inv.sub (shortKernel_smeared_smooth hη).continuous.measurable
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S) ?_
  · intro x hx
    exact shortKernel_zero_outside hNewton hη
      (le_of_lt (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))))
  · have hI : IntegrableOn greenBareCoulomb S volume :=
      greenBareCoulomb_locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
    apply hI.mono' hf.aestronglyMeasurable
    have hz : ∀ᵐ x : Phys, x ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hz] with x hx
    obtain ⟨h₀, hh⟩ := shortKernel_bounds hNewton hη hx
    simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using hh



private def greenTileRep (Λ : Lattice) (j : Fin 3 → ℤ) (θ : Cell) : Phys :=
  fromCoord Λ ((UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ)) θ).val)

private theorem greenTileRep_measurable (Λ : Lattice) (j : Fin 3 → ℤ) :
    Measurable (greenTileRep Λ j) :=
  (continuous_fromCoord Λ).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)

private theorem greenTileRep_mem (Λ : Lattice) (j : Fin 3 → ℤ) (θ : Cell) :
    greenTileRep Λ j θ ∈ fromCoord Λ '' cellCube j :=
  ⟨_, (UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ)) θ).property, rfl⟩

private theorem greenTileRep_lift (Λ : Lattice) (j : Fin 3 → ℤ) {y : Phys}
    (hy : y ∈ fromCoord Λ '' cellCube j) :
    greenTileRep Λ j (Λ.lift id y) = y := by
  obtain ⟨z, hz, rfl⟩ := hy
  let z' : {z : Fin 3 → ℝ // ∀ i, z i ∈ Ioc (j i : ℝ) ((j i : ℝ) + 1)} := ⟨z, hz⟩
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  have he : Λ.lift id (fromCoord Λ z) = e.symm z' := by
    change (fun i => (toCoord Λ (fromCoord Λ z) i : UnitAddCircle)) = _
    rw [toCoord_fromCoord, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply]
  change fromCoord Λ (e (Λ.lift id (fromCoord Λ z))).val = _
  rw [he, e.apply_symm_apply]

private theorem greenTileRep_measurePreserving (Λ : Lattice) (j : Fin 3 → ℤ) :
    MeasurePreserving (greenTileRep Λ j) (ENNReal.ofReal Λ.vol • μcell)
      (volume.restrict (fromCoord Λ '' cellCube j)) := by
  refine ⟨greenTileRep_measurable Λ j, ?_⟩
  rw [← map_liftId_restrict_cellImage Λ j, Measure.map_map (greenTileRep_measurable Λ j)
    (measurable_liftId Λ)]
  rw [Measure.map_congr (show greenTileRep Λ j ∘ Λ.lift id =ᵐ[_] id by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys)) (measurableSet_cellImage Λ j)]
      with y hy
    exact greenTileRep_lift Λ j hy), Measure.map_id]

private theorem greenCompact_tile_cover (Λ : Lattice) {S : Set Phys} (hS : IsCompact S) :
    ∃ K : Finset (Fin 3 → ℤ), S ⊆ ⋃ j ∈ K, fromCoord Λ '' cellCube j := by
  classical
  obtain ⟨C, hC⟩ := hS.elim_finite_subcover (fun x : Phys => ball x 1) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by norm_num)⟩)
  refine ⟨C.biUnion (coverCells Λ), ?_⟩
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hC hx)
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (ball_subset_coverCells Λ le_rfl hxc)
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_biUnion.mpr ⟨c, hc, hj⟩, hxj⟩

/-- Periodization of a physical kernel as the sum over lattice translates.
For compact support, the sum has a common finite index set. -/
def greenPeriodize (Λ : Lattice) (f : Phys → ℝ) (θ : Cell) : ℝ :=
  ∑' j : Fin 3 → ℤ, f (greenTileRep Λ j θ)

private theorem greenPeriodize_finset (Λ : Lattice) {f : Phys → ℝ}
    (hf : HasCompactSupport f) :
    ∃ K : Finset (Fin 3 → ℤ), Function.support f ⊆ ⋃ j ∈ K, fromCoord Λ '' cellCube j ∧
      ∀ θ, greenPeriodize Λ f θ = ∑ j ∈ K, f (greenTileRep Λ j θ) := by
  classical
  obtain ⟨K, hK⟩ := greenCompact_tile_cover Λ hf
  refine ⟨K, subset_closure.trans hK, fun θ => tsum_eq_sum (fun j hj => ?_)⟩
  by_contra h
  have hy := greenTileRep_mem Λ j θ
  obtain ⟨k, hk, hxy⟩ := mem_iUnion₂.mp (hK (subset_closure h))
  exact (pairwiseDisjoint_cellImage Λ (show j ≠ k by
    intro e; exact hj (e ▸ hk))).le_bot ⟨hy, hxy⟩

/-- Change from physical integration to the periodized cell pairing. The total
mass of the cell measure is the physical cell volume. -/
theorem greenPeriodize_pairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Λ : Lattice) {f : Phys → ℝ} {g : Cell → E}
    (hf : HasCompactSupport f) (hfg : Integrable (fun y => f y • Λ.lift g y) volume) :
    (∫ θ, greenPeriodize Λ f θ • g θ ∂(ENNReal.ofReal Λ.vol • μcell)) =
      ∫ y, f y • Λ.lift g y := by
  classical
  let μ := ENNReal.ofReal Λ.vol • μcell
  obtain ⟨K, hK, hs⟩ := greenPeriodize_finset Λ hf
  have hpair (j : Fin 3 → ℤ) : (fun y => f y • Λ.lift g y) ∘ greenTileRep Λ j =
      (fun θ => f (greenTileRep Λ j θ) • g θ) := by
    funext θ
    have he : Λ.lift id (greenTileRep Λ j θ) = θ := by
      let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
      change (fun i => (toCoord Λ (fromCoord Λ (e θ).val) i : UnitAddCircle)) = θ
      rw [toCoord_fromCoord]
      calc
        _ = e.symm (e θ) := (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm
        _ = θ := e.symm_apply_apply θ
    exact congrArg (fun x => f (greenTileRep Λ j θ) • g x) he
  have hi (j : Fin 3 → ℤ) :
      Integrable (fun θ => f (greenTileRep Λ j θ) • g θ) μ := by
    rw [← hpair j]
    have hj : Integrable (fun y => f y • Λ.lift g y)
        (volume.restrict (fromCoord Λ '' cellCube j)) := hfg.integrableOn
    exact (greenTileRep_measurePreserving Λ j).integrable_comp_of_integrable hj
  simp_rw [hs, Finset.sum_smul]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ j ∈ K, fromCoord Λ '' cellCube j)
    (fun y hy => by rw [Function.notMem_support.mp (fun hh => hy (hK hh)), zero_smul])]
  rw [integral_biUnion_finset K (fun j _ => measurableSet_cellImage Λ j)
    (fun j _ k _ hjk => pairwiseDisjoint_cellImage Λ hjk) (fun _ _ => hfg.integrableOn)]
  apply Finset.sum_congr rfl
  intro j _
  have hmap := map_liftId_restrict_cellImage Λ j
  change (∫ θ, f (greenTileRep Λ j θ) • g θ ∂(ENNReal.ofReal Λ.vol • μcell)) = _
  rw [← hmap, integral_map (measurable_liftId Λ).aemeasurable
    (hmap.symm ▸ (hi j).aestronglyMeasurable)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys)) (measurableSet_cellImage Λ j)]
    with y hy
  rw [greenTileRep_lift Λ j hy]
  rfl

/-- Real physical convolution of a torus Green function with a periodized density. -/
def greenPhysicalConvolution (Λ : Lattice) (G ρ : Cell → ℝ) (θ : Cell) : ℝ :=
  ∫ ζ, G (θ - ζ) * ρ ζ ∂(ENNReal.ofReal Λ.vol • μcell)


private theorem greenDoubleSmear_support {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    Function.support (greenDoubleSmear η) ⊆ closedBall 0 (2 * a) :=
  (greenDoubleSmear_data hη).support_ball.trans ball_subset_closedBall

private theorem shortKernel_support (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) : Function.support (shortKernel η) ⊆ closedBall 0 (2 * a) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (shortKernel_zero_outside hNewton hη h.le)

private theorem compactPair_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phys → ℝ} {u : Phys → E} {K : Set Phys}
    (hf : Integrable f volume) (hK : IsCompact K) (hfs : Function.support f ⊆ K)
    (hu : Continuous u) :
    Integrable (fun x => f x • u x) volume := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := K) ?_ (fun x hx => ?_)
  swap
  · rw [Function.notMem_support.mp (fun hh => hx (hfs hh)), zero_smul]
  · refine ((hf.integrableOn (s := K)).norm.const_mul B).mono'
      (hf.aestronglyMeasurable.smul hu.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys)) hK.measurableSet] with x hx
    rw [norm_smul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)

private theorem smoothLaplacian_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Phys → E} (hφ : ContDiff ℝ ∞ φ) : Continuous (Δ φ) := by
  simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply continuous_finsetSum
  intro i _
  have hh : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (by simp)
  fun_prop

private theorem compactSupport_laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Phys → E} (hφ : HasCompactSupport φ) : HasCompactSupport (Δ φ) := by
  apply HasCompactSupport.of_support_subset_isCompact hφ
  intro x hx
  by_contra hy
  have hn : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hy
  have hz : φ =ᶠ[𝓝 x] 0 := Filter.Eventually.mono hn (fun y h => image_eq_zero_of_notMem_tsupport h)
  apply hx
  have he := (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds
  simpa only [Pi.zero_def, InnerProductSpace.laplacian_const] using he

set_option maxHeartbeats 1000000 in
private theorem shortKernel_weak_real (hNewton : NewtonEnclosedMassLaw)
    (hPoisson : NewtonPotentialPoisson) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, shortKernel η x * (-(Δ φ) x)) =
      (4 * Real.pi) * (φ 0 - (∫ x, greenDoubleSmear η x * φ x)) := by
  let b : ContDiffBump (0 : Phys) :=
    { rIn := 2 * a + 1
      rOut := 2 * a + 2
      rIn_pos := by linarith [hη.radius_pos]
      rIn_lt_rOut := by linarith }
  let ψ := fun x => b x * φ x
  have hψs : ContDiff ℝ ∞ ψ := b.contDiff.mul hφ
  have hψc : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  have Hb (x : Phys) (hx : x ∈ closedBall 0 (2 * a)) :
      ψ x = φ x ∧ (Δ ψ) x = (Δ φ) x := by
    have hxo : x ∈ ball 0 b.rIn := by
      rw [mem_ball_zero_iff]
      have := mem_closedBall_zero_iff.mp hx
      change ‖x‖ < 2 * a + 1
      linarith
    have h : ψ =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_ball.mem_nhds hxo] with y hy
      simp [ψ, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
    exact ⟨h.eq_of_nhds, (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds⟩
  have h₁ : (∫ x, shortKernel η x * (-(Δ φ) x)) =
      ∫ x, shortKernel η x * (-(Δ ψ) x) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change shortKernel η x * (-(Δ φ) x) = shortKernel η x * (-(Δ ψ) x)
      by_cases hx : x ∈ closedBall 0 (2 * a)
      · rw [(Hb x hx).2]
      · rw [Function.notMem_support.mp (fun h => hx (shortKernel_support hNewton hη h)), zero_mul, zero_mul]
  have h₂ : (∫ x, greenDoubleSmear η x * ψ x) =
      ∫ x, greenDoubleSmear η x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change greenDoubleSmear η x * ψ x = greenDoubleSmear η x * φ x
      by_cases hx : x ∈ closedBall 0 (2 * a)
      · rw [(Hb x hx).1]
      · rw [Function.notMem_support.mp (fun h => hx (greenDoubleSmear_support hη h)), zero_mul, zero_mul]
  have hcenter : (0 : Phys) ∈ closedBall 0 (2 * a) :=
    mem_closedBall_self (by linarith [hη.radius_pos])
  have hψ₀ := (Hb 0 hcenter).1
  let P (x : Phys) := -((Δ ψ) x)
  let u := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η
  have hΔc : HasCompactSupport P := (compactSupport_laplacian hψc).neg
  have hΔs : Continuous P := (smoothLaplacian_continuous hψs).neg
  have hi₁ : Integrable (fun x => greenBareCoulomb x * P x) volume :=
    (greenBareCoulomb_locallyIntegrable.integrable_smul_left_of_hasCompactSupport hΔs hΔc).congr
      (Eventually.of_forall (fun x => mul_comm (P x) (greenBareCoulomb x)))
  have hloc : LocallyIntegrable u volume := (shortKernel_smeared_smooth hη).continuous.locallyIntegrable
  have hi₂ : Integrable (fun x => u x * P x) volume :=
    (hloc.integrable_smul_left_of_hasCompactSupport hΔs hΔc).congr
      (Eventually.of_forall (fun x => mul_comm (P x) (u x)))
  have he : (∫ x, shortKernel η x * P x) =
      (∫ x, greenBareCoulomb x * P x) - (∫ x, u x * P x) := by
    calc
      _ = ∫ x, greenBareCoulomb x * P x - u x * P x :=
        integral_congr_ae (Eventually.of_forall (fun x => sub_mul (greenBareCoulomb x) (u x) (P x)))
      _ = _ := integral_sub hi₁ hi₂
  have hp := hPoisson.point ψ hψs hψc
  have hd := hPoisson.density _ ψ (greenDoubleSmear_data hη).smooth (greenDoubleSmear_data hη).compact
    hψs hψc
  change (∫ x, greenBareCoulomb x * P x) = (4 * Real.pi) * ψ 0 at hp
  change (∫ x, u x * P x) = (4 * Real.pi) * (∫ x, greenDoubleSmear η x * ψ x) at hd
  rw [h₁, he, hp, hd, h₂, hψ₀]
  ring

private theorem shortKernel_weak_complex (hNewton : NewtonEnclosedMassLaw)
    (hPoisson : NewtonPotentialPoisson) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (φ : Phys → ℂ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, shortKernel η x • (-(Δ φ) x)) =
      (4 * Real.pi) • (φ 0 - (∫ x, greenDoubleSmear η x • φ x)) := by
  have hK := isCompact_closedBall (0 : Phys) (2 * a)
  have hi₁ : Integrable (fun x => shortKernel η x • (-(Δ φ) x)) volume :=
    compactPair_integrable (shortKernel_integrable hNewton hη) hK
      (shortKernel_support hNewton hη) (smoothLaplacian_continuous hφ).neg
  have hi₂ := compactPair_integrable (greenDoubleSmear_data hη).integrable hK
    (greenDoubleSmear_support hη) hφ.continuous
  have hcoord (l : ℂ →L[ℝ] ℝ) :
      l (∫ x, shortKernel η x • (-(Δ φ) x)) =
        l ((4 * Real.pi) • (φ 0 - (∫ x, greenDoubleSmear η x • φ x))) := by
    rw [← l.integral_comp_comm hi₁, map_smul, map_sub, ← l.integral_comp_comm hi₂]
    simp only [map_smul, map_neg, smul_eq_mul]
    have hlap (x : Phys) : (Δ (l ∘ φ)) x = l ((Δ φ) x) :=
      (hφ.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt.laplacian_CLM_comp_left
    simp_rw [← hlap]
    exact shortKernel_weak_real hNewton hPoisson hη (l ∘ φ) (l.contDiff.comp hφ)
  exact Complex.ext (hcoord Complex.reCLM) (hcoord Complex.imCLM)


private theorem greenVol_pos (Λ : Lattice) : 0 < Λ.vol := abs_pos.mpr Λ.det_ne_zero

private theorem greenPeriodize_integrable (Λ : Lattice) {f : Phys → ℝ}
    (hfc : HasCompactSupport f) (hfi : Integrable f volume) :
    Integrable (greenPeriodize Λ f) μcell := by
  obtain ⟨K, _, hs⟩ := greenPeriodize_finset Λ hfc
  apply (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (greenVol_pos Λ))
    ENNReal.ofReal_ne_top).mp
  change Integrable (fun θ => greenPeriodize Λ f θ) _
  simp_rw [hs]
  exact integrable_finsetSum _ (fun j _ =>
    (greenTileRep_measurePreserving Λ j).integrable_comp_of_integrable hfi.integrableOn)

private theorem greenFourier_add (n : Fin 3 → ℤ) (x y : Cell) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp [UnitAddTorus.mFourier, fourier_apply,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem greenCoeff_integrand {f : Cell → ℂ} (hf : Integrable f μcell) (n : Fin 3 → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier (-n) x * f x) μcell :=
  hf.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
    (ae_of_all _ (UnitAddTorus.mFourier (-n)).norm_coe_le_norm)

local instance : μcell.IsNegInvariant := by
  constructor
  exact (measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
    (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
      (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq

private theorem greenCoeff_sub {f g : Cell → ℂ} (hf : Integrable f μcell) (hg : Integrable g μcell)
    (n : Fin 3 → ℤ) : coeff (f - g) n = coeff f n - coeff g n := by
  simp only [coeff, Pi.sub_apply, mul_sub]
  exact integral_sub (greenCoeff_integrand hf n) (greenCoeff_integrand hg n)

private theorem greenCoeff_smul (c : ℂ) (f : Cell → ℂ) (n : Fin 3 → ℤ) :
    coeff (fun x => c * f x) n = c * coeff f n := by
  unfold coeff
  rw [← integral_const_mul]
  congr 1
  funext x
  ring

private theorem greenCoeff_zero (f : Cell → ℂ) : coeff f 0 = ∫ θ, f θ ∂μcell := by
  simp [coeff, UnitAddTorus.mFourier_zero]

private theorem greenFourier_eq_of_coeff {f g : Cell → ℂ} (hf : Integrable f μcell)
    (hg : Integrable g μcell) (h : ∀ n, coeff f n = coeff g n) : f =ᵐ[μcell] g := by
  have H := Uniqueness.ae_zero_of_coeff_zero (hf.sub hg) (fun n => by rw [greenCoeff_sub hf hg, h, sub_self])
  exact H.mono (fun x hx => sub_eq_zero.mp hx)

set_option maxHeartbeats 1000000 in
private theorem greenCharacter_laplacian (Λ : Lattice) (n : Fin 3 → ℤ) (x : Phys) :
    -((Δ (Λ.lift (UnitAddTorus.mFourier (-n)))) x) =
      (-Λ.lapSymbol n : ℝ) • Λ.lift (UnitAddTorus.mFourier (-n)) x := by
  let φ := UnitAddTorus.mFourier (-n)
  let u : Cell → ℂ := fun θ => (-Λ.lapSymbol n : ℝ) • φ θ
  have hφ : IsSmoothCell (⇑φ) := by
    let A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := (Matrix.mulVecLin Λ.A).toContinuousLinearMap
    let toL : (Fin 3 → ℝ) ≃L[ℝ] Phys :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
    have H : ContDiff ℝ ∞ (fromCoord Λ) := toL.contDiff.comp A.contDiff
    have he : (Λ.lift (⇑φ)) ∘ fromCoord Λ = (fun z => φ (toCell z)) := by
      funext z
      change φ (toCell (toCoord Λ (fromCoord Λ z))) = φ (toCell z)
      rw [toCoord_fromCoord]
    have hp : ContDiff ℝ ∞ (Λ.lift (⇑φ)) := Uniqueness.contDiff_lift_mFourier Λ (-n)
    have hh := hp.comp H
    rw [he] at hh
    exact hh
  obtain ⟨g, hg, hcoeff⟩ := periodicGreen_smooth_laplacian Λ φ hφ
  have hu : Continuous u := by
    change Continuous ((-Λ.lapSymbol n : ℝ) • (φ : Cell → ℂ))
    exact φ.continuous.const_smul _
  let _ : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  have he := (g.continuous.ae_eq_iff_eq μcell hu).mp
    (greenFourier_eq_of_coeff (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hu.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun m => by
        rw [hcoeff]
        change _ = coeff (fun θ => (-Λ.lapSymbol n : ℂ) * φ θ) m
        rw [greenCoeff_smul]
        change _ = (-Λ.lapSymbol n : ℂ) * coeff (UnitAddTorus.mFourier (-n)) m
        rw [coeff_mFourier]
        by_cases hm : m = -n
        · subst m
          simp [symbol_neg]
        · simp [hm]))
  rw [← hg x, he]
  rfl

private theorem greenPeriodize_character (Λ : Lattice) {f : Phys → ℝ} {K : Set Phys}
    (hK : IsCompact K) (hs : Function.support f ⊆ K) (hi : Integrable f volume)
    (n : Fin 3 → ℤ) :
    (Λ.vol : ℂ) * coeff (fun θ => (greenPeriodize Λ f θ : ℂ)) n =
      ∫ x, f x • Λ.lift (UnitAddTorus.mFourier (-n)) x := by
  let χ := UnitAddTorus.mFourier (-n)
  have hχ := (Uniqueness.contDiff_lift_mFourier Λ (-n)).continuous
  have hh := greenPeriodize_pairing Λ (g := (⇑χ : Cell → ℂ))
    (HasCompactSupport.of_support_subset_isCompact hK hs) (compactPair_integrable hi hK hs hχ)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (greenVol_pos Λ).le] at hh
  simp only [Complex.real_smul] at hh
  simpa only [coeff, χ, Complex.real_smul, mul_comm (greenPeriodize Λ f _ : ℂ)] using hh

private theorem greenPhysicalConvolution_integrable {Λ : Lattice} {G ρ : Cell → ℝ}
    (hG : Integrable G μcell) (hρ : Integrable ρ μcell) :
    Integrable (greenPhysicalConvolution Λ G ρ) μcell := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  change Integrable (fun x => greenPhysicalConvolution Λ G ρ x) μcell
  simpa only [greenPhysicalConvolution, integral_smul_measure, ENNReal.toReal_ofReal (greenVol_pos Λ).le,
    smul_eq_mul, convolution_mul_swap] using
    (hG.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hρ).const_mul Λ.vol

private theorem greenPhysicalConvolution_coeff {Λ : Lattice} {G ρ : Cell → ℝ}
    (hG : Integrable G μcell) (hρ : Integrable ρ μcell) (n : Fin 3 → ℤ) :
    coeff (fun θ => (greenPhysicalConvolution Λ G ρ θ : ℂ)) n =
      (Λ.vol : ℂ) * coeff (fun θ => (G θ : ℂ)) n * coeff (fun θ => (ρ θ : ℂ)) n := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let χ := UnitAddTorus.mFourier (-n)
  let P (x : Cell) := χ x * (G x : ℂ)
  let Q (x : Cell) := χ x * (ρ x : ℂ)
  have hP : Integrable P μcell := greenCoeff_integrand hG.ofReal n
  have hQ : Integrable Q μcell := greenCoeff_integrand hρ.ofReal n
  have hp (x : Cell) : χ x * (greenPhysicalConvolution Λ G ρ x : ℂ) =
      (Λ.vol : ℂ) * (P ⋆[ContinuousLinearMap.mul ℂ ℂ, μcell] Q) x := by
    rw [greenPhysicalConvolution, integral_smul_measure, ENNReal.toReal_ofReal (greenVol_pos Λ).le]
    simp only [smul_eq_mul, Complex.ofReal_mul, ← integral_complex_ofReal]
    rw [convolution_mul_swap, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      have hh := greenFourier_add (-n) (x - y) y
      rw [sub_add_cancel] at hh
      dsimp [P, Q, χ]
      rw [hh]
      ring
  change (∫ x, χ x * (greenPhysicalConvolution Λ G ρ x : ℂ) ∂μcell) = _
  simp_rw [hp]
  rw [integral_const_mul, integral_convolution _ hP hQ, ContinuousLinearMap.mul_apply']
  simp only [P, Q, χ, coeff]
  ring


private theorem greenKernel_poisson_coeff (hNewton : NewtonEnclosedMassLaw)
    (hPoisson : NewtonPotentialPoisson) {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (Λ : Lattice) (n : Fin 3 → ℤ) :
    (-Λ.lapSymbol n : ℂ) * ((Λ.vol : ℂ) *
      coeff (fun θ => (greenPeriodize Λ (shortKernel η) θ : ℂ)) n) =
      (4 * Real.pi : ℂ) * (1 - (Λ.vol : ℂ) *
        coeff (fun θ => (greenPeriodize Λ (greenDoubleSmear η) θ : ℂ)) n) := by
  let χ := UnitAddTorus.mFourier (-n)
  let φ := Λ.lift χ
  have hK := isCompact_closedBall (0 : Phys) (2 * a)
  have hρ := greenPeriodize_character Λ hK (greenDoubleSmear_support hη)
    (greenDoubleSmear_data hη).integrable n
  have hw := greenPeriodize_character Λ hK (shortKernel_support hNewton hη)
    (shortKernel_integrable hNewton hη) n
  have hφ := Uniqueness.contDiff_lift_mFourier Λ (-n)
  have h := shortKernel_weak_complex hNewton hPoisson hη φ hφ
  have hzero : φ 0 = 1 := by
    simp [φ, χ, Lattice.lift, Matrix.mulVec, dotProduct, UnitAddTorus.mFourier]
  have hde (x : Phys) : -((Δ φ) x) = (-Λ.lapSymbol n : ℝ) • φ x :=
    greenCharacter_laplacian Λ n x
  have he : (∫ x, shortKernel η x • (-(Δ φ) x)) =
      (-Λ.lapSymbol n : ℂ) * (∫ x, shortKernel η x • φ x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change shortKernel η x • (-(Δ φ) x) =
        (-Λ.lapSymbol n : ℂ) * (shortKernel η x • φ x)
      rw [hde]
      simp only [Complex.real_smul, Complex.ofReal_neg]
      ring
  rw [hw, hρ, ← he]
  simpa only [hzero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private theorem shortKernel_periodized_mean (hNewton : NewtonEnclosedMassLaw)
    {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) (Λ : Lattice) :
    (∫ θ, greenPeriodize Λ (shortKernel η) θ ∂μcell) = shortKernelMass η / Λ.vol := by
  have h := greenPeriodize_pairing (E := ℝ) Λ (g := fun _ => 1)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) (2 * a))
      (shortKernel_support hNewton hη)) (by
        simpa [Lattice.lift, smul_eq_mul] using (shortKernel_integrable hNewton hη))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (greenVol_pos Λ).le] at h
  apply (eq_div_iff (greenVol_pos Λ).ne').mpr
  simpa [Lattice.lift, smul_eq_mul, mul_comm, shortKernelMass] using h

/-- Equation (2) of local Gibbs feasibility in physical volume. The short
kernel supplies the point-source difference and its physical average supplies
the zero-mode correction. -/
theorem green_smear_split (hNewton : NewtonEnclosedMassLaw) (hPoisson : NewtonPotentialPoisson)
    {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    G =ᵐ[μcell] fun θ =>
      greenPhysicalConvolution Λ G (greenPeriodize Λ (greenDoubleSmear η)) θ +
        greenPeriodize Λ (shortKernel η) θ - shortKernelMass η / Λ.vol := by
  let ρ := greenPeriodize Λ (greenDoubleSmear η)
  let W := greenPeriodize Λ (shortKernel η)
  let U := greenPhysicalConvolution Λ G ρ
  let m := shortKernelMass η / Λ.vol
  have hρ : Integrable ρ μcell :=
    greenPeriodize_integrable Λ (greenDoubleSmear_data hη).compact (greenDoubleSmear_data hη).integrable
  have hW : Integrable W μcell :=
    greenPeriodize_integrable Λ (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Phys) (2 * a)) (shortKernel_support hNewton hη))
      (shortKernel_integrable hNewton hη)
  have hU : Integrable U μcell := greenPhysicalConvolution_integrable (Λ := Λ) hG.1 hρ
  have hF : Integrable (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) μcell :=
    ((hU.add hW).sub (integrable_const m)).ofReal
  have hcoeff (n : Fin 3 → ℤ) :
      coeff (fun θ => (G θ : ℂ)) n = coeff (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) n := by
    have hUeq := greenPhysicalConvolution_coeff (Λ := Λ) hG.1 hρ n
    have hG' := periodicGreen_coeff hG n
    have hsum :
        coeff (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) n =
          coeff (fun θ => (U θ : ℂ)) n + coeff (fun θ => (W θ : ℂ)) n -
            coeff (fun _ => (m : ℂ)) n := by
      let V₁ (θ : Cell) := (U θ : ℂ)
      let V₂ (θ : Cell) := (W θ : ℂ)
      have hVW : Integrable (V₁ + V₂) μcell := hU.ofReal.add hW.ofReal
      have he : (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) = (V₁ + V₂) - fun _ => (m : ℂ) := by
        funext θ
        simp [V₁, V₂]
      rw [he, greenCoeff_sub hVW (integrable_const (m : ℂ))]
      have ha : coeff (V₁ + V₂) n = coeff V₁ n + coeff V₂ n := by
        simp only [coeff, Pi.add_apply, mul_add]
        exact integral_add (greenCoeff_integrand hU.ofReal n) (greenCoeff_integrand hW.ofReal n)
      rw [ha]
    rw [hsum, hUeq, hG']
    by_cases hn : n = 0
    · subst n
      simp only [greenCoeff_zero, integral_complex_ofReal]
      have hm : (∫ θ, W θ ∂μcell) = m := shortKernel_periodized_mean hNewton hη Λ
      rw [hm]
      simp
    · simp only [ite_eq_right hn]
      have hc : coeff (fun _ => (m : ℂ)) n = 0 := by
        have he : coeff (fun _ : Cell => (1 : ℂ)) n = 0 := by
          have he : coeff (UnitAddTorus.mFourier 0) n = 0 := by simp [coeff_mFourier, hn]
          rwa [UnitAddTorus.mFourier_zero] at he
        simpa only [mul_one, he, mul_zero] using greenCoeff_smul (m : ℂ) (fun _ => 1) n
      rw [hc, sub_zero]
      have hweq := greenKernel_poisson_coeff hNewton hPoisson hη Λ n
      have hV := (greenVol_pos Λ).ne'
      have hlam := neg_ne_zero.mpr (symbol_ne Λ hn)
      have hNe : (Λ.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
      have hLeb : (-Λ.lapSymbol n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      have hden : ((Λ.vol : ℂ) * (-Λ.lapSymbol n : ℂ)) ≠ 0 := mul_ne_zero hNe hLeb
      have hw' :
          coeff (fun θ => (W θ : ℂ)) n =
            (4 * Real.pi : ℂ) * (1 - (Λ.vol : ℂ) * coeff (fun θ => (ρ θ : ℂ)) n) /
              ((Λ.vol : ℂ) * (-Λ.lapSymbol n : ℂ)) := by
        apply (eq_div_iff hden).mpr
        dsimp only [W, ρ]
        linear_combination hweq
      rw [hw']
      push_cast
      have hden' : (Λ.vol : ℂ) * -(Λ.lapSymbol n : ℂ) ≠ 0 := by
        simpa only [Complex.ofReal_neg] using hden
      field_simp
      ring
  exact (greenFourier_eq_of_coeff hG.1.ofReal hF hcoeff).mono (fun θ h => Complex.ofReal_injective h)

/-- Local representative estimate.
The reference radius is less than a quarter of the injectivity radius
(half the shortest nonzero lattice period). The constant is uniform in the
homothetic scale and in the reduced almost-everywhere Green representative. -/
def GreenOffPoleLocalLaw : Prop :=
  ∀ (A : Lattice) (δ : ℝ), 0 < δ →
    (∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord A (fun i => (n i : ℝ))‖) →
    ∃ C ≥ 0, ∀ (L : ℕ) (hL : 1 ≤ L) (G : Cell → ℝ), IsPeriodicGreen (A.supercell L hL) G →
      ∃ u : Cell → ℝ, u =ᵐ[μcell] G ∧
        ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ →
          |(A.supercell L hL).lift u x - greenBareCoulomb x| ≤ C / (L : ℝ)

theorem greenLift_neg (Λ : Lattice) (x : Phys) :
    Λ.lift (id : Cell → Cell) (-x) = -(Λ.lift id x) := by
  have he : (fun j => (-x : Phys) j) = -(fun j => x j) := rfl
  ext i
  change ((Λ.A⁻¹.mulVec (fun j => (-x : Phys) j) i : ℝ) : UnitAddCircle) =
    -((Λ.A⁻¹.mulVec (fun j => x j) i : ℝ) : UnitAddCircle)
  rw [he, Matrix.mulVec_neg, Pi.neg_apply, QuotientAddGroup.mk_neg]

private theorem greenSmear_origin_pairing {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    {Λ : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell) :
    greenPhysicalConvolution Λ G (greenPeriodize Λ (greenDoubleSmear η)) 0 =
      ∫ y, greenDoubleSmear η y * Λ.lift G (-y) := by
  let ρ := greenDoubleSmear η
  let g := fun θ : Cell => G (-θ)
  have hg : Integrable g μcell := (Measure.measurePreserving_neg μcell).integrable_comp_of_integrable hG
  have hl := locallyIntegrable_lift_of_cell Λ (hg.smul_measure ENNReal.ofReal_ne_top)
  have hρ := greenDoubleSmear_data hη
  have he := greenPeriodize_pairing Λ (g := g) hρ.compact
    (hl.integrable_smul_left_of_hasCompactSupport hρ.smooth.continuous hρ.compact)
  unfold greenPhysicalConvolution
  calc
    _ = ∫ θ, greenPeriodize Λ ρ θ • g θ ∂(ENNReal.ofReal Λ.vol • μcell) := by
      simp only [g, zero_sub, smul_eq_mul, mul_comm]
      rfl
    _ = _ := he.trans (integral_congr_ae (Eventually.of_forall fun y => by
      change ρ y * G (-(Λ.lift id y)) = ρ y * G (Λ.lift id (-y))
      rw [greenLift_neg]))

set_option maxHeartbeats 650000 in
private theorem greenSelf_majorant_integrable {a B : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) :
    Integrable (fun y => greenDoubleSmear η y * (greenBareCoulomb y + B)) volume := by
  let ρ := greenDoubleSmear η
  let K : Set Phys := closedBall 0 (2 * a)
  let v := K.indicator greenBareCoulomb
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvi : Integrable v volume := (integrable_indicator_iff hK.measurableSet).mpr
    (greenBareCoulomb_locallyIntegrable.integrableOn_isCompact hK)
  have hvs : Function.support v ⊆ K := by
    intro y hy
    by_contra hn
    exact hy (indicator_of_notMem hn _)
  have hd := greenDoubleSmear_data hη
  have hvρ : Integrable (fun y => v y • ρ y) volume :=
    compactPair_integrable hvi hK hvs hd.smooth.continuous
  have h₁ : Integrable (fun y => ρ y * greenBareCoulomb y) volume := by
    apply hvρ.congr
    exact Eventually.of_forall fun y => by
      change K.indicator greenBareCoulomb y * ρ y = ρ y * greenBareCoulomb y
      by_cases hy : y ∈ K
      · rw [indicator_of_mem hy, mul_comm]
      · have hz : ρ y = 0 := Function.notMem_support.mp (fun h => hy (greenDoubleSmear_support hη h))
        rw [hz, zero_mul, mul_zero]
  have h₂ : Integrable (fun y => ρ y * B) volume := hd.integrable.mul_const B
  have he : (fun y => ρ y * (greenBareCoulomb y + B)) =
      (fun y => ρ y * greenBareCoulomb y) + (fun y => ρ y * B) := funext fun y => mul_add _ _ _
  change Integrable (fun y => ρ y * (greenBareCoulomb y + B)) volume
  rw [he]
  exact h₁.add h₂

set_option maxHeartbeats 650000 in
private theorem greenSelf_pointwise_majorant {a δ B : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) (haδ : 2 * a ≤ δ) {Λ : Lattice} {G u : Cell → ℝ}
    (hrep : u =ᵐ[μcell] G)
    (hlocal : ∀ x : Phys, 0 < ‖x‖ → ‖x‖ ≤ δ → |Λ.lift u x - greenBareCoulomb x| ≤ B) :
    ∀ᵐ y ∂(volume : Measure Phys),
      ‖greenDoubleSmear η y * Λ.lift G (-y)‖ ≤
        greenDoubleSmear η y * (greenBareCoulomb y + B) := by
  let ρ := greenDoubleSmear η
  have hρ := greenDoubleSmear_data hη
  have hAE := ae_lift_eq_of_ae Λ hrep
  have hneg : ∀ᵐ y : Phys, Λ.lift u (-y) = Λ.lift G (-y) :=
    (Measure.measurePreserving_neg (volume : Measure Phys)).quasiMeasurePreserving.ae_eq_comp hAE
  have hne : ∀ᵐ y : Phys, y ≠ 0 := by
    rw [ae_iff]
    exact measure_mono_null (fun y hy => mem_singleton_iff.mpr (Classical.not_not.mp hy))
      (measure_singleton (0 : Phys))
  filter_upwards [hneg, hne] with y hy hy₀
  change ‖ρ y * Λ.lift G (-y)‖ ≤ ρ y * (greenBareCoulomb y + B)
  by_cases hs : y ∈ Function.support ρ
  · have hn := norm_pos_iff.mpr hy₀
    have hr := (mem_ball_zero_iff.mp (hρ.support_ball hs)).le.trans haδ
    have hpos : 0 < ‖-y‖ := by rwa [norm_neg]
    have hrad : ‖-y‖ ≤ δ := by rwa [norm_neg]
    have hb : |Λ.lift G (-y) - greenBareCoulomb y| ≤ B := by
      have he := hlocal (-y) hpos hrad
      simpa only [greenBareCoulomb, norm_neg, hy] using he
    have hv : 0 ≤ greenBareCoulomb y := inv_nonneg.mpr (norm_nonneg y)
    have he : |Λ.lift G (-y)| ≤ greenBareCoulomb y + B := calc
      _ = |(Λ.lift G (-y) - greenBareCoulomb y) + greenBareCoulomb y| :=
        congrArg abs (sub_add_cancel _ _).symm
      _ ≤ |Λ.lift G (-y) - greenBareCoulomb y| + |greenBareCoulomb y| := abs_add_le _ _
      _ ≤ B + greenBareCoulomb y := by
        rw [abs_of_nonneg hv]
        exact add_le_add hb le_rfl
      _ = _ := add_comm _ _
    have hnρ : 0 ≤ ρ y := hρ.nonneg y
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hnρ]
    exact mul_le_mul_of_nonneg_left he hnρ
  · simp only [Function.notMem_support.mp hs, zero_mul, norm_zero, le_refl]

/-- The diagonal smear pairing is uniformly bounded for homothetic cells.
The fixed smear fits in the local estimate ball and is small relative to
the site separation. -/
theorem green_self_bounded (hLocal : GreenOffPoleLocalLaw) (A : Lattice)
    {δ a d : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    (hδ : 0 < δ) (hδsep : ∀ n : Fin 3 → ℤ, n ≠ 0 →
      8 * δ < ‖fromCoord A (fun i => (n i : ℝ))‖) (haδ : 2 * a ≤ δ) (_had : 4 * a < d) :
    ∃ C ≥ 0, ∀ (L : ℕ) (hL : 1 ≤ L) (G : Cell → ℝ), IsPeriodicGreen (A.supercell L hL) G →
      |greenPhysicalConvolution (A.supercell L hL) G
        (greenPeriodize (A.supercell L hL) (greenDoubleSmear η)) 0| ≤ C := by
  obtain ⟨B, hB, hrep⟩ := hLocal A δ hδ hδsep
  let ρ := greenDoubleSmear η
  have hρ := greenDoubleSmear_data hη
  let C := ∫ y, ρ y * (greenBareCoulomb y + B)
  have hC : 0 ≤ C := integral_nonneg (fun y => mul_nonneg (hρ.nonneg y)
    (add_nonneg (inv_nonneg.mpr (norm_nonneg _)) hB))
  refine ⟨C, hC, fun L hL G hG => ?_⟩
  let Λ := A.supercell L hL
  obtain ⟨u, hu, hlocal⟩ := hrep L hL G hG
  have hLr : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hU (x : Phys) (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ δ) :
      |Λ.lift u x - greenBareCoulomb x| ≤ B :=
    (hlocal x hx hx').trans (div_le_self hB hLr)
  let F (y : Phys) := ρ y * Λ.lift G (-y)
  have hbound : ∀ᵐ y ∂(volume : Measure Phys), ‖F y‖ ≤ ρ y * (greenBareCoulomb y + B) :=
    greenSelf_pointwise_majorant hη haδ hu hU
  have hI : Integrable (fun y => ρ y * (greenBareCoulomb y + B)) volume :=
    greenSelf_majorant_integrable hη
  have hpair : greenPhysicalConvolution Λ G (greenPeriodize Λ ρ) 0 = ∫ y, F y :=
    greenSmear_origin_pairing hη hG.1
  calc
    _ = |∫ y, F y| := congrArg abs hpair
    _ = ‖∫ y, F y‖ := (Real.norm_eq_abs _).symm
    _ ≤ C := norm_integral_le_of_norm_le (f := F) hI hbound


/-- The regularized part of the Coulomb potential stays bounded near the
origin, so the short kernel is strictly positive on a punctured ball. -/
theorem shortKernel_positive_near_origin {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    ∃ r > 0, ∀ x : Phys, 0 < ‖x‖ → ‖x‖ < r → 0 < shortKernel η x := by
  let u := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Phys) 1).exists_bound_of_continuousOn
    (shortKernel_smeared_smooth hη).continuous.continuousOn
  let R := max 0 B + 1
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨min 1 R⁻¹, lt_min zero_lt_one (inv_pos.mpr hR), fun x hx hxR => ?_⟩
  have hx₁ := hxR.trans_le (min_le_left _ _)
  have hx' := hxR.trans_le (min_le_right _ _)
  have hb : u x ≤ B := (le_abs_self _).trans
    (hB x (mem_closedBall_zero_iff.mpr hx₁.le))
  have hRb : B < R := by linarith [le_max_right (0 : ℝ) B]
  change 0 < ‖x‖⁻¹ - u x
  apply sub_pos.mpr
  exact (hb.trans_lt hRb).trans ((lt_inv_comm₀ hR hx).mpr hx')

/-! ### One-sided smearing

The same Newton and Poisson argument for a single smooth radial unit charge
`ρ` against a point charge. `shortKernel η` is the special case
`pointShort (greenDoubleSmear η)`. This is the comparison of a smeared
electron with a point electron or nucleus. -/

/-- The point potential minus the potential of the smeared unit charge `ρ`. -/
def pointShort (ρ : Phys → ℝ) (x : Phys) : ℝ :=
  greenBareCoulomb x - (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x

/-- The physical zero-mode integral of `pointShort ρ`. -/
def pointShortMass (ρ : Phys → ℝ) : ℝ := ∫ x, pointShort ρ x

theorem shortKernel_eq_pointShort (η : Phys → ℝ) : shortKernel η = pointShort (greenDoubleSmear η) := rfl

private theorem pointShort_smeared_smooth {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    ContDiff ℝ ∞ (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) :=
  hρ.compact.contDiff_convolution_right _ greenBareCoulomb_locallyIntegrable hρ.smooth

/-- Newton comparison for one smeared charge: away from the pole the smeared
potential lies between zero and the point potential. -/
theorem pointShort_bounds (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) {x : Phys} (hx : x ≠ 0) :
    0 ≤ pointShort ρ x ∧ pointShort ρ x ≤ greenBareCoulomb x := by
  have hx' := norm_pos_iff.mpr hx
  have h := (hNewton hρ).1 x hx
  have hb : ∀ y, 0 ≤ ρ y / max ‖x‖ ‖y‖ ∧ ρ y / max ‖x‖ ‖y‖ ≤ ‖x‖⁻¹ * ρ y := by
    intro y
    have hp := hx'.trans_le (le_max_left ‖x‖ ‖y‖)
    refine ⟨div_nonneg (hρ.nonneg y) hp.le, ?_⟩
    rw [div_eq_mul_inv, mul_comm ‖x‖⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hx' (le_max_left _ _)) (hρ.nonneg y)
  have hi : Integrable (fun y => ρ y / max ‖x‖ ‖y‖) volume :=
    (hρ.integrable.const_mul ‖x‖⁻¹).mono'
      ((hρ.smooth.continuous.div (continuous_const.max continuous_norm)
        (fun y => (hx'.trans_le (le_max_left _ ‖y‖)).ne')).aestronglyMeasurable)
      (Eventually.of_forall (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb y).1]
        exact (hb y).2))
  have hl : 0 ≤ (∫ y, ρ y / max ‖x‖ ‖y‖) := integral_nonneg (fun y => (hb y).1)
  have hu := integral_mono hi (hρ.integrable.const_mul ‖x‖⁻¹) (fun y => (hb y).2)
  rw [integral_const_mul, hρ.mass_one, mul_one] at hu
  simp only [pointShort, h, greenBareCoulomb, sub_nonneg]
  exact ⟨hu, sub_le_self _ hl⟩

/-- Newton's theorem: outside the support of `ρ` the smeared potential equals
the point potential. -/
theorem pointShort_zero_outside (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) {x : Phys} (hx : a ≤ ‖x‖) :
    pointShort ρ x = 0 := by
  have hxp : 0 < ‖x‖ := hρ.radius_pos.trans_le hx
  rw [pointShort, (hNewton hρ).1 x (norm_pos_iff.mp hxp), greenBareCoulomb]
  have he (y : Phys) :
      ρ y / max ‖x‖ ‖y‖ = ‖x‖⁻¹ * ρ y := by
    by_cases hy : ‖y‖ ≤ ‖x‖
    · rw [max_eq_left hy, div_eq_mul_inv, mul_comm]
    · have hy' : ρ y = 0 := Function.notMem_support.mp (fun hh =>
        hy ((mem_ball_zero_iff.mp (hρ.support_ball hh)).le.trans hx))
      rw [hy', zero_div, mul_zero]
  simp_rw [he]
  rw [integral_const_mul, hρ.mass_one, mul_one, sub_self]

theorem pointShort_integrable (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) : Integrable (pointShort ρ) volume := by
  let S : Set Phys := closedBall 0 a
  have hf : Measurable (pointShort ρ) :=
    measurable_norm.inv.sub (pointShort_smeared_smooth hρ).continuous.measurable
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S) ?_
  · intro x hx
    exact pointShort_zero_outside hNewton hρ
      (le_of_lt (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))))
  · have hI : IntegrableOn greenBareCoulomb S volume :=
      greenBareCoulomb_locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
    apply hI.mono' hf.aestronglyMeasurable
    have hz : ∀ᵐ x : Phys, x ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hz] with x hx
    obtain ⟨h₀, hh⟩ := pointShort_bounds hNewton hρ hx
    simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using hh

theorem pointShort_support (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) : Function.support (pointShort ρ) ⊆ closedBall 0 a := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (pointShort_zero_outside hNewton hρ h.le)

private theorem pointSmear_support {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    Function.support ρ ⊆ closedBall 0 a :=
  hρ.support_ball.trans ball_subset_closedBall

set_option maxHeartbeats 1000000 in
private theorem pointShort_weak_real (hNewton : NewtonEnclosedMassLaw)
    (hPoisson : NewtonPotentialPoisson) {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, pointShort ρ x * (-(Δ φ) x)) =
      (4 * Real.pi) * (φ 0 - (∫ x, ρ x * φ x)) := by
  let b : ContDiffBump (0 : Phys) :=
    { rIn := a + 1
      rOut := a + 2
      rIn_pos := by linarith [hρ.radius_pos]
      rIn_lt_rOut := by linarith }
  let ψ := fun x => b x * φ x
  have hψs : ContDiff ℝ ∞ ψ := b.contDiff.mul hφ
  have hψc : HasCompactSupport ψ := b.hasCompactSupport.mul_right
  have Hb (x : Phys) (hx : x ∈ closedBall 0 a) :
      ψ x = φ x ∧ (Δ ψ) x = (Δ φ) x := by
    have hxo : x ∈ ball 0 b.rIn := by
      rw [mem_ball_zero_iff]
      have := mem_closedBall_zero_iff.mp hx
      change ‖x‖ < a + 1
      linarith
    have h : ψ =ᶠ[𝓝 x] φ := by
      filter_upwards [isOpen_ball.mem_nhds hxo] with y hy
      simp [ψ, b.one_of_mem_closedBall (ball_subset_closedBall hy)]
    exact ⟨h.eq_of_nhds, (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds⟩
  have h₁ : (∫ x, pointShort ρ x * (-(Δ φ) x)) =
      ∫ x, pointShort ρ x * (-(Δ ψ) x) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change pointShort ρ x * (-(Δ φ) x) = pointShort ρ x * (-(Δ ψ) x)
      by_cases hx : x ∈ closedBall 0 a
      · rw [(Hb x hx).2]
      · rw [Function.notMem_support.mp (fun h => hx (pointShort_support hNewton hρ h)), zero_mul, zero_mul]
  have h₂ : (∫ x, ρ x * ψ x) = ∫ x, ρ x * φ x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ρ x * ψ x = ρ x * φ x
      by_cases hx : x ∈ closedBall 0 a
      · rw [(Hb x hx).1]
      · rw [Function.notMem_support.mp (fun h => hx (pointSmear_support hρ h)), zero_mul, zero_mul]
  have hcenter : (0 : Phys) ∈ closedBall 0 a :=
    mem_closedBall_self hρ.radius_pos.le
  have hψ₀ := (Hb 0 hcenter).1
  let P (x : Phys) := -((Δ ψ) x)
  let u := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ
  have hΔc : HasCompactSupport P := (compactSupport_laplacian hψc).neg
  have hΔs : Continuous P := (smoothLaplacian_continuous hψs).neg
  have hi₁ : Integrable (fun x => greenBareCoulomb x * P x) volume :=
    (greenBareCoulomb_locallyIntegrable.integrable_smul_left_of_hasCompactSupport hΔs hΔc).congr
      (Eventually.of_forall (fun x => mul_comm (P x) (greenBareCoulomb x)))
  have hloc : LocallyIntegrable u volume := (pointShort_smeared_smooth hρ).continuous.locallyIntegrable
  have hi₂ : Integrable (fun x => u x * P x) volume :=
    (hloc.integrable_smul_left_of_hasCompactSupport hΔs hΔc).congr
      (Eventually.of_forall (fun x => mul_comm (P x) (u x)))
  have he : (∫ x, pointShort ρ x * P x) =
      (∫ x, greenBareCoulomb x * P x) - (∫ x, u x * P x) := by
    calc
      _ = ∫ x, greenBareCoulomb x * P x - u x * P x :=
        integral_congr_ae (Eventually.of_forall (fun x => sub_mul (greenBareCoulomb x) (u x) (P x)))
      _ = _ := integral_sub hi₁ hi₂
  have hp := hPoisson.point ψ hψs hψc
  have hd := hPoisson.density _ ψ hρ.smooth hρ.compact hψs hψc
  change (∫ x, greenBareCoulomb x * P x) = (4 * Real.pi) * ψ 0 at hp
  change (∫ x, u x * P x) = (4 * Real.pi) * (∫ x, ρ x * ψ x) at hd
  rw [h₁, he, hp, hd, h₂, hψ₀]
  ring

private theorem pointShort_weak_complex (hNewton : NewtonEnclosedMassLaw)
    (hPoisson : NewtonPotentialPoisson) {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (φ : Phys → ℂ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, pointShort ρ x • (-(Δ φ) x)) =
      (4 * Real.pi) • (φ 0 - (∫ x, ρ x • φ x)) := by
  have hK := isCompact_closedBall (0 : Phys) a
  have hi₁ : Integrable (fun x => pointShort ρ x • (-(Δ φ) x)) volume :=
    compactPair_integrable (pointShort_integrable hNewton hρ) hK
      (pointShort_support hNewton hρ) (smoothLaplacian_continuous hφ).neg
  have hi₂ := compactPair_integrable hρ.integrable hK (pointSmear_support hρ) hφ.continuous
  have hcoord (l : ℂ →L[ℝ] ℝ) :
      l (∫ x, pointShort ρ x • (-(Δ φ) x)) =
        l ((4 * Real.pi) • (φ 0 - (∫ x, ρ x • φ x))) := by
    rw [← l.integral_comp_comm hi₁, map_smul, map_sub, ← l.integral_comp_comm hi₂]
    simp only [map_smul, map_neg, smul_eq_mul]
    have hlap (x : Phys) : (Δ (l ∘ φ)) x = l ((Δ φ) x) :=
      (hφ.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt.laplacian_CLM_comp_left
    simp_rw [← hlap]
    exact pointShort_weak_real hNewton hPoisson hρ (l ∘ φ) (l.contDiff.comp hφ)
  exact Complex.ext (hcoord Complex.reCLM) (hcoord Complex.imCLM)

private theorem pointKernel_poisson_coeff (hNewton : NewtonEnclosedMassLaw)
    (hPoisson : NewtonPotentialPoisson) {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (Λ : Lattice) (n : Fin 3 → ℤ) :
    (-Λ.lapSymbol n : ℂ) * ((Λ.vol : ℂ) *
      coeff (fun θ => (greenPeriodize Λ (pointShort ρ) θ : ℂ)) n) =
      (4 * Real.pi : ℂ) * (1 - (Λ.vol : ℂ) *
        coeff (fun θ => (greenPeriodize Λ ρ θ : ℂ)) n) := by
  let χ := UnitAddTorus.mFourier (-n)
  let φ := Λ.lift χ
  have hK := isCompact_closedBall (0 : Phys) a
  have hρ' := greenPeriodize_character Λ hK (pointSmear_support hρ) hρ.integrable n
  have hw := greenPeriodize_character Λ hK (pointShort_support hNewton hρ)
    (pointShort_integrable hNewton hρ) n
  have hφ := Uniqueness.contDiff_lift_mFourier Λ (-n)
  have h := pointShort_weak_complex hNewton hPoisson hρ φ hφ
  have hzero : φ 0 = 1 := by
    simp [φ, χ, Lattice.lift, Matrix.mulVec, dotProduct, UnitAddTorus.mFourier]
  have hde (x : Phys) : -((Δ φ) x) = (-Λ.lapSymbol n : ℝ) • φ x :=
    greenCharacter_laplacian Λ n x
  have he : (∫ x, pointShort ρ x • (-(Δ φ) x)) =
      (-Λ.lapSymbol n : ℂ) * (∫ x, pointShort ρ x • φ x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change pointShort ρ x • (-(Δ φ) x) =
        (-Λ.lapSymbol n : ℂ) * (pointShort ρ x • φ x)
      rw [hde]
      simp only [Complex.real_smul, Complex.ofReal_neg]
      ring
  rw [hw, hρ', ← he]
  simpa only [hzero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private theorem pointShort_periodized_mean (hNewton : NewtonEnclosedMassLaw)
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) (Λ : Lattice) :
    (∫ θ, greenPeriodize Λ (pointShort ρ) θ ∂μcell) = pointShortMass ρ / Λ.vol := by
  have h := greenPeriodize_pairing (E := ℝ) Λ (g := fun _ => 1)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) a)
      (pointShort_support hNewton hρ)) (by
        simpa [Lattice.lift, smul_eq_mul] using (pointShort_integrable hNewton hρ))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (greenVol_pos Λ).le] at h
  apply (eq_div_iff (greenVol_pos Λ).ne').mpr
  simpa [Lattice.lift, smul_eq_mul, mul_comm, pointShortMass] using h

/-- **One-sided Green smearing split.** For a smooth radial compact unit
charge `ρ`, the torus Green function equals the potential of the periodized
smeared charge, plus the periodized point-minus-smear kernel, minus its
physical mean (the common Ewald correction), almost everywhere. -/
theorem green_point_split (hNewton : NewtonEnclosedMassLaw) (hPoisson : NewtonPotentialPoisson)
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    G =ᵐ[μcell] fun θ =>
      greenPhysicalConvolution Λ G (greenPeriodize Λ ρ) θ +
        greenPeriodize Λ (pointShort ρ) θ - pointShortMass ρ / Λ.vol := by
  let ρ' := greenPeriodize Λ ρ
  let W := greenPeriodize Λ (pointShort ρ)
  let U := greenPhysicalConvolution Λ G ρ'
  let m := pointShortMass ρ / Λ.vol
  have hρ' : Integrable ρ' μcell := greenPeriodize_integrable Λ hρ.compact hρ.integrable
  have hW : Integrable W μcell :=
    greenPeriodize_integrable Λ (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Phys) a) (pointShort_support hNewton hρ))
      (pointShort_integrable hNewton hρ)
  have hU : Integrable U μcell := greenPhysicalConvolution_integrable (Λ := Λ) hG.1 hρ'
  have hF : Integrable (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) μcell :=
    ((hU.add hW).sub (integrable_const m)).ofReal
  have hcoeff (n : Fin 3 → ℤ) :
      coeff (fun θ => (G θ : ℂ)) n = coeff (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) n := by
    have hUeq := greenPhysicalConvolution_coeff (Λ := Λ) hG.1 hρ' n
    have hG' := periodicGreen_coeff hG n
    have hsum :
        coeff (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) n =
          coeff (fun θ => (U θ : ℂ)) n + coeff (fun θ => (W θ : ℂ)) n -
            coeff (fun _ => (m : ℂ)) n := by
      let V₁ (θ : Cell) := (U θ : ℂ)
      let V₂ (θ : Cell) := (W θ : ℂ)
      have hVW : Integrable (V₁ + V₂) μcell := hU.ofReal.add hW.ofReal
      have he : (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) = (V₁ + V₂) - fun _ => (m : ℂ) := by
        funext θ
        simp [V₁, V₂]
      rw [he, greenCoeff_sub hVW (integrable_const (m : ℂ))]
      have ha : coeff (V₁ + V₂) n = coeff V₁ n + coeff V₂ n := by
        simp only [coeff, Pi.add_apply, mul_add]
        exact integral_add (greenCoeff_integrand hU.ofReal n) (greenCoeff_integrand hW.ofReal n)
      rw [ha]
    rw [hsum, hUeq, hG']
    by_cases hn : n = 0
    · subst n
      simp only [greenCoeff_zero, integral_complex_ofReal]
      have hm : (∫ θ, W θ ∂μcell) = m := pointShort_periodized_mean hNewton hρ Λ
      rw [hm]
      simp
    · simp only [ite_eq_right hn]
      have hc : coeff (fun _ => (m : ℂ)) n = 0 := by
        have he : coeff (fun _ : Cell => (1 : ℂ)) n = 0 := by
          have he : coeff (UnitAddTorus.mFourier 0) n = 0 := by simp [coeff_mFourier, hn]
          rwa [UnitAddTorus.mFourier_zero] at he
        simpa only [mul_one, he, mul_zero] using greenCoeff_smul (m : ℂ) (fun _ => 1) n
      rw [hc, sub_zero]
      have hweq := pointKernel_poisson_coeff hNewton hPoisson hρ Λ n
      have hV := (greenVol_pos Λ).ne'
      have hlam := neg_ne_zero.mpr (symbol_ne Λ hn)
      have hNe : (Λ.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
      have hLeb : (-Λ.lapSymbol n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      have hden : ((Λ.vol : ℂ) * (-Λ.lapSymbol n : ℂ)) ≠ 0 := mul_ne_zero hNe hLeb
      have hw' :
          coeff (fun θ => (W θ : ℂ)) n =
            (4 * Real.pi : ℂ) * (1 - (Λ.vol : ℂ) * coeff (fun θ => (ρ' θ : ℂ)) n) /
              ((Λ.vol : ℂ) * (-Λ.lapSymbol n : ℂ)) := by
        apply (eq_div_iff hden).mpr
        dsimp only [W, ρ']
        linear_combination hweq
      rw [hw']
      push_cast
      have hden' : (Λ.vol : ℂ) * -(Λ.lapSymbol n : ℂ) ≠ 0 := by
        simpa only [Complex.ofReal_neg] using hden
      field_simp
      ring
  exact (greenFourier_eq_of_coeff hG.1.ofReal hF hcoeff).mono (fun θ h => Complex.ofReal_injective h)

/-- The common Ewald correction of a one-sided smear is nonnegative. -/
theorem pointShortMass_nonneg (hNewton : NewtonEnclosedMassLaw) {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) : 0 ≤ pointShortMass ρ := by
  apply integral_nonneg_of_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Phys)) (0 : Phys))] with x hx
  exact (pointShort_bounds hNewton hρ hx).1


private theorem greenSmear_convolution_radial {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (hσ : GreenSmear b σ) (x y : Phys) (hxy : ‖x‖ = ‖y‖) :
    (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) x = (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) y := by
  obtain ⟨U, hUy⟩ := RealAnalysis.EqualNormIsometry.exists_linearIsometryEquiv_of_norm_eq hxy
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  rw [← RealAnalysis.EqualNormIsometry.integral_comp_linearIsometryEquiv U (fun z => ρ z * σ (y - z))]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change ρ z * σ (x - z) = ρ (U z) * σ (y - U z)
    rw [← hUy, ← map_sub, hρ.radial (U z) z (U.norm_map z),
      hσ.radial (U (x - z)) (x - z) (U.norm_map _)]

/-- The convolution of two smears is a smear supported at the sum of the radii.
It is the charge profile of the direct interaction of two smeared unit charges. -/
theorem greenSmear_convolution_data {a b : ℝ} {ρ σ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (hσ : GreenSmear b σ) :
    GreenSmear (a + b) (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) := by
  have hs : ContDiff ℝ ∞ (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) :=
    hρ.compact.contDiff_convolution_left _ hρ.smooth hσ.integrable.locallyIntegrable
  have hi : Integrable (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] σ) volume :=
    hρ.integrable.integrable_convolution _ hσ.integrable
  refine ⟨by linarith [hρ.radius_pos, hσ.radius_pos], hs, greenSmear_convolution_radial hρ hσ, ?_, ?_, hi, ?_⟩
  · intro x
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    exact integral_nonneg (fun y => mul_nonneg (hρ.nonneg y) (hσ.nonneg (x - y)))
  · intro x hx
    have hm := support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ) hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_add.mp hm
    have hy' := mem_ball_zero_iff.mp (hρ.support_ball hy)
    have hz' := mem_ball_zero_iff.mp (hσ.support_ball hz)
    exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith))
  · rw [integral_convolution _ hρ.integrable hσ.integrable, hρ.mass_one, hσ.mass_one]
    norm_num


/-- Every tile representative of a nonzero torus point is a nonzero physical
point, so a kernel that is nonnegative off the pole periodizes to a
nonnegative function off the torus pole. -/
theorem greenPeriodize_nonneg {Λ : Lattice} {f : Phys → ℝ} (hf : ∀ y : Phys, y ≠ 0 → 0 ≤ f y)
    {θ : Cell} (hθ : θ ≠ 0) : 0 ≤ greenPeriodize Λ f θ := by
  apply tsum_nonneg
  intro j
  apply hf
  intro h
  apply hθ
  let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
  have he : Λ.lift id (greenTileRep Λ j θ) = θ := by
    change (fun i => (toCoord Λ (fromCoord Λ (e θ).val) i : UnitAddCircle)) = θ
    rw [toCoord_fromCoord]
    calc
      _ = e.symm (e θ) := (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ _).symm
      _ = θ := e.symm_apply_apply θ
  rw [← he, h]
  change toCell (Λ.A⁻¹.mulVec 0) = 0
  rw [Matrix.mulVec_zero]
  rfl

end ThermalCrystals
