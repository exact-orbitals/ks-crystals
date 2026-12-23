module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.Uniqueness.Fourier
public import ThermalCrystals.LowerBoundOfAverages
public import ThermalCrystals.NewtonPoint
public import ThermalCrystals.NewtonShellLaw
public import ThermalCrystals.CoulombHardy
public import Common.EqualNormIsometry
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus
public import ThermalCrystals.FourierCoefficients

/-! Smearing of the periodic Green function. The Coulomb potential minus the potential of a smeared
unit charge is a nonnegative kernel of compact support. Its periodization, minus a constant that
restores mean zero, is the difference between the Green function and the smeared Green function.
Two charges that are both smeared with `η` are the case of one charge smeared with `η * η`. -/

open MeasureTheory Set Metric Filter Complex Topology
open scoped ContDiff Convolution ENNReal Laplacian

@[expose] public noncomputable section

namespace ThermalCrystals

/-- The kernel `1/|x| - (1/|·| * ρ)(x)`. -/
def pointShort (ρ : Phys → ℝ) (x : Phys) : ℝ :=
  greenBareCoulomb x - (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) x

/-- The integral of this kernel over `ℝ³`. -/
def pointShortMass (ρ : Phys → ℝ) : ℝ := ∫ x, pointShort ρ x

theorem pointShort_smeared_smooth {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    ContDiff ℝ ∞ (greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ) :=
  hρ.hasCompactSupport.contDiff_convolution_right _ greenBareCoulomb_locallyIntegrable hρ.smooth

/-- Away from the origin the kernel lies between zero and `1/|x|`. -/
theorem pointShort_bounds {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) {x : Phys} (hx : x ≠ 0) :
    0 ≤ pointShort ρ x ∧ pointShort ρ x ≤ greenBareCoulomb x := by
  have hx' := norm_pos_iff.mpr hx
  have h := (newton_enclosed_mass hρ).1 x hx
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

/-- The kernel vanishes outside the support of `ρ`, by Newton's theorem. -/
theorem pointShort_zero_outside {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) {x : Phys} (hx : a ≤ ‖x‖) :
    pointShort ρ x = 0 := by
  have hxp : 0 < ‖x‖ := hρ.radius_pos.trans_le hx
  rw [pointShort, (newton_enclosed_mass hρ).1 x (norm_pos_iff.mp hxp), greenBareCoulomb]
  have he (y : Phys) :
      ρ y / max ‖x‖ ‖y‖ = ‖x‖⁻¹ * ρ y := by
    by_cases hy : ‖y‖ ≤ ‖x‖
    · rw [max_eq_left hy, div_eq_mul_inv, mul_comm]
    · have hy' : ρ y = 0 := Function.notMem_support.mp (fun hh =>
        hy ((mem_ball_zero_iff.mp (hρ.support_ball hh)).le.trans hx))
      rw [hy', zero_div, mul_zero]
  simp_rw [he]
  rw [integral_const_mul, hρ.mass_one, mul_one, sub_self]

/-- The kernel is integrable over `ℝ³`. -/
theorem pointShort_integrable {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) : Integrable (pointShort ρ) volume := by
  let S : Set Phys := closedBall 0 a
  have hf : Measurable (pointShort ρ) :=
    measurable_norm.inv.sub (pointShort_smeared_smooth hρ).continuous.measurable
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := S) ?_
  · intro x hx
    exact pointShort_zero_outside hρ
      (le_of_lt (lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))))
  · have hI : IntegrableOn greenBareCoulomb S volume :=
      greenBareCoulomb_locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)
    apply hI.mono' hf.aestronglyMeasurable
    have hz : ∀ᵐ x : Phys, x ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hz] with x hx
    obtain ⟨h₀, hh⟩ := pointShort_bounds hρ hx
    simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using hh

theorem pointShort_support {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) : Function.support (pointShort ρ) ⊆ closedBall 0 a := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  by_contra! h
  exact hx (pointShort_zero_outside hρ h.le)

private theorem pointSmear_support {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    Function.support ρ ⊆ closedBall 0 a :=
  hρ.support_ball.trans ball_subset_closedBall

/-- The integral of the kernel is nonnegative. -/
theorem pointShortMass_nonneg {a : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) : 0 ≤ pointShortMass ρ := by
  apply integral_nonneg_of_ae
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Phys)) (0 : Phys))] with x hx
  exact (pointShort_bounds hρ hx).1

def greenTileRep (Λ : Lattice) (j : Fin 3 → ℤ) (θ : Cell) : Phys :=
  fromCoord Λ ((UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ)) θ).val)

theorem greenTileRep_measurable (Λ : Lattice) (j : Fin 3 → ℤ) :
    Measurable (greenTileRep Λ j) :=
  (continuous_fromCoord Λ).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable)

theorem greenTileRep_mem (Λ : Lattice) (j : Fin 3 → ℤ) (θ : Cell) :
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

theorem greenTileRep_measurePreserving (Λ : Lattice) (j : Fin 3 → ℤ) :
    MeasurePreserving (greenTileRep Λ j) (ENNReal.ofReal Λ.vol • μcell)
      (volume.restrict (fromCoord Λ '' cellCube j)) := by
  refine ⟨greenTileRep_measurable Λ j, ?_⟩
  rw [← map_liftId_restrict_cellImage Λ j, Measure.map_map (greenTileRep_measurable Λ j)
    (measurable_liftId Λ)]
  rw [Measure.map_congr (show greenTileRep Λ j ∘ Λ.lift id =ᵐ[_] id by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Phys)) (measurableSet_cellImage Λ j)]
      with y hy
    exact greenTileRep_lift Λ j hy), Measure.map_id]

/-- The periodization of a function on `ℝ³`: the sum over its lattice translates, as a function on
the cell. -/
def greenPeriodize (Λ : Lattice) (f : Phys → ℝ) (θ : Cell) : ℝ :=
  ∑' j : Fin 3 → ℤ, f (greenTileRep Λ j θ)

theorem greenPeriodize_finset (Λ : Lattice) {f : Phys → ℝ}
    (hf : HasCompactSupport f) :
    ∃ K : Finset (Fin 3 → ℤ), Function.support f ⊆ ⋃ j ∈ K, fromCoord Λ '' cellCube j ∧
      ∀ θ, greenPeriodize Λ f θ = ∑ j ∈ K, f (greenTileRep Λ j θ) := by
  classical
  obtain ⟨K, hK⟩ := Uniqueness.compact_subset_cells Λ hf
  refine ⟨K, subset_closure.trans hK, fun θ => tsum_eq_sum (fun j hj => ?_)⟩
  by_contra h
  have hy := greenTileRep_mem Λ j θ
  obtain ⟨k, hk, hxy⟩ := mem_iUnion₂.mp (hK (subset_closure h))
  exact (pairwiseDisjoint_cellImage Λ (show j ≠ k by
    intro e; exact hj (e ▸ hk))).le_bot ⟨hy, hxy⟩

/-- The integral over the cell of a periodization times `g` is the integral over `ℝ³` of the
function times the lift of `g`. -/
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

/-- The convolution on the cell with respect to volume. -/
def greenConvolution (Λ : Lattice) (G ρ : Cell → ℝ) (θ : Cell) : ℝ :=
  ∫ ζ, G (θ - ζ) * ρ ζ ∂(ENNReal.ofReal Λ.vol • μcell)

/-- An integrable function with support in a compact set times a continuous function is integrable.
-/
theorem integrable_smul_of_support_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem greenPeriodize_integrable (Λ : Lattice) {f : Phys → ℝ}
    (hfc : HasCompactSupport f) (hfi : Integrable f volume) :
    Integrable (greenPeriodize Λ f) μcell := by
  obtain ⟨K, _, hs⟩ := greenPeriodize_finset Λ hfc
  apply (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos Λ))
    ENNReal.ofReal_ne_top).mp
  change Integrable (fun θ => greenPeriodize Λ f θ) _
  simp_rw [hs]
  exact integrable_finsetSum _ (fun j _ =>
    (greenTileRep_measurePreserving Λ j).integrable_comp_of_integrable hfi.integrableOn)

private theorem greenCoeff_integrand {f : Cell → ℂ} (hf : Integrable f μcell) (n : Fin 3 → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier (-n) x * f x) μcell :=
  hf.bdd_mul (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
    (ae_of_all _ (UnitAddTorus.mFourier (-n)).norm_coe_le_norm)

private theorem greenCoeff_sub {f g : Cell → ℂ} (hf : Integrable f μcell) (hg : Integrable g μcell)
    (n : Fin 3 → ℤ) : coeff (f - g) n = coeff f n - coeff g n := by
  simp only [coeff, Pi.sub_apply, mul_sub]
  exact integral_sub (greenCoeff_integrand hf n) (greenCoeff_integrand hg n)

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
        change _ = coeff (fun θ => ((-Λ.lapSymbol n : ℝ) : ℂ) * φ θ) m
        rw [coeff_const_mul]
        change _ = ((-Λ.lapSymbol n : ℝ) : ℂ) * coeff (UnitAddTorus.mFourier (-n)) m
        rw [coeff_mFourier]
        by_cases hm : m = -n
        · subst m
          simp [lapSymbol_neg]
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
    (HasCompactSupport.of_support_subset_isCompact hK hs) (integrable_smul_of_support_subset hi hK hs hχ)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le] at hh
  simp only [Complex.real_smul] at hh
  simpa only [coeff, χ, Complex.real_smul, mul_comm (greenPeriodize Λ f _ : ℂ)] using hh

private theorem greenConvolution_integrable {Λ : Lattice} {G ρ : Cell → ℝ}
    (hG : Integrable G μcell) (hρ : Integrable ρ μcell) :
    Integrable (greenConvolution Λ G ρ) μcell := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  change Integrable (fun x => greenConvolution Λ G ρ x) μcell
  simpa only [greenConvolution, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,
    smul_eq_mul, convolution_mul_swap] using
    (hG.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hρ).const_mul Λ.vol

private theorem greenConvolution_coeff {Λ : Lattice} {G ρ : Cell → ℝ}
    (hG : Integrable G μcell) (hρ : Integrable ρ μcell) (n : Fin 3 → ℤ) :
    coeff (fun θ => (greenConvolution Λ G ρ θ : ℂ)) n =
      (Λ.vol : ℂ) * coeff (fun θ => (G θ : ℂ)) n * coeff (fun θ => (ρ θ : ℂ)) n := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let χ := UnitAddTorus.mFourier (-n)
  let P (x : Cell) := χ x * (G x : ℂ)
  let Q (x : Cell) := χ x * (ρ x : ℂ)
  have hP : Integrable P μcell := greenCoeff_integrand hG.ofReal n
  have hQ : Integrable Q μcell := greenCoeff_integrand hρ.ofReal n
  have hp (x : Cell) : χ x * (greenConvolution Λ G ρ x : ℂ) =
      (Λ.vol : ℂ) * (P ⋆[ContinuousLinearMap.mul ℂ ℂ, μcell] Q) x := by
    rw [greenConvolution, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le]
    simp only [smul_eq_mul, Complex.ofReal_mul, ← integral_complex_ofReal]
    rw [convolution_mul_swap, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      have hh := mFourier_add (-n) (x - y) y
      rw [sub_add_cancel] at hh
      dsimp [P, Q, χ]
      rw [hh]
      ring
  change (∫ x, χ x * (greenConvolution Λ G ρ x : ℂ) ∂μcell) = _
  simp_rw [hp]
  rw [integral_const_mul, integral_convolution _ hP hQ, ContinuousLinearMap.mul_apply']
  simp only [P, Q, χ, coeff]
  ring

set_option maxHeartbeats 1000000 in
theorem pointShort_weak_real
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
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
      · rw [Function.notMem_support.mp (fun h => hx (pointShort_support hρ h)), zero_mul, zero_mul]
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
  have hp := newton_point_poisson hψs hψc
  have hd := newton_potential_poisson hρ.smooth hρ.hasCompactSupport hψs hψc
  change (∫ x, greenBareCoulomb x * P x) = (4 * Real.pi) * ψ 0 at hp
  change (∫ x, u x * P x) = (4 * Real.pi) * (∫ x, ρ x * ψ x) at hd
  rw [h₁, he, hp, hd, h₂, hψ₀]
  ring

private theorem pointShort_weak_complex
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (φ : Phys → ℂ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, pointShort ρ x • (-(Δ φ) x)) =
      (4 * Real.pi) • (φ 0 - (∫ x, ρ x • φ x)) := by
  have hK := isCompact_closedBall (0 : Phys) a
  have hi₁ : Integrable (fun x => pointShort ρ x • (-(Δ φ) x)) volume :=
    integrable_smul_of_support_subset (pointShort_integrable hρ) hK
      (pointShort_support hρ) (smoothLaplacian_continuous hφ).neg
  have hi₂ := integrable_smul_of_support_subset hρ.integrable hK (pointSmear_support hρ) hφ.continuous
  have hcoord (l : ℂ →L[ℝ] ℝ) :
      l (∫ x, pointShort ρ x • (-(Δ φ) x)) =
        l ((4 * Real.pi) • (φ 0 - (∫ x, ρ x • φ x))) := by
    rw [← l.integral_comp_comm hi₁, map_smul, map_sub, ← l.integral_comp_comm hi₂]
    simp only [map_smul, map_neg, smul_eq_mul]
    have hlap (x : Phys) : (Δ (l ∘ φ)) x = l ((Δ φ) x) :=
      (hφ.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt.laplacian_CLM_comp_left
    simp_rw [← hlap]
    exact pointShort_weak_real hρ (l ∘ φ) (l.contDiff.comp hφ)
  exact Complex.ext (hcoord Complex.reCLM) (hcoord Complex.imCLM)

private theorem pointKernel_poisson_coeff
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (Λ : Lattice) (n : Fin 3 → ℤ) :
    ((-Λ.lapSymbol n : ℝ) : ℂ) * ((Λ.vol : ℂ) *
      coeff (fun θ => (greenPeriodize Λ (pointShort ρ) θ : ℂ)) n) =
      (4 * Real.pi : ℂ) * (1 - (Λ.vol : ℂ) *
        coeff (fun θ => (greenPeriodize Λ ρ θ : ℂ)) n) := by
  let χ := UnitAddTorus.mFourier (-n)
  let φ := Λ.lift χ
  have hK := isCompact_closedBall (0 : Phys) a
  have hρ' := greenPeriodize_character Λ hK (pointSmear_support hρ) hρ.integrable n
  have hw := greenPeriodize_character Λ hK (pointShort_support hρ)
    (pointShort_integrable hρ) n
  have hφ := Uniqueness.contDiff_lift_mFourier Λ (-n)
  have h := pointShort_weak_complex hρ φ hφ
  have hzero : φ 0 = 1 := by
    simp [φ, χ, Lattice.lift, Matrix.mulVec, dotProduct, UnitAddTorus.mFourier]
  have hde (x : Phys) : -((Δ φ) x) = (-Λ.lapSymbol n : ℝ) • φ x :=
    greenCharacter_laplacian Λ n x
  have he : (∫ x, pointShort ρ x • (-(Δ φ) x)) =
      ((-Λ.lapSymbol n : ℝ) : ℂ) * (∫ x, pointShort ρ x • φ x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change pointShort ρ x • (-(Δ φ) x) =
        ((-Λ.lapSymbol n : ℝ) : ℂ) * (pointShort ρ x • φ x)
      rw [hde]
      simp only [Complex.real_smul, Complex.ofReal_neg]
      ring
  rw [hw, hρ', ← he]
  simpa only [hzero, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private theorem pointShort_periodized_mean
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) (Λ : Lattice) :
    (∫ θ, greenPeriodize Λ (pointShort ρ) θ ∂μcell) = pointShortMass ρ / Λ.vol := by
  have h := greenPeriodize_pairing (E := ℝ) Λ (g := fun _ => 1)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Phys) a)
      (pointShort_support hρ)) (by
        simpa [Lattice.lift, smul_eq_mul] using (pointShort_integrable hρ))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le] at h
  apply (eq_div_iff (vol_pos Λ).ne').mpr
  simpa [Lattice.lift, smul_eq_mul, mul_comm, pointShortMass] using h

/-- The periodic Green function is its convolution with the periodized `ρ`, plus the periodized
kernel, minus the mean of that kernel. -/
theorem green_point_split
    {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    G =ᵐ[μcell] fun θ =>
      greenConvolution Λ G (greenPeriodize Λ ρ) θ +
        greenPeriodize Λ (pointShort ρ) θ - pointShortMass ρ / Λ.vol := by
  let ρ' := greenPeriodize Λ ρ
  let W := greenPeriodize Λ (pointShort ρ)
  let U := greenConvolution Λ G ρ'
  let m := pointShortMass ρ / Λ.vol
  have hρ' : Integrable ρ' μcell := greenPeriodize_integrable Λ hρ.hasCompactSupport hρ.integrable
  have hW : Integrable W μcell :=
    greenPeriodize_integrable Λ (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Phys) a) (pointShort_support hρ))
      (pointShort_integrable hρ)
  have hU : Integrable U μcell := greenConvolution_integrable (Λ := Λ) hG.1 hρ'
  have hF : Integrable (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) μcell :=
    ((hU.add hW).sub (integrable_const m)).ofReal
  have hcoeff (n : Fin 3 → ℤ) :
      coeff (fun θ => (G θ : ℂ)) n = coeff (fun θ => ((U θ + W θ - m : ℝ) : ℂ)) n := by
    have hUeq := greenConvolution_coeff (Λ := Λ) hG.1 hρ' n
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
      simp only [coeff_zero_eq_integral, integral_complex_ofReal]
      have hm : (∫ θ, W θ ∂μcell) = m := pointShort_periodized_mean hρ Λ
      rw [hm]
      simp
    · simp only [ite_eq_right hn]
      have hc : coeff (fun _ => (m : ℂ)) n = 0 := by
        have he : coeff (fun _ : Cell => (1 : ℂ)) n = 0 := by
          have he : coeff (UnitAddTorus.mFourier 0) n = 0 := by simp [coeff_mFourier, hn]
          rwa [UnitAddTorus.mFourier_zero] at he
        simpa only [mul_one, he, mul_zero] using coeff_const_mul (m : ℂ) (fun _ => 1) n
      rw [hc, sub_zero]
      have hweq := pointKernel_poisson_coeff hρ Λ n
      have hV := (vol_pos Λ).ne'
      have hlam := neg_ne_zero.mpr (lapSymbol_ne_zero Λ hn)
      have hNe : (Λ.vol : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
      have hLeb : ((-Λ.lapSymbol n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      have hden : ((Λ.vol : ℂ) * ((-Λ.lapSymbol n : ℝ) : ℂ)) ≠ 0 := mul_ne_zero hNe hLeb
      have hw' :
          coeff (fun θ => (W θ : ℂ)) n =
            (4 * Real.pi : ℂ) * (1 - (Λ.vol : ℂ) * coeff (fun θ => (ρ' θ : ℂ)) n) /
              ((Λ.vol : ℂ) * ((-Λ.lapSymbol n : ℝ) : ℂ)) := by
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

/-- A function that is nonnegative away from the origin has a periodization that is nonnegative
away from the pole. -/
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

/-! ### Two smeared charges -/

/-- For two charges smeared with `η` the kernel is that of one charge smeared with `η * η`. -/
theorem shortKernel_eq_pointShort (η : Phys → ℝ) : shortKernel η = pointShort (greenDoubleSmear η) := rfl

/-- Away from the origin the kernel lies between zero and `1/|x|`. -/
theorem shortKernel_bounds {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {x : Phys} (hx : x ≠ 0) :
    0 ≤ shortKernel η x ∧ shortKernel η x ≤ greenBareCoulomb x :=
  pointShort_bounds (greenDoubleSmear_data hη) hx

/-- The kernel vanishes for `|x| ≥ 2a`. -/
theorem shortKernel_zero_outside {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {x : Phys} (hx : 2 * a ≤ ‖x‖) :
    shortKernel η x = 0 :=
  pointShort_zero_outside (greenDoubleSmear_data hη) hx

/-- The kernel is integrable over `ℝ³`. -/
theorem shortKernel_integrable {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) : Integrable (shortKernel η) volume :=
  pointShort_integrable (greenDoubleSmear_data hη)

/-- The radial derivative of the kernel is `-(1 - m(r)) / r²`, where `m(r)` is the mass of `η * η`
in the ball of radius `r`. -/
theorem shortKernel_derivative {a : ℝ} {η : Phys → ℝ}
    (hη : GreenSmear a η) {e : Phys} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => shortKernel η (t • e))
      (-(1 - greenEnclosedMass (greenDoubleSmear η) r) / r ^ 2) r := by
  have hv : HasDerivAt (fun t : ℝ => greenBareCoulomb (t • e)) (-(r ^ 2)⁻¹) r := by
    apply (hasDerivAt_inv hr.ne').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    change 0 < t at ht
    simp [greenBareCoulomb, norm_smul, he, Real.norm_eq_abs, abs_of_pos ht]
  convert hv.sub ((newton_enclosed_mass (greenDoubleSmear_data hη)).2 e he r hr) using 1
  · rfl
  · simp only [div_eq_mul_inv]
    ring

/-- The periodic Green function is its convolution with the periodized `η * η`, plus the
periodized short-range kernel, minus the mean of that kernel. -/
theorem green_smear_split
    {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η)
    {Λ : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen Λ G) :
    G =ᵐ[μcell] fun θ =>
      greenConvolution Λ G (greenPeriodize Λ (greenDoubleSmear η)) θ +
        greenPeriodize Λ (shortKernel η) θ - shortKernelMass η / Λ.vol :=
  green_point_split (greenDoubleSmear_data hη) hG

/-- The short-range kernel is strictly positive near the origin. -/
theorem shortKernel_positive_near_origin {a : ℝ} {η : Phys → ℝ} (hη : GreenSmear a η) :
    ∃ r > 0, ∀ x : Phys, 0 < ‖x‖ → ‖x‖ < r → 0 < shortKernel η x := by
  let u := greenBareCoulomb ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] greenDoubleSmear η
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Phys) 1).exists_bound_of_continuousOn
    (pointShort_smeared_smooth (greenDoubleSmear_data hη)).continuous.continuousOn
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

end ThermalCrystals
