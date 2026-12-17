import ThermalCrystals.KatoLp

/-!
# Local readouts and the primitive-cell floor

A local readout pairs a rescaled probability kernel with the physical periodic lift of the
cell density. The measure in a lift is Lebesgue volume. Its pushforward from one lattice tile
is `ENNReal.ofReal L.vol • μcell`, the physical measure of the primitive cell.
-/

open MeasureTheory Metric Set Filter Function
open scoped ContDiff ENNReal Topology

noncomputable section

namespace ThermalCrystals

/-- The physical volume on any one lattice tile pushes forward to the physical cell measure. -/
theorem map_liftId_restrict_cellImage (L : Lattice) (j : Fin 3 → ℤ) :
    Measure.map (L.lift (id : Cell → Cell))
        (volume.restrict (fromCoord L '' cellCube j)) = ENNReal.ofReal L.vol • μcell := by
  ext s hs
  have hmeas := measurable_liftId L
  rw [Measure.map_apply hmeas hs, smul_apply]
  have h := setLIntegral_lift_cellImage L j (measurable_one.indicator hs)
  have hp : ∀ x : Phys, s.indicator (1 : Cell → ℝ≥0∞) (L.lift id x) =
      (L.lift id ⁻¹' s).indicator (1 : Phys → ℝ≥0∞) x := fun _ => rfl
  simpa only [hp, lintegral_indicator_one (hs.preimage hmeas), lintegral_indicator_one hs,
    Lattice.vol, smul_eq_mul] using h

/-- Cell integrability with the physical measure implies local physical integrability of the
periodic lift, including across tile boundaries. -/
theorem locallyIntegrable_lift_of_cell (L : Lattice) {ρ : Cell → ℝ}
    (hρ : Integrable ρ (ENNReal.ofReal L.vol • μcell)) : LocallyIntegrable (L.lift ρ) volume := by
  have hv : ENNReal.ofReal L.vol ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr L.det_ne_zero)
  have hρ' : Integrable ρ μcell := (integrable_smul_measure hv ENNReal.ofReal_ne_top).mp hρ
  let f := hρ'.aestronglyMeasurable.mk ρ
  have hf : Measurable f := hρ'.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfe : ρ =ᵐ[μcell] f := hρ'.aestronglyMeasurable.ae_eq_mk
  have hfint : Integrable f μcell := hρ'.congr hfe
  have hlift : Measurable (L.lift f) := hf.comp (measurable_liftId L)
  apply LocallyIntegrable.congr _ (ae_lift_eq_of_ae L hfe).symm
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, hlift.aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (setLIntegral_lift_ball_le L le_rfl hf.eNorm)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfint.hasFiniteIntegral

/-- A unit-scale radial smooth probability kernel supported in the open unit ball. -/
structure FloorMollifier (η : Phys → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  radial : ∀ u v, ‖u‖ = ‖v‖ → η u = η v
  nonneg : ∀ u, 0 ≤ η u
  support_unit : support η ⊆ ball 0 1
  integrable : Integrable η volume
  mass_one : (∫ u, η u) = 1

/-- Three-dimensional physical rescaling of the profile. For `r > 0` it preserves unit mass. -/
def floorMollifierAt (η : Phys → ℝ) (r : ℝ) (u : Phys) : ℝ :=
  (r ^ 3)⁻¹ * η (r⁻¹ • u)

namespace FloorMollifier

variable {η : Phys → ℝ} (hη : FloorMollifier η)

include hη

lemma continuousAtScale (r : ℝ) : Continuous (floorMollifierAt η r) := by
  have hscale : Continuous (fun u : Phys => r⁻¹ • u) := by
    change Continuous ((r⁻¹ : ℝ) • (id : Phys → Phys))
    exact continuous_id.const_smul _
  exact continuous_const.mul (hη.smooth.continuous.comp hscale)

lemma nonnegAtScale {r : ℝ} (hr : 0 < r) (u : Phys) : 0 ≤ floorMollifierAt η r u :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hη.nonneg (r⁻¹ • u))

lemma supportAtScale {r : ℝ} (hr : 0 < r) (x : Phys) :
    support (fun y => floorMollifierAt η r (x - y)) ⊆ ball x r := by
  intro y hy
  have hs : r⁻¹ • (x - y) ∈ support η := by
    contrapose hy
    simp [floorMollifierAt, notMem_support.mp hy]
  have h := hη.support_unit hs
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_eq_div, div_lt_iff₀ hr, one_mul] at h
  simpa only [mem_ball, dist_eq_norm', norm_sub_rev] using h

lemma massAtScale {r : ℝ} (hr : 0 < r) (x : Phys) :
    (∫ y, floorMollifierAt η r (x - y)) = 1 := by
  rw [integral_sub_left_eq_self (floorMollifierAt η r) volume x]
  simp only [floorMollifierAt, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume η hr.le,
    finrank_euclideanSpace_fin, hη.mass_one, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ hr.ne')

/-- A bounded profile, rescaled in physical dimension three, is bounded by a fixed constant
    divided by the volume of its supporting ball. -/
private lemma exists_average_bound : ∃ K : ℝ, ∀ r > (0 : ℝ), ∀ x y : Phys,
    |floorMollifierAt η r (x - y)| ≤ K / volume.real (closedBall x r) := by
  have hc : HasCompactSupport η :=
    (isCompact_closedBall (0 : Phys) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (hη.support_unit.trans ball_subset_closedBall) isClosed_closedBall)
  obtain ⟨B, hB⟩ := hη.smooth.continuous.bounded_above_of_compact_support hc
  refine ⟨B * volume.real (closedBall (0 : Phys) 1), fun r hr x y => ?_⟩
  rw [Measure.addHaar_real_closedBall' volume x hr.le,
    finrank_euclideanSpace_fin]
  have hv : 0 < volume.real (closedBall (0 : Phys) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [show B * volume.real (closedBall (0 : Phys) 1) /
      (r ^ 3 * volume.real (closedBall (0 : Phys) 1)) = (r ^ 3)⁻¹ * B by
        field_simp]
  rw [floorMollifierAt, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hB (r⁻¹ • (x - y)))
    (inv_nonneg.mpr (pow_nonneg hr.le _))

/-- Physical readouts are genuine integrals for every positive radius. -/
lemma integrable_readout {f : Phys → ℝ} (hf : LocallyIntegrable f volume)
    {r : ℝ} (hr : 0 < r) (x : Phys) :
    Integrable (fun y => floorMollifierAt η r (x - y) * f y) volume := by
  rw [← integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_left _ _).trans (hη.supportAtScale hr x))]
  obtain ⟨K, hK⟩ := hη.exists_average_bound
  have hint := (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  refine hint.bdd_mul (c := K / volume.real (closedBall x r))
    ((hη.continuousAtScale r).comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hK r hr x y

/-- Lebesgue differentiation transfers to every fixed smooth compactly supported profile,
    using only the rescaled support, the mass and the bound by inverse ball volume. -/
theorem ae_tendsto_readout {f : Phys → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ => ∫ y, floorMollifierAt η r (x - y) * f y)
      (𝓝[>] 0) (𝓝 (f x)) := by
  obtain ⟨K, hK⟩ := hη.exists_average_bound
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure Phys)).ae_tendsto_average_norm_sub hf]
    with x hx
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  simp only [← smul_eq_mul]
  apply tendsto_integral_smul_of_tendsto_average_norm_sub K
    (hx.comp (Besicovitch.tendsto_filterAt volume x))
  · exact Eventually.of_forall fun r => hf.integrableOn_isCompact (isCompact_closedBall x r)
  · exact tendsto_const_nhds.congr' (hpos.mono fun r hr => (hη.massAtScale hr x).symm)
  · exact hpos.mono fun r hr => (hη.supportAtScale hr x).trans ball_subset_closedBall
  · exact hpos.mono fun r hr => hK r hr x

end FloorMollifier

/-- One tile of physical centers suffices to give the essential floor on the torus. -/
private theorem ae_floor_of_mollified_floor_on_tile (L : Lattice) {ρ : Cell → ℝ} {η : Phys → ℝ}
    (hρ : Integrable ρ (ENNReal.ofReal L.vol • μcell)) (hη : FloorMollifier η)
    (j : Fin 3 → ℤ) {m r₀ : ℝ} (hr₀ : 0 < r₀)
    (hread : ∀ x ∈ fromCoord L '' cellCube j, ∀ r ∈ Ioo 0 r₀,
      m ≤ ∫ y, floorMollifierAt η r (x - y) * L.lift ρ y) :
    ∀ᵐ θ ∂(ENNReal.ofReal L.vol • μcell), m ≤ ρ θ := by
  have htile := measurableSet_cellImage L j
  have hlift : ∀ᵐ x ∂volume.restrict (fromCoord L '' cellCube j), m ≤ L.lift ρ x := by
    filter_upwards [ae_restrict_of_ae (hη.ae_tendsto_readout (locallyIntegrable_lift_of_cell L hρ)),
      ae_restrict_mem htile] with x hx hxtile
    have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 r₀ := Ioo_mem_nhdsGT hr₀
    exact ge_of_tendsto hx (hsmall.mono fun r hr => hread x hxtile r hr)
  let f := hρ.aestronglyMeasurable.mk ρ
  have hfe : ρ =ᵐ[ENNReal.ofReal L.vol • μcell] f := hρ.aestronglyMeasurable.ae_eq_mk
  have hv : ENNReal.ofReal L.vol ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr L.det_ne_zero)
  have hfe' : ρ =ᵐ[μcell] f := Measure.ae_ennreal_smul_measure_iff hv |>.mp hfe
  have hflift : ∀ᵐ x ∂volume.restrict (fromCoord L '' cellCube j), m ≤ L.lift f x := by
    filter_upwards [hlift, ae_restrict_of_ae (ae_lift_eq_of_ae L hfe')] with x hx he
    rwa [← he]
  have hfmeas := hρ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_floor : ∀ᵐ θ ∂(ENNReal.ofReal L.vol • μcell), m ≤ f θ := by
    rw [← map_liftId_restrict_cellImage L j,
      ae_map_iff (measurable_liftId L).aemeasurable (measurableSet_le measurable_const hfmeas)]
    exact hflift
  filter_upwards [hf_floor, hfe] with θ hθ he
  rwa [he]

/-- A uniform floor on all sufficiently small physical readouts gives an essential floor for the
primitive-cell density, with physical measure `L.vol • μcell`. -/
theorem ae_floor_of_mollified_floor (L : Lattice) {ρ : Cell → ℝ} {η : Phys → ℝ}
    (hρ : Integrable ρ (ENNReal.ofReal L.vol • μcell)) (hη : FloorMollifier η)
    {m r₀ : ℝ} (hr₀ : 0 < r₀)
    (hread : ∀ x : Phys, ∀ r ∈ Ioo 0 r₀,
      m ≤ ∫ y, floorMollifierAt η r (x - y) * L.lift ρ y) :
    ∀ᵐ θ ∂(ENNReal.ofReal L.vol • μcell), m ≤ ρ θ :=
  ae_floor_of_mollified_floor_on_tile L hρ hη 0 hr₀ (fun x _ => hread x)

/-- A continuous representative with the essential floor has the same floor at every center. -/
theorem floor_of_continuous_of_ae (L : Lattice) {ρ : Cell → ℝ} {m : ℝ}
    (hρ : Continuous ρ) (hfloor : ∀ᵐ θ ∂(ENNReal.ofReal L.vol • μcell), m ≤ ρ θ) :
    ∀ θ, m ≤ ρ θ := by
  have : μcell.IsOpenPosMeasure := by unfold μcell; infer_instance
  have hv : ENNReal.ofReal L.vol ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr L.det_ne_zero)
  have hd := μcell.dense_of_ae (Measure.ae_ennreal_smul_measure_iff hv |>.mp hfloor)
  have hclosed : IsClosed {θ | m ≤ ρ θ} := isClosed_le continuous_const hρ
  intro θ
  have hmem : θ ∈ closure {θ | m ≤ ρ θ} := hd.closure_eq ▸ mem_univ θ
  rw [hclosed.closure_eq] at hmem
  exact hmem

end ThermalCrystals
