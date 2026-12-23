module

public import ThermalCrystals.KatoLp
public import ThermalCrystals.RadialSmear

/-!
# A lower bound for averages gives a lower bound for the density

If the averages of a periodic density over small balls, with a smooth weight, are at least `m` for
all centres, then the density is at least `m` almost everywhere, by Lebesgue differentiation.
-/

open MeasureTheory Metric Set Filter Function
open scoped ContDiff ENNReal Topology

@[expose] public noncomputable section

namespace ThermalCrystals

/-- The projection maps the volume measure on one translate of the primitive parallelepiped to the
volume measure of the cell. -/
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

/-- The periodic lift of an integrable function on the cell is locally integrable. -/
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

namespace GreenSmear

variable {η : Phys → ℝ} (hη : GreenSmear 1 η)

include hη

lemma continuousAtScale (r : ℝ) : Continuous (dilatedProfile η r) := by
  have hscale : Continuous (fun u : Phys => r⁻¹ • u) := by
    change Continuous ((r⁻¹ : ℝ) • (id : Phys → Phys))
    exact continuous_id.const_smul _
  exact continuous_const.mul (hη.smooth.continuous.comp hscale)

lemma supportAtScale {r : ℝ} (hr : 0 < r) (x : Phys) :
    support (fun y => dilatedProfile η r (x - y)) ⊆ ball x r := fun y hy => by
  have h := (hη.dilate hr).support_ball (show x - y ∈ support _ from hy)
  rwa [mul_one, mem_ball_zero_iff, ← mem_ball_iff_norm'] at h

lemma massAtScale {r : ℝ} (hr : 0 < r) (x : Phys) :
    (∫ y, dilatedProfile η r (x - y)) = 1 := by
  rw [integral_sub_left_eq_self (dilatedProfile η r) volume x]
  exact (hη.dilate hr).mass_one

/-- The rescaled density is at most a constant divided by the volume of the ball of radius `r`. -/
private lemma exists_average_bound : ∃ K : ℝ, ∀ r > (0 : ℝ), ∀ x y : Phys,
    |dilatedProfile η r (x - y)| ≤ K / volume.real (closedBall x r) := by
  obtain ⟨B, hB⟩ := hη.smooth.continuous.bounded_above_of_compact_support hη.hasCompactSupport
  refine ⟨B * volume.real (closedBall (0 : Phys) 1), fun r hr x y => ?_⟩
  rw [Measure.addHaar_real_closedBall' volume x hr.le,
    finrank_euclideanSpace_fin]
  have hv : 0 < volume.real (closedBall (0 : Phys) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [show B * volume.real (closedBall (0 : Phys) 1) /
      (r ^ 3 * volume.real (closedBall (0 : Phys) 1)) = (r ^ 3)⁻¹ * B by
        field_simp]
  rw [dilatedProfile, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hB (r⁻¹ • (x - y)))
    (inv_nonneg.mpr (pow_nonneg hr.le _))

/-- The averages of a locally integrable function with the rescaled density converge to the
function almost everywhere as `r` tends to zero. -/
theorem ae_tendsto_average {f : Phys → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, Tendsto (fun r : ℝ => ∫ y, dilatedProfile η r (x - y) * f y)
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

end GreenSmear

/-- If the averages at all centres in one translate of the parallelepiped are at least `m` for
small radii, the density is at least `m` almost everywhere. -/
private theorem ae_floor_of_mollified_floor_on_tile (L : Lattice) {ρ : Cell → ℝ} {η : Phys → ℝ}
    (hρ : Integrable ρ (ENNReal.ofReal L.vol • μcell)) (hη : GreenSmear 1 η)
    (j : Fin 3 → ℤ) {m r₀ : ℝ} (hr₀ : 0 < r₀)
    (hread : ∀ x ∈ fromCoord L '' cellCube j, ∀ r ∈ Ioo 0 r₀,
      m ≤ ∫ y, dilatedProfile η r (x - y) * L.lift ρ y) :
    ∀ᵐ θ ∂(ENNReal.ofReal L.vol • μcell), m ≤ ρ θ := by
  have htile := measurableSet_cellImage L j
  have hlift : ∀ᵐ x ∂volume.restrict (fromCoord L '' cellCube j), m ≤ L.lift ρ x := by
    filter_upwards [ae_restrict_of_ae (hη.ae_tendsto_average (locallyIntegrable_lift_of_cell L hρ)),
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

/-- If the averages at all centres are at least `m` for small radii, the density is at least `m`
almost everywhere. -/
theorem ae_floor_of_mollified_floor (L : Lattice) {ρ : Cell → ℝ} {η : Phys → ℝ}
    (hρ : Integrable ρ (ENNReal.ofReal L.vol • μcell)) (hη : GreenSmear 1 η)
    {m r₀ : ℝ} (hr₀ : 0 < r₀)
    (hread : ∀ x : Phys, ∀ r ∈ Ioo 0 r₀,
      m ≤ ∫ y, dilatedProfile η r (x - y) * L.lift ρ y) :
    ∀ᵐ θ ∂(ENNReal.ofReal L.vol • μcell), m ≤ ρ θ :=
  ae_floor_of_mollified_floor_on_tile L hρ hη 0 hr₀ (fun x _ => hread x)

/-- A continuous function that is at least `m` almost everywhere is at least `m` everywhere. -/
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
