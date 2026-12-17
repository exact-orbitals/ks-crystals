import ThermalCrystals.Ground.GenericConormalTracePolar
import ThermalCrystals.Ground.TheoremJBSourceColumn
import ThermalCrystals.Ground.LogShellRadialNorm
import ThermalCrystals.Ground.G1PhysicalShellLiftStatements

/-! # Product null sets in log radius and in the lifted chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace ThermalCrystals.Ground
open ColumnEngine

/-- A full-measure condition on the lifted space has a ray on which
it holds for almost every log radius. The ray is chosen after the
exceptional set, including all receiver variables. -/
private theorem g1_log_ray (k : ℕ) {P : PartialWaveSpace k → Prop}
    (h : ∀ᵐ x ∂(volume : Measure (PartialWaveSpace k)), P x) :
    ∃ v : PartialWaveSpace k, ‖v‖ = 1 ∧ ∀ᵐ s : ℝ, P (Real.exp s • v) := by
  let d := 2*k+2
  let E := EuclideanSpace ℝ (Fin (d+1))
  let μ := (volume : Measure E)
  let σ := μ.toSphere
  let e := homeomorphUnitSphereProd E
  have hZ : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  have h1 : ∀ᵐ z : ({0}ᶜ : Set E) ∂(μ.comap ((↑) : ({0}ᶜ : Set E) → E)), P (z : E) := by
    have hp : ∀ᵐ x ∂(Measure.map ((↑) : ({0}ᶜ : Set E) → E) (μ.comap (↑))), P x := by
      rw [map_comap_subtype_coe hZ]
      exact ae_restrict_of_ae h
    exact (MeasurableEmbedding.subtype_coe hZ).ae_map_iff.mp hp
  have mp : MeasurePreserving e (μ.comap (↑)) (σ.prod (Measure.volumeIoiPow d)) := by
    simpa [finrank_euclideanSpace,E,e,σ] using
      μ.measurePreserving_homeomorphUnitSphereProd
  have h2 : ∀ᵐ p ∂(σ.prod (Measure.volumeIoiPow d)), P ((p.2 : ℝ) • (p.1 : E)) := by
    rw [← mp.map_eq,e.measurableEmbedding.ae_map_iff]
    filter_upwards [h1] with z hz
    have hz0 : (z : E) ≠ 0 := z.2
    simp only [e,homeomorphUnitSphereProd_apply_snd_coe,homeomorphUnitSphereProd_apply_fst_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hz0)]
    exact hz
  have : (ae σ).NeBot := ae_neBot.mpr (Measure.toSphere_ne_zero _)
  obtain ⟨v,hv⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  refine ⟨v,mem_sphere_zero_iff_norm.mp v.property,?_⟩
  apply ae_exp_of_ae (P := fun r => P (r • (v : E)))
  rw [← map_comap_subtype_coe measurableSet_Ioi]
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioi).ae_map_iff.mpr
  have hm : Measurable (fun r : Ioi (0:ℝ) => ENNReal.ofReal ((r : ℝ) ^ d)) := by fun_prop
  rw [Measure.volumeIoiPow,ae_withDensity_iff hm] at hv
  filter_upwards [hv] with r hr
  exact hr (by simpa using pow_pos r.2 d)

/-- Pull a joint exceptional set to a single ray. The measurable
superset allows the two Fubini steps even for noncanonical inputs. -/
theorem g1_log_product_ray (k : ℕ) {P : PartialWaveSpace k × Phys → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), P z) :
    ∃ v : PartialWaveSpace k, ‖v‖ = 1 ∧
      ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), P (Real.exp z.1 • v,z.2) := by
  obtain ⟨N,sub,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hn : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k)).prod (volume : Measure Phys), z ∈ Nᶜ := by
    rw [← Measure.volume_eq_prod]
    exact measure_eq_zero_iff_ae_notMem.mp h0
  obtain ⟨v,hv,hv'⟩ := g1_log_ray k
    (P := fun x => ∀ᵐ y : Phys, (x,y) ∈ Nᶜ) (Measure.ae_ae_of_ae_prod hn)
  let f := fun z : ℝ × Phys => (Real.exp z.1 • v,z.2)
  have hf : Measurable f := ((Real.measurable_exp.comp measurable_fst).smul
    measurable_const).prodMk measurable_snd
  refine ⟨v,hv,?_⟩
  rw [Measure.volume_eq_prod]
  have he : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure Phys), f z ∈ Nᶜ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hm.compl.preimage hf)).mpr hv'
  exact he.mono fun z hz => Classical.byContradiction fun hp => hz (sub hp)

/-- An arbitrary joint log-null change pulls back to a joint null
change in the lifted chart. The exceptional set is independent of
the subsequent choice of shell. -/
theorem g1_ae_joint_log_norm (k : ℕ) {P : ℝ × Phys → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (ℝ × Phys)), P z) :
    ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k × Phys)), P (Real.log ‖z.1‖,z.2) := by
  obtain ⟨N,sub,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hn : ∀ᵐ z ∂(volume : Measure ℝ).prod (volume : Measure Phys), z ∈ Nᶜ := by
    rw [← Measure.volume_eq_prod]
    exact measure_eq_zero_iff_ae_notMem.mp h0
  let f := fun z : PartialWaveSpace k × Phys => (Real.log ‖z.1‖,z.2)
  have hf : Measurable f := (Real.measurable_log.comp measurable_fst.norm).prodMk measurable_snd
  rw [Measure.volume_eq_prod]
  have he : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace k)).prod (volume : Measure Phys), f z ∈ Nᶜ := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (hm.compl.preimage hf)).mpr ?_
    refine ae_norm_of_ae (volume : Measure (PartialWaveSpace k))
      (P := fun r => ∀ᵐ y : Phys, (Real.log r,y) ∈ Nᶜ) ?_
    refine ae_pos_of_ae_exp (P := fun r => ∀ᵐ y : Phys, (Real.log r,y) ∈ Nᶜ) ?_
    simpa only [Real.log_exp] using Measure.ae_ae_of_ae_prod hn
  exact he.mono fun z hz => Classical.byContradiction fun hp => hz (sub hp)

end ThermalCrystals.Ground
