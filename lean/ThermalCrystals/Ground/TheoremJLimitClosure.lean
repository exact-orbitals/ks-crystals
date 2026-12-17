import ThermalCrystals.Ground.TheoremJProducer

/-!
# Theorem J: closure of the weak equation under limits

Generic step of (E3) for the identification input (I): the weak Poisson equation on an open
chart set passes to almost-everywhere limits of the solution and the source, under local
domination.

* `theoremJ_tendsto_setIntegral_smul`: for a continuous compactly supported weight `χ` with
  `tsupport χ ⊆ Ω`, `∫_Ω χ v_n → ∫_Ω χ v` when `v_n → v` a.e. on `Ω` and `‖v_n‖ ≤ G`,
  `G ∈ L¹_loc(Ω)`.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-- Dominated convergence against a continuous compactly supported weight inside `Ω`. -/
theorem theoremJ_tendsto_setIntegral_smul {Ω : Set (Chart d)} (hΩ : MeasurableSet Ω)
    {χ : Chart d → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ) (hts : tsupport χ ⊆ Ω)
    {v : Chart d → ℂ} {vn : ℕ → Chart d → ℂ} {G : Chart d → ℝ}
    (hvm : ∀ n, AEStronglyMeasurable (vn n) (volume.restrict Ω)) (hG : LocallyIntegrableOn G Ω)
    (hb : ∀ n, ∀ᵐ z ∂(volume.restrict Ω), ‖vn n z‖ ≤ G z)
    (hv : ∀ᵐ z ∂(volume.restrict Ω), Tendsto (fun n => vn n z) atTop (𝓝 (v z))) :
    Tendsto (fun n => ∫ z in Ω, χ z • vn n z) atTop (𝓝 (∫ z in Ω, χ z • v z)) := by
  obtain ⟨C, hC⟩ := hχs.exists_bound_of_continuous hχ
  have hGK : IntegrableOn G (tsupport χ) := hG.integrableOn_compact_subset hts hχs
  have hbK : IntegrableOn (fun z => ‖χ z‖ * G z) (tsupport χ) :=
    hGK.bdd_mul (hχ.norm.aestronglyMeasurable) (ae_of_all _ fun z => by
      rw [norm_norm]; exact hC z)
  have hbΩ : IntegrableOn (fun z => ‖χ z‖ * G z) Ω :=
    hbK.of_forall_sdiff_eq_zero hΩ fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz.2, norm_zero, zero_mul]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖χ z‖ * G z)
    (fun n => hχ.aestronglyMeasurable.smul (hvm n)) hbΩ (fun n => ?_) ?_
  · filter_upwards [hb n] with z hz
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  · filter_upwards [hv] with z hz
    exact tendsto_const_nhds.smul hz

end ThermalCrystals.Ground
