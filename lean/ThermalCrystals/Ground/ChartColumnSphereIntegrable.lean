module

public import ThermalCrystals.Ground.ReducedPositionNonzero
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS

/-!
# The two-tag column on almost every sphere of the first tag

For almost every pair `(X, y)` of small displacements of the tags, `X ≠ 0` and the two-tag column
is integrable on the sphere of radius `‖X‖` of the first tag with the second tag at `y`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open AxisBootstrap Interacting Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- For almost every `(X, y)` the two-tag column is integrable on the sphere of radius `‖X‖` of
the first tag. -/
theorem ae_integrable_sphere_chartColumn (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (d : ℕ) {ρ : ℝ}
    (hfit : ‖toCoordCLM (Λ.supercell l hl)‖ * ρ < 1 / 2) :
    ∀ᵐ z ∂(volume : Measure (Chart d)), ‖z.1‖ < ρ → ‖z.2‖ < ρ → 0 < ‖z.1‖ ∧
      Integrable (fun ω : sphere (0 : Phys) 1 =>
        E.twoHoleChartColumn hN c R (‖z.1‖ • (ω : Phys), z.2)) sphMeasure := by
  let F := E.twoHoleChartColumn hN c R
  have hF : StronglyMeasurable F := E.twoHoleChartColumn_stronglyMeasurable hN c R
  have hmap : Measurable fun p : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ((p.1.1 • (p.2 : Phys), p.1.2) : Phys × Phys) :=
    (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
      measurable_fst.snd
  have hf : Measurable fun p : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ‖F (p.1.1 • (p.2 : Phys), p.1.2)‖ₑ := hF.eNorm.comp hmap
  let G : ℝ × Phys → ℝ≥0∞ := fun p => ∫⁻ ω, ‖F (p.1 • (ω : Phys), p.2)‖ₑ ∂sphMeasure
  have hG : Measurable G := hf.lintegral_prod_right'
  let A : Set (ℝ × Phys) := {p | 0 < p.1 ∧ (ρ ≤ p.1 ∨ ρ ≤ ‖p.2‖ ∨ G p < ∞)}
  have hA : MeasurableSet A := by
    have e : A = {p : ℝ × Phys | 0 < p.1} ∩ ({p | ρ ≤ p.1} ∪ ({p | ρ ≤ ‖p.2‖} ∪ {p | G p < ∞})) := by
      ext p; simp only [A, mem_ofPred_eq, mem_inter_iff, mem_union]
    rw [e]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_fst).union
        ((measurableSet_le measurable_const measurable_snd.norm).union
          (measurableSet_lt hG measurable_const)))
  have h0 := E.ae_sphere_memLp_twoHoleChartColumn hN c R hfit
  rw [ae_restrict_iff' measurableSet_ball] at h0
  have h : ∀ᵐ y ∂(volume : Measure Phys), ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), (r, y) ∈ A := by
    filter_upwards [h0] with y hy
    rw [ae_restrict_iff' measurableSet_Ioi]
    by_cases hyb : y ∈ ball (0 : Phys) ρ
    · have hr := hy hyb
      rw [ae_restrict_iff' measurableSet_Ioo] at hr
      filter_upwards [hr] with r hr hr0
      refine ⟨hr0, ?_⟩
      by_cases hrρ : r < ρ
      · refine Or.inr (Or.inr ?_)
        exact ((hr ⟨hr0, hrρ⟩).integrable one_le_two).2
      · exact Or.inl (not_lt.1 hrρ)
    · refine ae_of_all _ fun r hr0 => ⟨hr0, Or.inr (Or.inl ?_)⟩
      rw [mem_ball_zero_iff, not_lt] at hyb
      exact hyb
  have key := ae_prod_norm_of_ae (volume : Measure (Dim (2 * d + 1))) hA h
  rw [← Measure.volume_eq_prod] at key
  filter_upwards [key] with z hz h1 h2
  refine ⟨hz.1, ?_⟩
  rcases hz.2 with h | h | h
  · exact absurd h (not_le.2 h1)
  · exact absurd h (not_le.2 h2)
  · refine ⟨(hF.comp_measurable ?_).aestronglyMeasurable, h⟩
    exact Continuous.measurable (by fun_prop :
      Continuous fun ω : sphere (0 : Phys) 1 => ((‖z.1‖ • (ω : Phys), z.2) : Phys × Phys))

end GroundCell

end ThermalCrystals.Ground
