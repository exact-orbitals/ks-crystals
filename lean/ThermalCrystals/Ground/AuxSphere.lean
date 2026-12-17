import ThermalCrystals.Ground.ShortPhysicalB
import ThermalCrystals.Ground.TheoremJRadialTransfer

/-! The masked sphere mass depends only on the first radius and the receiver. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
open scoped ENNReal
namespace ThermalCrystals.Ground.CFinalGDRetained
open AxisBootstrap PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p

/-- The principal chart supplies the same mass cap on every auxiliary chart. -/
theorem aux_sphere {s L D : ℝ} {j : ℕ} (d : ℕ)
    (mass : ∀ᵐ z ∂volume.restrict (ball (0 : Chart T.q) L),
      T.sphereMass s j z ≤ ENNReal.ofReal D) :
    ∀ᵐ z ∂volume.restrict (ball (0 : Chart d) L),
      (∫⁻ dir : sphere (0 : Phys) 1, ‖(T.seq.ensemble j).twoHolePhysicalSmoothMask c R (2*s)
        ((T.seq.ensemble j).twoHoleChartColumn (T.two j) c R
          (‖z.1‖ • (dir : Phys),z.2))‖ₑ ∂sphMeasure) ≤ ENNReal.ofReal D := by
  let E := T.seq.ensemble j
  let F := fun z => E.twoHolePhysicalSmoothMask c R (2*s)
    (E.twoHoleChartColumn (T.two j) c R z)
  have hF : StronglyMeasurable F :=
    (E.twoHolePhysicalSmoothMask c R (2*s)).continuous.comp_stronglyMeasurable
      (E.twoHoleChartColumn_stronglyMeasurable (T.two j) c R)
  have hmap : Measurable fun p : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ((p.1.1 • (p.2 : Phys), p.1.2) : Phys × Phys) :=
    (measurable_fst.fst.smul (measurable_subtype_coe.comp measurable_snd)).prodMk
      measurable_fst.snd
  have hf : Measurable fun p : (ℝ × Phys) × sphere (0 : Phys) 1 =>
      ‖F (p.1.1 • (p.2 : Phys), p.1.2)‖ₑ := hF.eNorm.comp hmap
  let G : ℝ × Phys → ℝ≥0∞ := fun p => ∫⁻ dir : sphere (0 : Phys) 1, ‖F (p.1 • (dir : Phys), p.2)‖ₑ ∂sphMeasure
  have hG : Measurable G := hf.lintegral_prod_right'
  let A : Set (ℝ × Phys) := {p | L ≤ max p.1 ‖p.2‖} ∪ {p | G p ≤ ENNReal.ofReal D}
  have hA : MeasurableSet A := (measurableSet_le measurable_const
    ((continuous_fst.max continuous_snd.norm).measurable)).union
      (measurableSet_le hG measurable_const)
  have base : ∀ᵐ z ∂((volume : Measure (Dim (2*T.q+1))).prod (volume : Measure Phys)),
      (‖z.1‖,z.2) ∈ A := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp mass] with z hz
    by_cases h : z ∈ ball (0 : Chart T.q) L
    · exact Or.inr (hz h)
    · left
      rwa [mem_ball_zero_iff,Prod.norm_def,not_lt] at h
  have transfer := ae_radial_transfer (volume : Measure (Dim (2*T.q+1)))
    (volume : Measure (Dim (2*d+1))) hA base
  rw [← Measure.volume_eq_prod] at transfer
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [transfer] with z hz mem
  rcases hz with h | h
  · exact (not_lt_of_ge h (mem_ball_zero_iff.mp mem)).elim
  · exact h

end ThermalCrystals.Ground.CFinalGDRetained
