import ThermalCrystals.Ground.MixedChartJet
import ThermalCrystals.Ground.TheoremJBSourceModeRep
import ThermalCrystals.Ground.SobolevTraceMixedTrace
import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.TheoremJStatements

/-! Read a masked harmonic coefficient from its mixed jet on any chart. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter
namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}

theorem lift_read (E : GroundCell M l hl) (hn : 2 ≤ M.q*l^3) (c R : Phys)
    (Z ζ s L : ℝ) (e : ℕ) (i : Fin (2*e+1)) {B : ℝ}
    {J : List (Fin (2*e+3)) → List (Fin 3) → PartialWaveSpace e × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)}
    (jet : TopZeroChartJet (d := e) (e+3) B L L (fun z =>
      E.twoHolePhysicalSmoothMask c R (2*s) (E.twoHoleLiftedMode hn c R Z ζ e i z)) J)
    (q : ℕ) :
    ∀ᵐ z ∂volume.restrict (ball (0 : PartialWaveSpace q × Phys) L),
      E.twoHolePhysicalSmoothMask c R (2*s) (E.twoHoleHarmonicCoeff hn c R e i ‖z.1‖ z.2) =
        Real.exp (-(twoHoleKappa Z e * ‖z.1‖ + ζ * ‖z.2‖)) •
          mixedPointValue J (‖z.1‖ • chartUnit e) z.2 := by
  let K := ColumnSpace' (Λ.supercell l hl) (M.q*l^3-2)
  let mask := E.twoHolePhysicalSmoothMask c R (2*s)
  let H : ℝ × Phys → K := fun p => E.twoHoleHarmonicCoeff hn c R e i p.1 p.2
  let Φ : ℝ × Phys → K := fun p =>
    Real.exp (twoHoleKappa Z e * p.1 + ζ * ‖p.2‖) • mask (H p)
  have hH : StronglyMeasurable H := stronglyMeasurable_harmonicCoeff_prod ⟨e,i⟩ e
    (E.twoHoleChartColumn_stronglyMeasurable hn c R)
  have hΦ : StronglyMeasurable Φ := by
    have hc : Continuous fun p : ℝ × Phys =>
        Real.exp (twoHoleKappa Z e * p.1 + ζ * ‖p.2‖) := by fun_prop
    exact hc.stronglyMeasurable.smul (mask.continuous.comp_stronglyMeasurable hH)
  obtain ⟨_,_,pv⟩ := mixed_pointValue.{0} (2*e+3) 3 (e+3) 2 (by omega) (by decide)
  obtain ⟨hc,hae,_⟩ := pv K J jet.1
  let v : PartialWaveSpace e × Phys → K := fun z => mixedPointValue J z.1 z.2
  let w : ℝ × Phys → K := fun p => v (p.1 • chartUnit e, p.2)
  have hw : Continuous w := hc.comp (by fun_prop)
  have rep : ∀ᵐ z ∂(volume : Measure (PartialWaveSpace e × Phys)),
      z ∈ ball (0 : PartialWaveSpace e) L ×ˢ ball (0 : Phys) L → v z = Φ (‖z.1‖, z.2) := by
    filter_upwards [hae,jet.2.2.2] with z hz hj mem
    refine hz.trans ((hj mem.1 mem.2).trans ?_)
    exact ContinuousLinearMap.map_smul_of_tower mask
      (Real.exp (twoHoleKappa Z e * ‖z.1‖ + ζ * ‖z.2‖)) (H (‖z.1‖, z.2))
  have radial : ∀ z ∈ ball (0 : PartialWaveSpace e) L ×ˢ ball (0 : Phys) L,
      v z = w (‖z.1‖, z.2) := by
    intro z hz
    refine eq_of_norm_eq_of_ae_radial (m := 2*e+3) hc.continuousOn Φ rep hz ?_ rfl
    simp [norm_smul,chartUnit]
  let A : Set (ℝ × Phys) := {p | L ≤ p.1} ∪ {p | L ≤ ‖p.2‖} ∪ {p | Φ p = w p}
  have hA : MeasurableSet A :=
    ((measurableSet_le measurable_const measurable_fst).union
      (measurableSet_le measurable_const measurable_snd.norm)).union
      (hΦ.measurableSet_eq_fun hw.stronglyMeasurable)
  have onChart : ∀ᵐ z ∂((volume : Measure (PartialWaveSpace e)).prod (volume : Measure Phys)),
      (‖z.1‖, z.2) ∈ A := by
    filter_upwards [rep] with z hz
    by_cases hx : L ≤ ‖z.1‖
    · exact Or.inl (Or.inl hx)
    by_cases hy : L ≤ ‖z.2‖
    · exact Or.inl (Or.inr hy)
    have mem : z ∈ ball (0 : PartialWaveSpace e) L ×ˢ ball (0 : Phys) L :=
      ⟨mem_ball_zero_iff.mpr (not_le.mp hx),mem_ball_zero_iff.mpr (not_le.mp hy)⟩
    exact Or.inr ((hz mem).symm.trans (radial z mem))
  have transfer := ae_radial_transfer (volume : Measure (PartialWaveSpace e))
    (volume : Measure (PartialWaveSpace q)) hA onChart
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [transfer] with z hz mem
  have hx := (norm_fst_le z).trans_lt (mem_ball_zero_iff.mp mem)
  have hy := (norm_snd_le z).trans_lt (mem_ball_zero_iff.mp mem)
  rcases hz with (h | h) | h
  · exact absurd h (not_le.mpr hx)
  · exact absurd h (not_le.mpr hy)
  · change Φ (‖z.1‖, z.2) = w (‖z.1‖, z.2) at h
    change mask (H (‖z.1‖, z.2)) =
      Real.exp (-(twoHoleKappa Z e * ‖z.1‖ + ζ * ‖z.2‖)) • w (‖z.1‖, z.2)
    rw [← h]
    simp only [Φ,smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]

end ThermalCrystals.Ground.GroundCell
