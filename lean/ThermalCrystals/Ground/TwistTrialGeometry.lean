module

public import ThermalCrystals.Ground.SurvivingTrace
public import ThermalCrystals.Ground.LocalTwistGeometry

/-! # Geometry of the rotated trial -/

@[expose] public noncomputable section
open Filter MeasureTheory Set Metric
namespace ThermalCrystals.Ground.AveragedRotation
open Interacting Transport

/-- For large `D` and large supercells the ball of radius `2 * D` fits in the chart, and for almost
every displacement almost every point of the support of the weight is regular and stays in the ball
of radius `3 * D`. -/
theorem twist_trial_geometry {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys}
    (T : SurvivingTrace M c) {ψ : Phys → ℝ}
    (hSupp : ∀ x, ψ x ≠ 0 → 1 / 2 < ‖x‖ ∧ ‖x‖ < 1)
    (f : Phys → ℝ) (t : ℝ) (ht1 : t ≤ 1) :
    ∀ᶠ D : ℝ in atTop, ∀ᶠ j in atTop,
    let l := T.G.size j
    let hl := T.G.size_pos j
    let S := Λ.supercell l hl
    let ψD := fun x : Phys => ψ (D⁻¹ • (x - c))
    let ℓ := D ^ (4 / 5 : ℝ)
    let d := twistDisplacement ℓ t f
    2 * D ≤ (l : ℝ) * (greenInjectivityRadius Λ / 2) ∧
    ((∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ‖d z‖ ≤ t) →
      ∀ ρ : Cell → ℝ,
      let ρv := fun x : Phys => ρ (reducePosition S x)
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ x ∂(volume : Measure Phys),
        ψD x * ρv x ≠ 0 → 0 < ‖d z‖ → IsRegularPoint M l hl c x ‖d z‖) ∧
      (∀ᵐ z ∂(volume.restrict (ball (0 : Phys) 1)), ∀ᵐ x ∂(volume : Measure Phys),
        ψD x * ρv x ≠ 0 → ‖x - c‖ + ‖d z‖ ≤ 3 * D)) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with D hD
  have hD₀ : 0 < D := by linarith
  have hrad : 0 < greenInjectivityRadius Λ / 2 := half_pos (greenInjectivityRadius_spec Λ).1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D / (greenInjectivityRadius Λ / 2))
  obtain ⟨L, hFit⟩ := chartFits_supercell Λ (2 * D)
  filter_upwards [T.G.size_tendsto.eventually_ge_atTop N,
    T.G.size_tendsto.eventually_ge_atTop L] with j hj hL
  intro l hl S ψD ℓ d
  have hfit : ChartFits S (2 * D) := hFit l hl hL
  have hsize : (N : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hj
  refine ⟨(div_le_iff₀ hrad).mp (hN.le.trans hsize), ?_⟩
  intro hd ρ ρv
  have hann (x : Phys) (hw : ψD x * ρv x ≠ 0) : D / 2 < ‖x - c‖ ∧ ‖x - c‖ < D :=
    scaledCutoff_annulus (ρv := ρv) (c := c) (x := x) hD₀ hSupp hw
  constructor
  · filter_upwards [hd] with z hz
    filter_upwards [ae_isRegularPoint M l hl c ‖d z‖] with x hx
    intro hw _
    obtain ⟨hlo, hhi⟩ := hann x hw
    exact hx (dist_image_gt_of_mem_ball (c := c) (x := x) (s := ‖d z‖) hfit
      (by linarith only [hhi, hD₀]) (by linarith only [hlo, hD, hz, ht1]))
  · filter_upwards [hd] with z hz
    refine ae_of_all _ fun x hw => ?_
    linarith only [(hann x hw).2, hD, hz, ht1]

end ThermalCrystals.Ground.AveragedRotation
