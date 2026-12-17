import ThermalCrystals.Ground.FirstLiftRadialRow
import ThermalCrystals.Ground.FirstLiftMixedProjection

/-! # Weak Cartesian identification of the normalized signed source -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open AxisBootstrap ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem firstLift_slice_inverse {d : ℕ} {R s : ℝ}
    {F : PartialWaveSpace d × Phys → H}
    (hf : MemLp F 2 (volume.restrict ((ball (0 : PartialWaveSpace d) R \ {0}) ×ˢ ball 0 s))) :
    ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      MemLp (fun x => F (x,y)) 2 (volume.restrict (ball 0 R)) := by
  rw [Measure.volume_eq_prod (PartialWaveSpace d) Phys,← Measure.prod_restrict,
    firstLift_unpuncture (n := 2*d+3) (by omega) R] at hf
  filter_upwards [(hf.integrable_norm_pow (by norm_num)).prod_left_ae,
    hf.aestronglyMeasurable.prodMk_right] with y hy₁ hy₂
  exact (memLp_two_iff_integrable_sq_norm hy₂).2 hy₁

/-- The coefficient in the Cartesian cost bound is the derivative of
the actual gauge times the degree lift. No test vanishing at zero and
no additional trace premise occur. -/
theorem FirstLiftMixedSource.cartesian_weak
    {r s ε A : ℝ} {i : Fin 3} {u f g : Phys × Phys → H}
    (src : FirstLiftMixedSource r s ε A i u f g) (hr : 0 < r) (he : ε < 1/2)
    (d : ℕ) (a : Fin (2*d+1)) (j : Fin (2*d+3)) (κ : ℝ) :
    let P (h : Phys × Phys → H) (z : PartialWaveSpace d × Phys) :=
      ‖z.1‖⁻¹ • degreeLift d a h z
    let b (z : PartialWaveSpace d × Phys) := cuspDirection j z.1 * cuspGauge κ z.1
    let w (z : PartialWaveSpace d × Phys) :=
      b z • P g z + (b z * (κ * ‖z.1‖ - d)) • P f z
    let v (z : PartialWaveSpace d × Phys) := cuspGauge κ z.1 • degreeLift d a f z
    ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s),
      MemLp (fun x => v (x,y)) 2 (volume.restrict (ball 0 (r/2))) ∧
      MemLp (fun x => w (x,y)) 2 (volume.restrict (ball 0 (r/2))) ∧
      ∀ φ : PartialWaveSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ ball 0 (r/2) →
        (∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) • v (x,y)) =
          -∫ x, φ x • w (x,y) := by
  intro P b w v
  obtain ⟨hf,hg,log⟩ := src.inverse_and_log hr he
  have fp := firstLift_inverse_projection (R := r/2) (Y := ball (0 : Phys) s)
    measurableSet_ball f d a hf
  have gp := firstLift_inverse_projection (R := r/2) (Y := ball (0 : Phys) s)
    measurableSet_ball g d a hg
  filter_upwards [firstLift_slice_inverse (d := d) (F := P f) fp.1,
    firstLift_slice_inverse (d := d) (F := P g) gp.1,log] with y fy gy hy
  exact firstLift_radial_row (V := angCoeff ⟨d,a⟩ (fun x => f (x,y)))
    (B := angCoeff ⟨d,a⟩ (fun x => g (x,y))) d j κ (half_pos hr) (hy ⟨d,a⟩) fy gy

end ThermalCrystals.Ground