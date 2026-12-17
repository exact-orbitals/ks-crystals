import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements

/-! # The mixed source and its receiver test

The physical tail supplies these rows directly. The inverse-radius
estimate and the ordered lift use only the rows and their weak laws. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground
open ColumnEngine

/-- The first signed receiver derivative and its signed dilation are
chosen once on the chart, before choosing any shell radius. The kinetic
estimates are for the two columns themselves. -/
def FirstLiftMixedSource {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (r s ε A : ℝ) (i : Fin 3) (u f g : Phys × Phys → H) : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ r/2 →
  let O := g1RungTwoAnnulus t
  let Y := ball (0 : Phys) s
  let μ := (volume : Measure (Phys × Phys)).restrict (O ×ˢ Y)
  (MemLp f 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖f z‖^2 ∂μ) ≤ ((2*A) * t ^ (-ε))^2) ∧
  (MemLp g 2 μ ∧ t ^ (-(3 : ℝ)) * (∫ z, ‖g z‖^2 ∂μ) ≤ ((4*A) * t ^ (-ε))^2) ∧
  (∀ᵐ y ∂(volume : Measure Phys).restrict Y,
    ConormalGenerator.dilation.WeakDerivativeOn O (fun x => f (x,y)) (fun x => g (x,y))) ∧
  ∀ᵐ x ∂(volume : Measure Phys).restrict O,
    ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Y →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single i (1:ℝ)) • u (x,y)) =
        -∫ y, φ y • f (x,y)

/-- Test the weak receiver law in a single coordinate direction. -/
theorem firstLift_receiver_axis {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Y : Set Phys} {J : List (Fin 3) → Phys → H}
    (hJ : IsHilbertSobolevJetOn Y 2 J)
    (w : List (Fin 3)) (hw : w.length < 2) (i : Fin 3)
    (φ : Phys → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Y) :
    (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • J w y) =
      -∫ y, φ y • J (i::w) y := by
  rw [hJ.weak w hw φ hd hc hs]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards with y
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_apply,hk,Ne.symm hk]
  · simp

end ThermalCrystals.Ground
