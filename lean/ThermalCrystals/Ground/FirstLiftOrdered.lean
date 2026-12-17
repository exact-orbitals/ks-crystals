import ThermalCrystals.Ground.FirstLiftMixedCartesian
import ThermalCrystals.Ground.FirstLiftMixedWeak
import ThermalCrystals.Ground.FirstLiftNormalizedReceiver

/-! # Ordered mixed derivatives of the signed normalized source -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground
open AxisBootstrap ColumnEngine
open private firstLift_scaled_cost from ThermalCrystals.Ground.FirstLiftMixedCartesian

def firstLiftReceiverMass (d : ℕ) (r ε κ A : ℝ) : ℝ :=
  (Real.exp (|κ| * (r/2)) * (r/2))^2 *
    (partialWaveArea d * ENNReal.ofReal (firstLiftInverseCost r ε (2*A))).toReal

def firstLiftCartesianMass (d : ℕ) (r ε κ A : ℝ) : ℝ :=
  let B := Real.exp (|κ| * (r/2))
  let D := |κ| * (r/2) + d
  let C (L : ℝ) := partialWaveArea d * ENNReal.ofReal (firstLiftInverseCost r ε L)
  2 * (B^2 * (C (4*A)).toReal + (B*D)^2 * (C (2*A)).toReal)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem firstLift_fill (d : ℕ) (r s : ℝ) :
    (volume : Measure (PartialWaveSpace d × Phys)).restrict
      ((ball 0 (r/2) \ {0}) ×ˢ ball 0 s) = volume.restrict (ball 0 (r/2) ×ˢ ball 0 s) := by
  rw [Measure.volume_eq_prod (PartialWaveSpace d) Phys,← Measure.prod_restrict,
    ← Measure.prod_restrict,firstLift_unpuncture (n := 2*d+3) (by omega) (r/2)]

private theorem firstLift_receiver_cost
    {r s ε A : ℝ} {i : Fin 3} {u f g : Phys × Phys → H}
    (src : FirstLiftMixedSource r s ε A i u f g) (hr : 0 < r) (he : ε < 1/2)
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) :
    let V := ball (0 : PartialWaveSpace d) (r/2) ×ˢ ball (0 : Phys) s
    let v (z : PartialWaveSpace d × Phys) := cuspGauge κ z.1 • degreeLift d a f z
    MemLp v 2 (volume.restrict V) ∧
      (∫ z in V, ‖v z‖^2) ≤ firstLiftReceiverMass d r ε κ A := by
  intro V v
  let U := (ball (0 : PartialWaveSpace d) (r/2) \ {0}) ×ˢ ball (0 : Phys) s
  have hu : MeasurableSet U := (measurableSet_ball.diff (measurableSet_singleton _)).prod measurableSet_ball
  let b (z : PartialWaveSpace d × Phys) := cuspGauge κ z.1 * ‖z.1‖
  have mb : Measurable b := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_fst.norm)).mul measurable_fst.norm
  have bd : ∀ᵐ z ∂volume.restrict U, ‖b z‖ ≤ Real.exp (|κ| * (r/2)) * (r/2) := by
    filter_upwards [ae_restrict_mem hu] with z hz
    have rb := (mem_ball_zero_iff.mp hz.1.1).le
    dsimp only [b,cuspGauge]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) rb (norm_nonneg _) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right (le_abs_self κ) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left rb (abs_nonneg _))
  have fp := firstLift_inverse_projection (R := r/2) (Y := ball (0 : Phys) s)
    measurableSet_ball f d a (src.inverse_and_log hr he).1
  have paid := firstLift_scaled_cost
    (ENNReal.mul_lt_top (partialWaveArea_ne_top d).lt_top ENNReal.ofReal_lt_top).ne fp mb bd
  have eq : (fun z => b z • (‖z.1‖⁻¹ • degreeLift d a f z)) =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem hu] with z hz
    have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr (fun e => hz.1.2 (by simp [e]))
    dsimp only [b,v]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  have fill : (volume : Measure (PartialWaveSpace d × Phys)).restrict U = volume.restrict V :=
    firstLift_fill d r s
  rw [← fill]
  exact ⟨paid.1.ae_eq eq,(integral_congr_ae (eq.symm.mono fun _ h => congrArg (fun x => ‖x‖^2) h)).trans_le
    paid.2⟩

/-- Each receiver successor and its Cartesian partials are measured in
the physical kinetic space. The tests include the origin. The order
[i,j] differentiates the same [j] row as in the first-order readout. -/
def FirstLiftOrdered (d : ℕ) (r s ε κ A : ℝ)
    (V : List (Fin 3) → PartialWaveSpace d × Phys → H) : Prop :=
  let X := ball (0 : PartialWaveSpace d) (r/2)
  let Y := ball (0 : Phys) s
  ∀ w : List (Fin 3), w.length < 2 → ∀ i : Fin 3,
    let F := V (i::w)
    let B := 2^w.length * A
    (∀ᵐ x ∂(volume : Measure (PartialWaveSpace d)).restrict X,
      ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Y →
      (∫ y, fderiv ℝ φ y (EuclideanSpace.single i 1) • V w (x,y)) = -∫ y, φ y • F (x,y)) ∧
    (MemLp F 2 (volume.restrict (X ×ˢ Y)) ∧
      (∫ z in X ×ˢ Y, ‖F z‖^2) ≤ firstLiftReceiverMass d r ε κ B) ∧
    ∀ j : Fin (2*d+3), ∃ G : PartialWaveSpace d × Phys → H,
      MemLp G 2 (volume.restrict (X ×ˢ Y)) ∧
      (∫ z in X ×ˢ Y, ‖G z‖^2) ≤ firstLiftCartesianMass d r ε κ B ∧
      ∀ᵐ y ∂(volume : Measure Phys).restrict Y,
        ∀ φ : PartialWaveSpace d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ X →
        (∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) • F (x,y)) = -∫ x, φ x • G (x,y)

theorem firstLift_ordered_source {r s ε A : ℝ} (hr : 0 < r) (he : ε < 1/2)
    (u h : List (Fin 3) → Phys × Phys → H)
    (root : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      MemLp (u []) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)))
    (rows : ∀ w : List (Fin 3), w.length < 2 → ∀ i : Fin 3,
      FirstLiftMixedSource r s ε (2^w.length * A) i (u w) (u (i::w)) (h (i::w)))
    (d : ℕ) (a : Fin (2*d+1)) (κ : ℝ) :
    FirstLiftOrdered d r s ε κ A
      (fun w z => cuspGauge κ z.1 • degreeLift d a (u w) z) := by
  intro w hw i F B
  have pred : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      MemLp (u w) 2 (volume.restrict (g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s)) := by
    cases w with
    | nil => exact root
    | cons j v =>
      exact fun t ht htr => (rows v (by simp only [List.length_cons] at hw; omega) j t ht htr).1.1
  have src := rows w hw i
  refine ⟨src.normalized_receiver hr pred d a κ,firstLift_receiver_cost src hr he d a κ,?_⟩
  intro j
  have paid := src.cartesian_cost hr he d a j κ
  have weak := src.cartesian_weak hr he d a j κ
  let P (v : Phys × Phys → H) (z : PartialWaveSpace d × Phys) := ‖z.1‖⁻¹ • degreeLift d a v z
  let b (z : PartialWaveSpace d × Phys) := cuspDirection j z.1 * cuspGauge κ z.1
  let G (z : PartialWaveSpace d × Phys) :=
    b z • P (h (i::w)) z + (b z * (κ * ‖z.1‖ - d)) • P (u (i::w)) z
  refine ⟨G,?_,?_,weak.mono fun _ hy => hy.2.2⟩
  · rw [← firstLift_fill d r s]
    exact paid.1
  · rw [← firstLift_fill d r s]
    exact paid.2

end ThermalCrystals.Ground