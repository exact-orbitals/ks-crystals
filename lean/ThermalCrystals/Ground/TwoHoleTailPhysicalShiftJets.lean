import ThermalCrystals.Ground.PhysicalFrozenRemainder
import ThermalCrystals.Ground.TwoHoleTailYShiftKernel

/-!
# Pointwise jet bounds for the physical y-difference

Translation in the second tag costs one joint jet. After subtracting the
angle-independent value at x = 0, the scalar y-difference also gains a power
of the first-tag radius, by a rectangular second-jet estimate.
-/

noncomputable section

open Metric Set
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
    {hN : M.q * l^3 = n + 2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C a D : ℝ} {K : ℕ → ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}

/-- Every translated joint jet difference is Lipschitz in the translation
with the next jet bound. -/
theorem PhysicalSecondTagChart.y_difference_jointJet
    (chart : PhysicalSecondTagChart Q a D K) (d : ℕ) (u v : Q.Carrier)
    {x y h : Phys} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) (hyh : ‖y + h‖ ≤ a) :
    ‖iteratedFDeriv ℝ d (referenceChartPair Q u v) (x, y) -
      iteratedFDeriv ℝ d (referenceChartPair Q u v) (x, y + h)‖ ≤
      K (d + 1) * (‖u‖ * ‖v‖) * ‖h‖ := by
  let f := iteratedFDeriv ℝ d (referenceChartPair Q u v)
  have bounds (p : Phys × Phys) (hp : p ∈ closedBall 0 a) :
      ‖fderiv ℝ f p‖ ≤ K (d + 1) * (‖u‖ * ‖v‖) := by
    rw [show f = iteratedFDeriv ℝ d (referenceChartPair Q u v) from rfl, norm_fderiv_iteratedFDeriv]
    exact chart.jets _ u v p (mem_closedBall_zero_iff.mp hp)
  have diff (p : Phys × Phys) (hp : p ∈ closedBall 0 a) : DifferentiableAt ℝ f p :=
    ((chart.regular u v p (mem_closedBall_zero_iff.mp hp)).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt (by simp)
  have h₀ : (x, y) ∈ closedBall (0 : Phys × Phys) a := mem_closedBall_zero_iff.mpr (by
    simpa only [Prod.norm_def, max_le_iff] using And.intro hx hy)
  have h₁ : (x, y + h) ∈ closedBall (0 : Phys × Phys) a := mem_closedBall_zero_iff.mpr (by
    simpa only [Prod.norm_def, max_le_iff] using And.intro hx hyh)
  have mv := (convex_closedBall (0 : Phys × Phys) a).norm_image_sub_le_of_norm_fderiv_le
    diff bounds h₁ h₀
  have e : ‖((x, y) : Phys × Phys) - (x, y + h)‖ = ‖h‖ := by simp [Prod.norm_def]
  rw [e] at mv
  exact mv

end ThermalCrystals.Ground.GroundCell
