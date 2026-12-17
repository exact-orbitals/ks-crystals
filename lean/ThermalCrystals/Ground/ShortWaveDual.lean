import ThermalCrystals.Ground.DetectorLocal

/-! Represent the frozen form on the selected image by an ambient column. -/
noncomputable section
set_option autoImplicit false
open scoped ComplexOrder InnerProductSpace CStarAlgebra
namespace ThermalCrystals.Ground.PhysicalNormingTest
open PhysicalBoundary GateKinetic

/-- The scalar filter bound is independent of the form and the column space. -/
def dualBound (τ H : ℝ) : ℝ := waveFilter_div_bound.choose / τ^4 * H

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
  {Γ : GroundCell M l hl} {hN : M.q*l^3=n+2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {X Y : Cell} {δ C b K τ ε U : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C}
  {f : Fin 2 → GateKinetic.Rep n}

/-- The second inverse power of the wave filter represents the form
pairing of the original image against every vector in the same form domain. -/
theorem wave_dual {v w : ColumnSpace' (Λ.supercell l hl) n}
    (t : PhysicalNormingTest Q b K τ ε U f v w) {H : ℝ} (hτ : 0 < τ) (hv : ‖v‖ ≤ H) :
    ∃ x : ColumnSpace' (Λ.supercell l hl) n, ‖x‖ ≤ dualBound τ H ∧
      ∀ θ : Q.Carrier, inner ℂ t.image θ = inner ℂ x (Q.evaluation θ) := by
  let x := normingWavePower Q.evaluation τ 2 v
  refine ⟨x,?_,?_⟩
  · have nn := div_nonneg waveFilter_div_bound.choose_spec.1 (pow_nonneg hτ.le 4)
    have cap : ‖normingWavePower Q.evaluation τ 2‖ ≤ waveFilter_div_bound.choose / τ^4 := by
      unfold normingWavePower
      apply norm_cfc_le nn
      intro ρ _
      exact (waveFilter_div_bound.choose_spec.2 τ hτ ρ).2
    exact ((normingWavePower Q.evaluation τ 2).le_opNorm v).trans
      (mul_le_mul cap hv (norm_nonneg v) nn)
  · intro θ
    have eval : Q.evaluation (ContinuousLinearMap.adjoint Q.evaluation x) =
        normingWavePower Q.evaluation τ 1 v :=
      DFunLike.congr_fun (normingWavePower_factor Q.evaluation hτ (k := 1) (by decide)) v
    rw [← formResolvent_weak Q.evaluation x θ,Q.represents t.image θ,
      Q.represents (ContinuousLinearMap.adjoint Q.evaluation x) θ,t.eval_image,eval]

end ThermalCrystals.Ground.PhysicalNormingTest
