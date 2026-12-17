import ThermalCrystals.Ground.NormingTestGraph

/-! # Uniformly bounded physical norming vectors on a strict interior plateau -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary GateKinetic SpectatorSymbol

/-- The physical pair has a graph representative for the shifted Coulomb form, and a
single uniform bound for both mass and form norms. Its strict plateau accommodates
all spectator displacements of reduced size below b and all spin or level labels. -/
structure PhysicalNormingTest {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C : ℝ} (Q : Γ.NormingExteriorForm hN gr X Y δ C) (b K τ ε U : ℝ)
    (f : Fin 2 → GateKinetic.Rep n) (v w : ColumnSpace' (Λ.supercell l hl) n) where
  test : Q.Carrier
  image : Q.Carrier
  eval_test : Q.evaluation test=normingWavePower Q.evaluation τ 0 v
  eval_image : Q.evaluation image=normingWavePower Q.evaluation τ 1 v
  graph : ∀ θ : Q.Carrier, inner ℂ test θ=inner ℂ (Q.evaluation image) (Q.evaluation θ)
  norm_bound : ‖Q.evaluation test‖+‖test‖+‖Q.evaluation image‖+‖image‖≤U
  detection : ε^2/8≤(inner ℂ (Q.evaluation test) w).re
  support : ∀ᵐ p ∂columnMeasure' (Λ.supercell l hl) n, Q.evaluation test p≠0 ∨ Q.evaluation image p≠0 →
    twoHoleSymbol X Y b n p=1 ∧ normingJointSquare f p.2.2.2<8*K^2 ∧
    ∀ p' : ColumnIndex' n, (∀ i, dist (p.2.2.2 i).1 (p'.2.2.2 i).1<b) → twoHoleSmooth X Y (b/4) n p'=1

namespace PhysicalNormingTest

end PhysicalNormingTest
end ThermalCrystals.Ground
