import ThermalCrystals.Ground.PhysicalConormalInteriorForm
noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain GroundCell
namespace ColumnEngine.AngularChartDomain.Mask.ChartForm
variable {F Q H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n k m : ℕ} {G : AngularChartDomain F Q H n} {J : G.Mask} {U O : Set Phys} {σ C₁ C₂ : ℝ}
omit [CompleteSpace F] [CompleteSpace Q] in
private theorem restrict_act (A : J.ChartForm U k m σ C₁ C₂) (h : O⊆U) (x : Phys) (p q : Q) :
    (A.restrict h).action x p q=A.action x p q := rfl
omit [CompleteSpace F] [CompleteSpace Q] in
private theorem restrict_pair (A : J.ChartForm U k m σ C₁ C₂) (h : O⊆U) (x : Phys) (p q : Q) :
    (A.restrict h).pair x p q=A.pair x p q := rfl
omit [CompleteSpace F] [CompleteSpace Q] in
private theorem restrict_der (A : J.ChartForm U k m σ C₁ C₂) (h : O⊆U) (i : Fin m) :
    (A.restrict h).derivative i=A.derivative i := rfl
end ColumnEngine.AngularChartDomain.Mask.ChartForm
namespace GroundCell
open PhysicalBoundary GateKinetic
open ColumnEngine.AngularChartDomain.Mask.ChartForm
variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1≤l} {Γ : GroundCell M l hl}
    {hN : M.q*l^3=n+2} {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
    {X Y : Cell} {δ C b r D : ℝ} {Q : Γ.NormingExteriorForm hN gr X Y δ C} {K B : ℕ → ℝ}

/-- Restrict the x test region at fixed Γ while retaining the same transverse
Hilbert norms, smooth physical masks, complex energy traces, and IMS derivatives. -/
theorem HasPhysicalConormalCharts.shrink {hD : 1≤D} (charts : HasPhysicalConormalCharts Q b r D hD K B)
    {s : ℝ} (small : s≤r) : HasPhysicalConormalCharts Q b s D hD K B := by
  intro k Y₀ mY cap g d sg η sm comp J
  let z := charts k mY cap d sg η sm comp
  let A := z.choose
  let sub := ball_subset_ball (x:=(0:Phys)) small
  refine ⟨A.restrict sub,?_,?_,?_⟩
  · exact fun x hx u v => (restrict_act A sub x u v).trans (z.choose_spec.1 x hx u v)
  · exact fun x hx u v => (restrict_pair A sub x u v).trans (z.choose_spec.2.1 x hx u v)
  · exact fun i => (restrict_der A sub i).trans (z.choose_spec.2.2 i)
end GroundCell
end ThermalCrystals.Ground
