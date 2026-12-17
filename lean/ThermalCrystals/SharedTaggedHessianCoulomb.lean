import ThermalCrystals.SharedTaggedHessianPotential
import ThermalCrystals.SharedTaggedHessianKinetic
import ThermalCrystals.PhysicalSpectatorLowWindow

/-! The signed two-position kernel for the true Gibbs eigenstates. The
canonical replacement removes the localized Fourier probe and creates the
chosen normalized anchor without a change in physical spin multiplicity. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (S : Lattice) (N : ℕ) : CompleteSpace (FermionSpace S N) :=
  (fermionSpace_isClosed S N).completeSpace_coe

/-- Weak replacement potential kernel with fixed spectator configuration. -/
def replacementKernel (S : Lattice) (f g : Mode S) :
    {N : ℕ} → (SectorConfig N → ℝ) → FermionSpace S N → FermionSpace S N → ℂ
  | 0, _, _, _ => 0
  | n+1,V,u,v =>
    ((n+1 : ℝ):ℂ) * ∫ y, ∫ t, ∫ s,
      ((V (frozenTag 0 y t)-V (frozenTag 0 y s) : ℝ):ℂ) *
        conj (inner ℂ (g t) (u.val (frozenTag 0 y t))) * inner ℂ (f s) (v.val (frozenTag 0 y s))
      ∂spaceSpinMeasure S ∂spaceSpinMeasure S ∂fermionConfigMeasure S n

private theorem reverse_undamped (S : Lattice) {n : ℕ} (f g : Mode S) (unit : ‖g‖=1)
    (u : FermionSpace S (n+1)) :
    (physicalReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f (n+1)).adjoint u =
      createMode g ((createMode f).adjoint u) := by
  simp only [physicalReplacement,probeTransfer,ContinuousLinearMap.id_comp,
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,←createMode_unit g unit]

theorem replacementKernel_eq (S : Lattice) (f g : Mode S) (unit : ‖g‖=1) {N : ℕ}
    (u v Vu Vv : FermionSpace S N) (V : SectorConfig N → ℝ)
    (hu : ∀ᵐ q ∂fermionConfigMeasure S N, Vu.val q = (V q : ℂ)*u.val q)
    (hv : ∀ᵐ q ∂fermionConfigMeasure S N, Vv.val q = (V q : ℂ)*v.val q) :
    let A := (physicalReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f N).adjoint
    inner ℂ Vu (A v) - inner ℂ u (A Vv) = replacementKernel S f g V u v := by
  cases N with
  | zero => simp [physicalReplacement,replacementKernel]
  | succ n =>
    dsimp only
    simp only [reverse_undamped]
    exact replacement_potential_difference S f g u v Vu Vv V hu hv

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

end ThermalCrystals.PhysicalBoundary
