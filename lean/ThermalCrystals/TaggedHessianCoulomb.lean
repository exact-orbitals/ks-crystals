module

public import ThermalCrystals.TaggedHessianPotential
public import ThermalCrystals.TaggedHessianKinetic
public import ThermalCrystals.SpectatorLowWindow

/-! # The Coulomb energy in the commutator with a move

A move removes an electron from the orbital `f` and puts it into the normalized orbital `g`. Its
commutator with a potential `V` has the kernel `V(new) - V(old)`, the change of the potential
energy when the electron moves. -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Spectator
open Interacting
/-- The matrix element of the change `V(new) - V(old)` of the potential when an electron moves
between the orbitals `f` and `g`, with the other electrons fixed. -/
def replacementKernel (S : Lattice) (f g : SpinOrbital S) :
    {N : ℕ} → (SectorConfig N → ℝ) → FermionSpace S N → FermionSpace S N → ℂ
  | 0, _, _, _ => 0
  | n+1,V,u,v =>
    ((n+1 : ℝ):ℂ) * ∫ y, ∫ t, ∫ s,
      ((V (placeTag 0 y t)-V (placeTag 0 y s) : ℝ):ℂ) *
        conj (inner ℂ (g t) (u.val (placeTag 0 y t))) * inner ℂ (f s) (v.val (placeTag 0 y s))
      ∂spaceSpinMeasure S ∂spaceSpinMeasure S ∂fermionConfigMeasure S n

private theorem reverse_undamped (S : Lattice) {n : ℕ} (f g : SpinOrbital S) (unit : ‖g‖=1)
    (u : FermionSpace S (n+1)) :
    (sectorReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f (n+1)).adjoint u =
      createMode g ((createMode f).adjoint u) := by
  simp only [sectorReplacement,replacement,ContinuousLinearMap.id_comp,
    ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,←createMode_unit g unit]

/-- **The commutator of the move with the potential** has the kernel `replacementKernel`. -/
theorem replacementKernel_eq (S : Lattice) (f g : SpinOrbital S) (unit : ‖g‖=1) {N : ℕ}
    (u v Vu Vv : FermionSpace S N) (V : SectorConfig N → ℝ)
    (hu : ∀ᵐ q ∂fermionConfigMeasure S N, Vu.val q = (V q : ℂ)*u.val q)
    (hv : ∀ᵐ q ∂fermionConfigMeasure S N, Vv.val q = (V q : ℂ)*v.val q) :
    let A := (sectorReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f N).adjoint
    inner ℂ Vu (A v) - inner ℂ u (A Vv) = replacementKernel S f g V u v := by
  cases N with
  | zero => simp [sectorReplacement,replacementKernel]
  | succ n =>
    dsimp only
    simp only [reverse_undamped]
    exact replacement_potential_difference S f g u v Vu Vv V hu hv

end ThermalCrystals.Spectator
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
end ThermalCrystals.Interacting
