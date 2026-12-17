import ThermalCrystals.SharedTaggedHessianCoulomb
import ThermalCrystals.SharedTaggedHessianGateTransfer

/-! Exact weak Hamiltonian identity for the localized, unweighted tagged
replacement in the actual canonical eigenbasis. The full physical Coulomb
potential enters only through its two-position difference. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary GateKinetic RadialCountGate
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

theorem countMultiplier_graph (S : Lattice) {n : ℕ} (χ : WardPilot.Profile S) (F : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ F) (u : FermionSpace S n) (hu : sectorMemH2 S u.val) :
    let G := countMultiplier S n χ.val ⟨F,smooth.continuous⟩
    let D := scalarJet (profileCountJet (N:=n) χ) smooth
    ∃ hg : sectorMemH2 S (G u).val, sectorKinOp S (G u).val hg =
      (G (fermionKin S u hu)).val + correction S D u.val :=
  graph_mult S (scalarJet (profileCountJet (N:=n) χ) smooth) _ hu

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

theorem GibbsCell.tagged_gated_eigen_overlap (B : GibbsCell M β l hl)
    (f g : Lp ℂ 2 (spaceSpinMeasure S)) (unit : ‖g‖=1) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (lam : ℝ) (i j : ℕ) :
    let A := (physicalReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f N).adjoint
    let G := countMultiplier S N χ F
    let u := B.fermionKet
    let T (t) := fermionKin S (u t) (B.graph t)
    let V := coulomb M l hl B.green
    ((B.levels.energy i - B.levels.energy j + lam:ℝ):ℂ)*inner ℂ (u i) (A (G (u j))) =
      inner ℂ (T i) (A (G (u j))) - inner ℂ (u i) (A (G (T j))) +
      (lam:ℂ)*inner ℂ (u i) (A (G (u j))) + replacementKernel S f g V (u i) (G (u j)) := by
  intro A G u T V
  let U (t) : Ferm := ⟨B.wardCoulombKet t,B.wardCoulombKet_fermionic t⟩
  have hU (t) : U t = (B.levels.energy t:ℂ) • u t - T t := rfl
  have hm : ∀ᵐ q ∂fermionConfigMeasure S N,(G (U j)).val q = (V q : ℂ)*(G (u j)).val q := by
    filter_upwards [countMultiplier_ae S χ F (U j),countMultiplier_ae S χ F (u j),B.wardCoulombKet_ae j] with q h₁ h₂ h₃
    change (G (U j)).val q = _ at h₁
    change (G (u j)).val q = _ at h₂
    change (U j).val q = (V q:ℂ)*(u j).val q at h₃
    rw [h₁,h₂,h₃]; ring
  have pot := replacementKernel_eq S f g unit (u i) (G (u j)) (U i) (G (U j)) V (B.wardCoulombKet_ae i) hm
  change inner ℂ (U i) (A (G (u j))) - inner ℂ (u i) (A (G (U j))) = _ at pot
  rw [hU i,hU j] at pot
  simp only [map_sub,map_smul,inner_sub_right,inner_sub_left] at pot
  rw [inner_smul_left (u i) (A (G (u j))) (B.levels.energy i:ℂ),
    inner_smul_right (u i) (A (G (u j))) (B.levels.energy j:ℂ),Complex.conj_ofReal] at pot
  push_cast
  linear_combination pot

end ThermalCrystals.PhysicalBoundary
