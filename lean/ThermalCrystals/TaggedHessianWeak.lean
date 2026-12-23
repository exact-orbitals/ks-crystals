module

public import ThermalCrystals.TaggedHessianCoulomb
public import ThermalCrystals.TaggedHessianCutoffTransfer

/-! # The equation for one move between two Gibbs eigenfunctions -/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Spectator
open Interacting SmoothMultiplier RadialCountCutoff
/-- Multiplication by a smooth function of the count preserves `H²`, and its commutator with the
kinetic energy is a first-order operator. -/
theorem countMultiplier_graph (S : Lattice) {n : ℕ} (χ : WeightedDerivatives.Profile S) (F : ℝ → ℝ)
    (smooth : ContDiff ℝ ∞ F) (u : FermionSpace S n) (hu : sectorMemH2 S u.val) :
    let G := countMultiplier S n χ.val ⟨F,smooth.continuous⟩
    let D := scalarJet (profileCountJet (N:=n) χ) smooth
    ∃ hg : sectorMemH2 S (G u).val, sectorKinOp S (G u).val hg =
      (G (fermionKin S u hu)).val + correction S D u.val :=
  graph_mult S (scalarJet (profileCountJet (N:=n) χ) smooth) _ hu

end ThermalCrystals.Spectator
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N
/-- The matrix element of a move, times the difference of the energies plus `λ`, is the sum of the
commutator with the kinetic energy, the term with `λ`, and the change of the Coulomb energy. -/
theorem GibbsCell.tagged_truncated_eigen_overlap (B : GibbsCell M β l hl)
    (f g : Lp ℂ 2 (spaceSpinMeasure S)) (unit : ‖g‖=1) (χ : C(Cell,ℝ)) (F : C(ℝ,ℝ))
    (lam : ℝ) (i j : ℕ) :
    let A := (sectorReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f N).adjoint
    let G := countMultiplier S N χ F
    let u := B.fermionKet
    let T (t) := fermionKin S (u t) (B.graph t)
    let V := coulomb M l hl B.green
    ((B.levels.energy i - B.levels.energy j + lam:ℝ):ℂ)*inner ℂ (u i) (A (G (u j))) =
      inner ℂ (T i) (A (G (u j))) - inner ℂ (u i) (A (G (T j))) +
      (lam:ℂ)*inner ℂ (u i) (A (G (u j))) + replacementKernel S f g V (u i) (G (u j)) := by
  intro A G u T V
  let U (t) : Ferm := ⟨B.coulombKet t,B.coulombKet_fermionic t⟩
  have hU (t) : U t = (B.levels.energy t:ℂ) • u t - T t := rfl
  have hm : ∀ᵐ q ∂fermionConfigMeasure S N,(G (U j)).val q = (V q : ℂ)*(G (u j)).val q := by
    filter_upwards [countMultiplier_ae S χ F (U j),countMultiplier_ae S χ F (u j),B.coulombKet_ae j] with q h₁ h₂ h₃
    change (G (U j)).val q = _ at h₁
    change (G (u j)).val q = _ at h₂
    change (U j).val q = (V q:ℂ)*(u j).val q at h₃
    rw [h₁,h₂,h₃]; ring
  have pot := replacementKernel_eq S f g unit (u i) (G (u j)) (U i) (G (U j)) V (B.coulombKet_ae i) hm
  change inner ℂ (U i) (A (G (u j))) - inner ℂ (u i) (A (G (U j))) = _ at pot
  rw [hU i,hU j] at pot
  simp only [map_sub,map_smul,inner_sub_right,inner_sub_left] at pot
  rw [inner_smul_left (u i) (A (G (u j))) (B.levels.energy i:ℂ),
    inner_smul_right (u i) (A (G (u j))) (B.levels.energy j:ℂ),Complex.conj_ofReal] at pot
  push_cast
  linear_combination pot

end ThermalCrystals.Interacting
