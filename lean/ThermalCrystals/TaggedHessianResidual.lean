module

public import ThermalCrystals.TaggedHessianWeak
public import ThermalCrystals.TaggedHessianTruncatedOperator
public import ThermalCrystals.TaggedHessianPartial

/-! # The equation for one move between eigenfunctions

The commutator of a move with the Hamiltonian consists of the kinetic terms of the two orbitals,
the terms in which the shell of the count is differentiated, and the change of the Coulomb energy.
Detailed balance then bounds the move by these terms and by the reverse move.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.Spectator
open Interacting
theorem taggedReplacement_eq_adjoint (S : Lattice) (f g : SpinOrbital S) (unit : ‖g‖=1) (n : ℕ) :
    taggedReplacement S f g n = (sectorReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f n).adjoint := by
  cases n with
  | zero => simp [taggedReplacement,sectorReplacement]
  | succ n => simp [taggedReplacement,sectorReplacement,replacement,ContinuousLinearMap.adjoint_comp,createMode_unit g unit]

/-- A move between `H²` orbitals preserves `H²`, and its commutator with the kinetic energy is the
difference of the moves with the kinetic energy applied to one of the orbitals. -/
theorem taggedReplacement_graph (S : Lattice) (f g : SpinOrbital S) (hf : sectorMemH2 S (oneElectron S f))
    (hg : sectorMemH2 S (oneElectron S g)) {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    let A := taggedReplacement S f g N
    ∃ d : sectorMemH2 S (A u).val, fermionKin S (A u) d - A (fermionKin S u hu) =
      taggedReplacement S f (kineticOrbital S g hg) N u - taggedReplacement S (kineticOrbital S f hf) g N u := by
  cases N with
  | zero =>
    have hz : sectorMemH2 S (0 : SpaceSpinL2 S 0) := by intro s; simp [sectorCoeff]
    refine ⟨by simpa [taggedReplacement] using hz,?_⟩
    apply Subtype.ext
    simp [taggedReplacement,fermionKin,sectorKinOp,sectorCoeff]
  | succ n => exact replacement_kinetic_commutator S f g hf hg u hu

/-- The kinetic energy is symmetric on antisymmetric `H²` functions. -/
theorem fermionKin_symm (S : Lattice) {N : ℕ} (u v : FermionSpace S N)
    (hu : sectorMemH2 S u.val) (hv : sectorMemH2 S v.val) :
    inner ℂ (fermionKin S u hu) v = inner ℂ u (fermionKin S v hv) := by
  change inner ℂ (sectorKinOp S u.val hu) v.val = inner ℂ u.val (sectorKinOp S v.val hv)
  rw [←inner_conj_symm (𝕜:=ℂ) (sectorKinOp S u.val hu) v.val,
    ←sectorKin_eq_inner_kinOp S _ _ hv.memH1 hu,←sectorKin_eq_inner_kinOp S _ _ hu.memH1 hv,sectorKin_conj]

end ThermalCrystals.Spectator
namespace ThermalCrystals.Interacting
open Spectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N
/-- **Detailed balance for one move.** The vector `R j` contains the kinetic terms of the two
orbitals, the term with `λ`, the commutator of the kinetic energy with the function of the count,
and the change `C j` of the Coulomb energy. The weighted sum of the squared norms after the move is
bounded by that of `R j` and by the reverse moves with the factor `λ e^{-βλ/4}`. -/
theorem StateMixture.localized_transfer (B : StateMixture M β l hl) (balance : B.DetailedBalance)
    (J : Finset ℕ)
    (s : Fin 2) (f g : Lp ℂ 2 (spaceSpinMeasure S)) (hf : sectorMemH2 S (oneElectron S f))
    (hg : sectorMemH2 S (oneElectron S g)) (unit : ‖g‖=1) (fs : modeSpin s f) (gs : modeSpin s g)
    (χ : WeightedDerivatives.Profile S) (F : ℝ → ℝ) (smooth : ContDiff ℝ ∞ F) {lam : ℝ} (hp : 0<lam)
    (C : ℕ → Ferm) (column : ∀ j ∈ J,∀ i,
      inner ℂ (B.fermionKet i) (C j) = replacementKernel S f g (coulomb M l hl B.green) (B.fermionKet i)
        (countMultiplier S N χ.val ⟨F,smooth.continuous⟩ (B.fermionKet j))) :
    let G := countMultiplier S N χ.val ⟨F,smooth.continuous⟩
    let A := taggedReplacement S f g N
    let W := truncatedReplacement S N f g χ.val ⟨F,smooth.continuous⟩
    let u := B.fermionKet
    let gdom (j) := (countMultiplier_graph S χ F smooth (u j) (B.graph j)).choose
    let gateError (j) := fermionKin S (G (u j)) (gdom j) - G (fermionKin S (u j) (B.graph j))
    let R j := taggedReplacement S f (kineticOrbital S g hg) N (G (u j)) -
      taggedReplacement S (kineticOrbital S f hf) g N (G (u j)) + (lam:ℂ) • A (G (u j)) +
      A (gateError j) + C j
    lam^2 * (∑ j ∈ J,B.weight j * ‖W (B.ψ j)‖^2) ≤
      2*(∑ j ∈ J, B.weight j * ‖R j‖^2) +
      (2*(∑' j,B.weight j * ‖W.adjoint (B.ψ j)‖^2)/(Real.exp 1*β))*
        lam*Real.exp (-β*lam/4) := by
  intro G A W u gdom gateError R
  apply balance W J (fun j => (R j).val) hp
  · intro j _
    exact truncatedReplacement_trace S B.trace s f g unit fs gs χ.val _ (u j) (B.member j)
  intro i j hj
  have e := B.tagged_truncated_eigen_overlap f g unit χ.val ⟨F,smooth.continuous⟩ lam i j
  simp only [←taggedReplacement_eq_adjoint S f g unit N] at e
  obtain ⟨d,kin⟩ := taggedReplacement_graph S f g hf hg (G (u j)) (gdom j)
  change fermionKin S (A (G (u j))) d - A (fermionKin S (G (u j)) (gdom j)) = _ at kin
  have k := congrArg (inner ℂ (u i)) kin
  rw [inner_sub_right,inner_sub_right,←fermionKin_symm S (u i) (A (G (u j))) (B.graph i) d] at k
  change _ * inner ℂ (u i).val (truncatedReplacement S N f g χ.val ⟨F,smooth.continuous⟩ (u j).val) =
    inner ℂ (u i) (R j)
  rw [truncatedReplacement_val]
  change _ * inner ℂ (u i) (A (G (u j))) = _
  change _ * inner ℂ (u i) (A (G (u j))) = inner ℂ (fermionKin S (u i) (B.graph i)) (A (G (u j))) -
    inner ℂ (u i) (A (G (fermionKin S (u j) (B.graph j)))) + _ + _ at e
  rw [e,←column j hj i]
  simp only [R,gateError,inner_add_right,inner_sub_right,map_sub]
  have sm : inner ℂ (u i) ((lam:ℂ) • A (G (u j))) = (lam:ℂ) * inner ℂ (u i) (A (G (u j))) := by
    change inner ℂ (u i).val ((lam:ℂ) • (A (G (u j))).val) = (lam:ℂ) * inner ℂ (u i).val (A (G (u j))).val
    exact inner_smul_right _ _ _
  rw [sm]
  linear_combination k

end ThermalCrystals.Interacting
