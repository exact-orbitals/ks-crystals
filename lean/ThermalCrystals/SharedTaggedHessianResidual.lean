import ThermalCrystals.SharedTaggedHessianWeak
import ThermalCrystals.SharedTaggedHessianGatedOperator
import ThermalCrystals.SharedTaggedHessianPartial

/-! A finite-column canonical transfer with its actual localized kinetic
and Coulomb residuals. The Coulomb readout is precisely the two-position
replacement kernel; its strong columns are constructed separately. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary
private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

theorem taggedReplacement_physical (S : Lattice) (f g : Mode S) (unit : ‖g‖=1) (n : ℕ) :
    taggedReplacement S f g n = (physicalReplacement S g unit (fun _ => ContinuousLinearMap.id ..) f n).adjoint := by
  cases n with
  | zero => simp [taggedReplacement,physicalReplacement]
  | succ n => simp [taggedReplacement,physicalReplacement,probeTransfer,ContinuousLinearMap.adjoint_comp,createMode_unit g unit]

theorem taggedReplacement_graph (S : Lattice) (f g : Mode S) (hf : sectorMemH2 S (oneElectron S f))
    (hg : sectorMemH2 S (oneElectron S g)) {N : ℕ} (u : FermionSpace S N) (hu : sectorMemH2 S u.val) :
    let A := taggedReplacement S f g N
    ∃ d : sectorMemH2 S (A u).val, fermionKin S (A u) d - A (fermionKin S u hu) =
      taggedReplacement S f (probeKinOp S g hg) N u - taggedReplacement S (probeKinOp S f hf) g N u := by
  cases N with
  | zero =>
    have hz : sectorMemH2 S (0 : SpaceSpinL2 S 0) := by intro s; simp [sectorCoeff]
    refine ⟨by simpa [taggedReplacement] using hz,?_⟩
    apply Subtype.ext
    simp [taggedReplacement,fermionKin,sectorKinOp,sectorCoeff]
  | succ n => exact replacement_kinetic_commutator S f g hf hg u hu

theorem fermionKin_symm (S : Lattice) {N : ℕ} (u v : FermionSpace S N)
    (hu : sectorMemH2 S u.val) (hv : sectorMemH2 S v.val) :
    inner ℂ (fermionKin S u hu) v = inner ℂ u (fermionKin S v hv) := by
  change inner ℂ (sectorKinOp S u.val hu) v.val = inner ℂ u.val (sectorKinOp S v.val hv)
  rw [←inner_conj_symm (𝕜:=ℂ) (sectorKinOp S u.val hu) v.val,
    ←sectorKin_eq_inner_kinOp S _ _ hv.memH1 hu,←sectorKin_eq_inner_kinOp S _ _ hu.memH1 hv,sectorKin_conj]

end ThermalCrystals.PhysicalSpectator
namespace ThermalCrystals.PhysicalBoundary
open PhysicalSpectator
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

theorem GibbsCell.localized_KMS_transfer (B : GibbsCell M β l hl) (J : Finset ℕ)
    (s : Fin 2) (f g : Lp ℂ 2 (spaceSpinMeasure S)) (hf : sectorMemH2 S (oneElectron S f))
    (hg : sectorMemH2 S (oneElectron S g)) (unit : ‖g‖=1) (fs : modeSpin s f) (gs : modeSpin s g)
    (χ : WardPilot.Profile S) (F : ℝ → ℝ) (smooth : ContDiff ℝ ∞ F) {lam : ℝ} (hp : 0<lam)
    (C : ℕ → Ferm) (column : ∀ j ∈ J,∀ i,
      inner ℂ (B.fermionKet i) (C j) = replacementKernel S f g (coulomb M l hl B.green) (B.fermionKet i)
        (countMultiplier S N χ.val ⟨F,smooth.continuous⟩ (B.fermionKet j))) :
    let G := countMultiplier S N χ.val ⟨F,smooth.continuous⟩
    let A := taggedReplacement S f g N
    let W := gatedReplacement S N f g χ.val ⟨F,smooth.continuous⟩
    let u := B.fermionKet
    let gdom (j) := (countMultiplier_graph S χ F smooth (u j) (B.graph j)).choose
    let gateError (j) := fermionKin S (G (u j)) (gdom j) - G (fermionKin S (u j) (B.graph j))
    let R j := taggedReplacement S f (probeKinOp S g hg) N (G (u j)) -
      taggedReplacement S (probeKinOp S f hf) g N (G (u j)) + (lam:ℂ) • A (G (u j)) +
      A (gateError j) + C j
    lam^2 * (∑ j ∈ J,canonicalGibbs B.levels j * ‖W (B.ψ j)‖^2) ≤
      2*(∑ j ∈ J, canonicalGibbs B.levels j * ‖R j‖^2) +
      (2*(∑' j,canonicalGibbs B.levels j * ‖W.adjoint (B.ψ j)‖^2)/(Real.exp 1*β))*
        lam*Real.exp (-β*lam/4) := by
  intro G A W u gdom gateError R
  apply B.tagged_transfer_partial_coefficients W J (fun j => (R j).val) hp
  · intro j _
    exact gatedReplacement_trace S B.trace s f g unit fs gs χ.val _ (u j) (B.member j)
  intro i j hj
  have e := B.tagged_gated_eigen_overlap f g unit χ.val ⟨F,smooth.continuous⟩ lam i j
  simp only [←taggedReplacement_physical S f g unit N] at e
  obtain ⟨d,kin⟩ := taggedReplacement_graph S f g hf hg (G (u j)) (gdom j)
  change fermionKin S (A (G (u j))) d - A (fermionKin S (G (u j)) (gdom j)) = _ at kin
  have k := congrArg (inner ℂ (u i)) kin
  rw [inner_sub_right,inner_sub_right,←fermionKin_symm S (u i) (A (G (u j))) (B.graph i) d] at k
  change _ * inner ℂ (u i).val (gatedReplacement S N f g χ.val ⟨F,smooth.continuous⟩ (u j).val) =
    inner ℂ (u i) (R j)
  rw [gatedReplacement_val]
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

end ThermalCrystals.PhysicalBoundary
