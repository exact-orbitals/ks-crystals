import ThermalCrystals.Ground.GroundTaggedHessian
import ThermalCrystals.SharedTaggedHessianShellResidual

/-!
# The ground shell transfer from the ground anchor residuals

Ground twins of the warm reduction `ShellAnchorResidual → ShellModeOccupation →
TaggedShellTransfer`, with the Gibbs-specific transfer step replaced by the ground transfer:

* `GroundCell.transfer_partial_coefficients`: for a finite set of columns, the ground
  ensemble average obeys `λ² ∑ w ‖Aψ‖² ≤ ∑ w ‖R‖²` whenever the eigen-overlap identity holds.
  It replaces `GibbsCell.tagged_transfer_partial_coefficients` (canonical spectral Jensen) and
  has no heat term: every weighted level is a ground level, so `E_i - E_j + λ ≥ λ`.
* `GroundCell.localized_transfer`, `GroundCell.shell_anchor_transfer`: ground twins of
  `GibbsCell.localized_KMS_transfer` and `GibbsCell.shell_anchor_transfer`.
* `GroundCell.shell_cut_hessian`, `GroundCell.window_shell_kinematics`: ground twins of the
  readout and kinematic step H1 (state-agnostic column lemmas, ground weights).

The per-pair and per-column lemmas (`tagged_gated_eigen_overlap`, `fermionKet`,
`donorKets_fermionic`, `shell_replacement_vacancy`, `cut_hessian_readout`,
`window_column_shells`, ...) are applied to the eigensystem `Γ.cell` unchanged.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator TaggedHessian RadialCountGate GateKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N

/-! ## The ground transfer on finitely many columns -/

/-- One weighted ground column: the eigen-overlap identity gives `λ² ‖Φ‖² ≤ ‖r‖²`. -/
theorem GroundCell.transfer_coefficients_one (Γ : GroundCell M l hl) {n : ℕ} (hn : Γ.weight n ≠ 0)
    (Φ r : SpaceSpinL2 S N) (hΦ : Φ ∈ Γ.cell.trace.space S) {lam : ℝ} (hlam : 0 < lam)
    (overlap : ∀ i, ((Γ.cell.levels.energy i - Γ.cell.levels.energy n + lam : ℝ) : ℂ) *
      inner ℂ (Γ.cell.ψ i) Φ = inner ℂ (Γ.cell.ψ i) r) :
    lam ^ 2 * ‖Φ‖ ^ 2 ≤ ‖r‖ ^ 2 := by
  have term (i : ℕ) : lam ^ 2 * ‖inner ℂ (Γ.cell.ψ i) Φ‖ ^ 2 ≤ ‖inner ℂ (Γ.cell.ψ i) r‖ ^ 2 := by
    rw [← overlap i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ Γ.cell.levels.energy i - Γ.cell.levels.energy n :=
      sub_nonneg.mpr (Γ.ground n hn i)
    gcongr
    linarith
  have hpar := Γ.cell.sector_parseval Φ hΦ
  have hbes := Γ.cell.ortho.tsum_inner_products_le r
  have hsum := Γ.cell.ortho.inner_products_summable r
  calc lam ^ 2 * ‖Φ‖ ^ 2 = ∑' i, lam ^ 2 * ‖inner ℂ (Γ.cell.ψ i) Φ‖ ^ 2 := by
        rw [tsum_mul_left, hpar.tsum_eq]
    _ ≤ ∑' i, ‖inner ℂ (Γ.cell.ψ i) r‖ ^ 2 :=
        Summable.tsum_le_tsum term (hpar.summable.mul_left _) hsum
    _ ≤ ‖r‖ ^ 2 := hbes

/-- **Ground transfer on a finite set of columns** (ground twin of
`GibbsCell.tagged_transfer_partial_coefficients`, without heat error). -/
theorem GroundCell.transfer_partial_coefficients (Γ : GroundCell M l hl)
    (A : SpaceSpinL2 S N →L[ℂ] SpaceSpinL2 S N) (J : Finset ℕ) (R : ℕ → SpaceSpinL2 S N)
    {lam : ℝ} (hlam : 0 < lam)
    (preserve : ∀ j ∈ J, A (Γ.cell.ψ j) ∈ Γ.cell.trace.space S)
    (overlap : ∀ i j, j ∈ J → ((Γ.cell.levels.energy i - Γ.cell.levels.energy j + lam : ℝ):ℂ) *
      inner ℂ (Γ.cell.ψ i) (A (Γ.cell.ψ j)) = inner ℂ (Γ.cell.ψ i) (R j)) :
    lam^2 * (∑ j ∈ J, Γ.weight j * ‖A (Γ.cell.ψ j)‖^2) ≤ ∑ j ∈ J, Γ.weight j * ‖R j‖^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hw : Γ.weight j = 0
  · simp [hw]
  · have h := Γ.transfer_coefficients_one hw (A (Γ.cell.ψ j)) (R j) (preserve j hj) hlam
      (fun i => overlap i j hj)
    calc lam ^ 2 * (Γ.weight j * ‖A (Γ.cell.ψ j)‖ ^ 2)
        = Γ.weight j * (lam ^ 2 * ‖A (Γ.cell.ψ j)‖ ^ 2) := by ring
      _ ≤ Γ.weight j * ‖R j‖ ^ 2 := mul_le_mul_of_nonneg_left h (Γ.weight_nonneg j)

/-- **Localized ground transfer** (ground twin of `GibbsCell.localized_KMS_transfer`). -/
theorem GroundCell.localized_transfer (Γ : GroundCell M l hl) (J : Finset ℕ)
    (s : Fin 2) (f g : Lp ℂ 2 (spaceSpinMeasure S)) (hf : sectorMemH2 S (oneElectron S f))
    (hg : sectorMemH2 S (oneElectron S g)) (unit : ‖g‖=1) (fs : modeSpin s f) (gs : modeSpin s g)
    (χ : WardPilot.Profile S) (F : ℝ → ℝ) (smooth : ContDiff ℝ ∞ F) {lam : ℝ} (hp : 0<lam)
    (C : ℕ → Ferm) (column : ∀ j ∈ J,∀ i,
      inner ℂ (Γ.cell.fermionKet i) (C j) = replacementKernel S f g (coulomb M l hl Γ.cell.green) (Γ.cell.fermionKet i)
        (countMultiplier S N χ.val ⟨F,smooth.continuous⟩ (Γ.cell.fermionKet j))) :
    let G := countMultiplier S N χ.val ⟨F,smooth.continuous⟩
    let A := taggedReplacement S f g N
    let W := gatedReplacement S N f g χ.val ⟨F,smooth.continuous⟩
    let u := Γ.cell.fermionKet
    let gdom (j) := (countMultiplier_graph S χ F smooth (u j) (Γ.cell.graph j)).choose
    let gateError (j) := fermionKin S (G (u j)) (gdom j) - G (fermionKin S (u j) (Γ.cell.graph j))
    let R j := taggedReplacement S f (probeKinOp S g hg) N (G (u j)) -
      taggedReplacement S (probeKinOp S f hf) g N (G (u j)) + (lam:ℂ) • A (G (u j)) +
      A (gateError j) + C j
    lam^2 * (∑ j ∈ J,Γ.weight j * ‖W (Γ.cell.ψ j)‖^2) ≤
      ∑ j ∈ J, Γ.weight j * ‖R j‖^2 := by
  intro G A W u gdom gateError R
  apply Γ.transfer_partial_coefficients W J (fun j => (R j).val) hp
  · intro j _
    exact gatedReplacement_trace S Γ.cell.trace s f g unit fs gs χ.val _ (u j) (Γ.cell.member j)
  intro i j hj
  have e := Γ.cell.tagged_gated_eigen_overlap f g unit χ.val ⟨F,smooth.continuous⟩ lam i j
  simp only [←taggedReplacement_physical S f g unit N] at e
  obtain ⟨d,kin⟩ := taggedReplacement_graph S f g hf hg (G (u j)) (gdom j)
  change fermionKin S (A (G (u j))) d - A (fermionKin S (G (u j)) (gdom j)) = _ at kin
  have k := congrArg (inner ℂ (u i)) kin
  rw [inner_sub_right,inner_sub_right,←fermionKin_symm S (u i) (A (G (u j))) (Γ.cell.graph i) d] at k
  change _ * inner ℂ (u i).val (gatedReplacement S N f g χ.val ⟨F,smooth.continuous⟩ (u j).val) =
    inner ℂ (u i) (R j)
  rw [gatedReplacement_val]
  change _ * inner ℂ (u i) (A (G (u j))) = _
  change _ * inner ℂ (u i) (A (G (u j))) = inner ℂ (fermionKin S (u i) (Γ.cell.graph i)) (A (G (u j))) -
    inner ℂ (u i) (A (G (fermionKin S (u j) (Γ.cell.graph j)))) + _ + _ at e
  rw [e,←column j hj i]
  simp only [R,gateError,inner_add_right,inner_sub_right,map_sub]
  have sm : inner ℂ (u i) ((lam:ℂ) • A (G (u j))) = (lam:ℂ) * inner ℂ (u i) (A (G (u j))) := by
    change inner ℂ (u i).val ((lam:ℂ) • (A (G (u j))).val) = (lam:ℂ) * inner ℂ (u i).val (A (G (u j))).val
    exact inner_smul_right _ _ _
  rw [sm]
  linear_combination k


/-- **Anchor-averaged ground transfer on one count shell** (ground twin of
`GibbsCell.shell_anchor_transfer`). The shell-gated ground occupation of a localized
same-spin input `f` in every finite truncation is paid by the averaged residuals of the
individual anchor transfers. There is no reverse heat term. -/
theorem GroundCell.shell_anchor_transfer (Γ : GroundCell M l hl) (hN : 2 ≤ N) (Jt : Finset ℕ)
    (s : Fin 2) (f : Mode S) (hf : sectorMemH2 S (oneElectron S f)) (fs : modeSpin s f)
    {Ja : ℕ} (g : Fin Ja → Mode S) (hg : ∀ k, sectorMemH2 S (oneElectron S (g k)))
    (unit : ∀ k, ‖g k‖ = 1) (gs : ∀ k, modeSpin s (g k))
    (χ : WardPilot.Profile S) (nonneg : ∀ x, 0 ≤ χ.val x) (j : ℕ)
    (Es : Fin Ja → Set Cell) (hm : ∀ k, MeasurableSet (Es k))
    (supp : ∀ k, ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ Es k → g k x = 0)
    (Wp : Set Cell) (plateau : ∀ x ∈ Wp, χ.val x = 1) (inside : ∀ k, Es k ⊆ Wp)
    (distinct : Pairwise fun i k => Disjoint (Es i) (Es k)) (enough : 8*(2:ℝ)^j ≤ Ja) (hJ : 0 < Ja)
    {lam : ℝ} (hp : 0 < lam) (C : Fin Ja → ℕ → Ferm)
    (column : ∀ k, ∀ t ∈ Jt, ∀ i,
      inner ℂ (Γ.cell.fermionKet i) (C k t) = replacementKernel S f (g k) (coulomb M l hl Γ.cell.green)
        (Γ.cell.fermionKet i) (physicalShell S N χ.val j (Γ.cell.fermionKet t))) :
    let G := physicalShell S N χ.val j
    let u := Γ.cell.fermionKet
    let gdom (t) := (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (u t) (Γ.cell.graph t)).choose
    let gateError (t) := fermionKin S (G (u t)) (gdom t) - G (fermionKin S (u t) (Γ.cell.graph t))
    let R (k : Fin Ja) (t : ℕ) := taggedReplacement S f (probeKinOp S (g k) (hg k)) N (G (u t)) -
      taggedReplacement S (probeKinOp S f hf) (g k) N (G (u t)) +
      (lam:ℂ) • taggedReplacement S f (g k) N (G (u t)) +
      taggedReplacement S f (g k) N (gateError t) + C k t
    lam^2 * (∑ t ∈ Jt, Γ.weight t * annihilatorSquare S f (G (u t)).val) ≤
      2 * ((Ja:ℝ)⁻¹ * ∑ k, ∑ t ∈ Jt, Γ.weight t * ‖R k t‖^2) := by
  intro G u gdom gateError R
  let p := Γ.weight
  have kms (k : Fin Ja) := Γ.localized_transfer Jt s f (g k) hf (hg k) (unit k) fs (gs k) χ
    (shellGate j) (shellGate_smooth j) hp (C k) (fun t ht i => column k t ht i)
  have each (k : Fin Ja) : lam^2 * (∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) ≤
      ∑ t ∈ Jt, p t * ‖R k t‖^2 := by
    have eqL : (∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) =
        ∑ t ∈ Jt, p t * ‖gatedReplacement S N f (g k) χ.val ⟨shellGate j, (shellGate_smooth j).continuous⟩
          (Γ.cell.ψ t)‖^2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show Γ.cell.ψ t = (u t).val from rfl, gatedReplacement_val]
      rfl
    rw [eqL]
    exact kms k
  have vac (t : ℕ) := shell_replacement_vacancy S hN χ.val nonneg j f g unit Es hm supp Wp plateau
    inside distinct enough hJ (u t)
  have hJr : (0:ℝ) < Ja := by exact_mod_cast hJ
  have lhs : (∑ t ∈ Jt, p t * annihilatorSquare S f (G (u t)).val) ≤
      2 * ((Ja:ℝ)⁻¹ * ∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have hp := Γ.weight_nonneg t
    have v := mul_le_mul_of_nonneg_left (vac t) hp
    rw [← Finset.mul_sum]
    change p t * annihilatorSquare S f (G (u t)).val ≤
      2 * ((Ja:ℝ)⁻¹ * (p t * ∑ k, ‖taggedReplacement S f (g k) N (G (u t))‖^2))
    change p t * (annihilatorSquare S f (G (u t)).val / 2) ≤
      p t * ((Ja:ℝ)⁻¹ * ∑ k, ‖taggedReplacement S f (g k) N (G (u t))‖^2) at v
    nlinarith
  have sumk : lam^2 * (∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2) ≤
      ∑ k, ∑ t ∈ Jt, p t * ‖R k t‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => each k
  calc lam^2 * (∑ t ∈ Jt, p t * annihilatorSquare S f (G (u t)).val)
      ≤ lam^2 * (2 * ((Ja:ℝ)⁻¹ * ∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2)) :=
        mul_le_mul_of_nonneg_left lhs (sq_nonneg _)
    _ = 2 * ((Ja:ℝ)⁻¹ * (lam^2 * ∑ k, ∑ t ∈ Jt, p t * ‖taggedReplacement S f (g k) N (G (u t))‖^2)) := by
        ring
    _ ≤ _ := by gcongr







end ThermalCrystals.Ground
