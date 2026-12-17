import ThermalCrystals.SharedTaggedHessianShellKinematics

/-! # The shell mode occupations from the anchor transfer residuals

`GibbsCell.shell_anchor_transfer` (canonical KMS transfer to vacant same-spin
anchors, averaged over the anchors of one count shell) turns a bound on the
mode-summed anchor transfer residuals into a bound on the shell mode occupation, and hence
into `TaggedShellTransfer`. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

open private spinWave from ThermalCrystals.SectorKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

theorem cutoffPlaneWave_spin (S : Lattice) (θ : C(Cell,ℝ)) (s : Fin 2) (k : Fin 3 → ℤ) :
    modeSpin s (cutoffPlaneWave S θ s k) := by
  filter_upwards [cutoffPlaneWave_ae S θ s k, planeWaveMode_ae S s k] with x h₁ h₂ hx
  rw [h₁, h₂]
  simp [sectorModeValue, spinWave, hx]

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3
local notation "Ferm" => FermionSpace S N

/-- The residual of the canonical transfer of one localized input `f` to one
same-spin anchor `g` on the count shell `j`, exactly as in
`GibbsCell.shell_anchor_transfer`: twice the Gibbs average over `Jt` of the
squared residual vector (anchor kinetic, input kinetic, energy, gate error
and Coulomb column terms) plus the reverse KMS heat term. -/
def GibbsCell.anchorResidual (B : GibbsCell M β l hl) (Jt : Finset ℕ) (f : Mode S)
    (hf : sectorMemH2 S (oneElectron S f)) (g : Mode S) (hg : sectorMemH2 S (oneElectron S g))
    (χ : WardPilot.Profile S) (j : ℕ) (lam : ℝ) (C : ℕ → Ferm) : ℝ :=
  let G := physicalShell S N χ.val j
  let u := B.fermionKet
  let gdom (t) := (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (u t) (B.graph t)).choose
  let gateError (t) := fermionKin S (G (u t)) (gdom t) - G (fermionKin S (u t) (B.graph t))
  let R (t : ℕ) := taggedReplacement S f (probeKinOp S g hg) N (G (u t)) -
    taggedReplacement S (probeKinOp S f hf) g N (G (u t)) +
    (lam:ℂ) • taggedReplacement S f g N (G (u t)) +
    taggedReplacement S f g N (gateError t) + C t
  let heat := (2*(∑' t, canonicalGibbs B.levels t *
      ‖(gatedReplacement S N f g χ.val ⟨shellGate j, (shellGate_smooth j).continuous⟩).adjoint
        (B.ψ t)‖^2)/(Real.exp 1*β)) * lam * Real.exp (-β*lam/4)
  2*(∑ t ∈ Jt, canonicalGibbs B.levels t * ‖R t‖^2) + heat

/-- The anchor-averaged transfer residual of one plane-wave mode `e` on the
count shell `j`, with `8·2^j` anchors per spin, at `lam = kin e` (zero for
the constant mode, whose kinetic weight vanishes). -/
def GibbsCell.shellModeResidual (B : GibbsCell M β l hl) (J : ℕ) (θ χ : WardPilot.Profile S) (j : ℕ)
    (g : Fin 2 → Fin (8*2^j) → Mode S) (hg : ∀ s k, sectorMemH2 S (oneElectron S (g s k)))
    (C : Fin 2 × (Fin 3 → ℤ) → Fin (8*2^j) → ℕ → Ferm) (e : Fin 2 × (Fin 3 → ℤ)) : ℝ :=
  if 0 < (Λ.supercell l hl).kin 0 e.2 then
    2 * ((((8*2^j : ℕ)) : ℝ)⁻¹ * ∑ k, B.anchorResidual (Finset.range J) (cutoffPlaneWave S θ.val e.1 e.2)
      (clipped_mode_graph S θ e.1 e.2) (g e.1 k) (hg e.1 k) χ j ((Λ.supercell l hl).kin 0 e.2) (C e k))
  else 0

theorem countProfile_plateau (S' : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S') :
    ∀ x ∈ countWindow S' y (a/2), (physicalCountProfile S' y ha).val x = 1 := by
  obtain ⟨_, L, _, left, _⟩ := BlobBudget.windowGate_lift S' y (by linarith : 0 ≤ 2*a) fit
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hx
  have hp' : p ∈ closedBall y (2*a) := closedBall_subset_closedBall (by linarith) hp
  have near : p ∈ closedBall y a := by
    rw [mem_closedBall] at hp ⊢; linarith
  change (physicalCountProfile S' y ha).val (greenProjection S' p) = 1
  rw [(countProfile_chart S' y ha L left (greenProjection S' p) 0).1,
    indicator_of_mem (mem_image_of_mem _ hp'), left p hp', ballCount_plateau y ha near]

/-- **Anchor transfer residual bound.** On the physical window
of every small radius `a` about every centre `y`, there are, for every count
shell `j` and spin `s`, `8·2^j` normalized same-spin `H²` anchors with
disjoint measurable supports in the window of radius `a` (the plateau of the
count profile), and Coulomb columns representing the replacement kernel of
the actual Coulomb potential on the shell-gated Gibbs columns, such that the
anchor-averaged canonical transfer residuals of the localized plane waves
`θ e_k` at `lam = kin k`, summed over all modes and all `2N+2` count shells,
are at most a constant plus a constant times the count-weighted kinetic
energy and count moment of the window of radius `2a`, uniformly in the
supercell, the centre and the truncation. -/
def ShellAnchorResidual (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∃ k : ℕ, ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ A₁ C₁ : ℝ, 0 ≤ C₁ ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∃ (g : (j : ℕ) → Fin 2 → Fin (8*2^j) → Lp ℂ 2 (spaceSpinMeasure (Λ.supercell l hl)))
        (hg : ∀ j s k, sectorMemH2 (Λ.supercell l hl) (oneElectron (Λ.supercell l hl) (g j s k)))
        (E : (j : ℕ) → Fin 2 → Fin (8*2^j) → Set Cell)
        (C : (j : ℕ) → Fin 2 × (Fin 3 → ℤ) → Fin (8*2^j) → ℕ → FermionSpace (Λ.supercell l hl) (M.q*l^3)),
        (∀ j s k, ‖g j s k‖ = 1 ∧ modeSpin s (g j s k) ∧ MeasurableSet (E j s k) ∧
          E j s k ⊆ countWindow (Λ.supercell l hl) y (a/2) ∧
          ∀ᵐ x ∂spaceSpinMeasure (Λ.supercell l hl), x.1 ∉ E j s k → g j s k x = 0) ∧
        (∀ j s, Pairwise fun i k => Disjoint (E j s i) (E j s k)) ∧
        (∀ j e k, ∀ t ∈ Finset.range J, ∀ i,
          inner ℂ (B.fermionKet i) (C j e k t) = replacementKernel (Λ.supercell l hl)
            (cutoffPlaneWave (Λ.supercell l hl)
              (physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos)).val e.1 e.2)
            (g j e.1 k) (coulomb M l hl B.green) (B.fermionKet i)
            (physicalShell (Λ.supercell l hl) (M.q*l^3) (physicalCountProfile (Λ.supercell l hl) y ha).val j
              (B.fermionKet t))) ∧
        (∀ j, Summable (B.shellModeResidual J (physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos))
          (physicalCountProfile (Λ.supercell l hl) y ha) j (g j) (hg j) (C j))) ∧
        ∑ j ∈ Finset.range (2*(M.q*l^3)+2), ∑' e, B.shellModeResidual J
            (physicalCountProfile (Λ.supercell l hl) y (div_pos ha four_pos))
            (physicalCountProfile (Λ.supercell l hl) y ha) j (g j) (hg j) (C j) e ≤
          A₁ + C₁ * ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
            (WardPilot.weightedKinetic (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y ha).val
                (physicalCountProfile (Λ.supercell l hl) y ha).val k (B.ψ t) +
              WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y a) (2*(k+2)+1) (B.ψ t))

/-! ## Splitting the residual into its physical terms -/

/-- Anchor families and Coulomb columns on one physical window: `8·2^j`
normalized same-spin `H²` anchors per shell and spin with disjoint supports
in the plateau window, and columns representing the Coulomb replacement
kernel on the shell-gated Gibbs columns. -/
structure ShellAnchorData (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a) (J : ℕ) where
  g : (j : ℕ) → Fin 2 → Fin (8*2^j) → Mode S
  hg : ∀ j s k, sectorMemH2 S (oneElectron S (g j s k))
  E : (j : ℕ) → Fin 2 → Fin (8*2^j) → Set Cell
  C : (j : ℕ) → Fin 2 × (Fin 3 → ℤ) → Fin (8*2^j) → ℕ → Ferm
  anchors : ∀ j s k, ‖g j s k‖ = 1 ∧ modeSpin s (g j s k) ∧ MeasurableSet (E j s k) ∧
    E j s k ⊆ countWindow S y (a/2) ∧ ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ E j s k → g j s k x = 0
  distinct : ∀ j s, Pairwise fun i k => Disjoint (E j s i) (E j s k)
  column : ∀ j e k, ∀ t ∈ Finset.range J, ∀ i,
    inner ℂ (B.fermionKet i) (C j e k t) = replacementKernel S
      (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
      (g j e.1 k) (coulomb M l hl B.green) (B.fermionKet i)
      (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t))

namespace ShellAnchorData
variable {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a} {J : ℕ}

/-- The four vector terms of the anchor transfer residual for shell `j`,
mode `e`, anchor `k` and column `t`:
`0` anchor kinetic `A(θe, K g)`, `1` cutoff commutator `kin·A(θe, g) - A(K(θe), g)`,
`2` gate error `A(θe, g)(K G - G K)u`, `3` Coulomb column. -/
def term (D : ShellAnchorData B y ha J) (m : Fin 4) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ))
    (k : Fin (8*2^j)) (t : ℕ) : Ferm :=
  let θ := physicalCountProfile S y (div_pos ha four_pos)
  let χ := physicalCountProfile S y ha
  let f := cutoffPlaneWave S θ.val e.1 e.2
  let hf := clipped_mode_graph S θ e.1 e.2
  let G := physicalShell S N χ.val j
  let u := B.fermionKet
  let gdom := (countMultiplier_graph S χ (shellGate j) (shellGate_smooth j) (u t) (B.graph t)).choose
  match m with
  | 0 => taggedReplacement S f (probeKinOp S (D.g j e.1 k) (D.hg j e.1 k)) N (G (u t))
  | 1 => (((Λ.supercell l hl).kin 0 e.2 : ℝ) : ℂ) • taggedReplacement S f (D.g j e.1 k) N (G (u t)) -
      taggedReplacement S (probeKinOp S f hf) (D.g j e.1 k) N (G (u t))
  | 2 => taggedReplacement S f (D.g j e.1 k) N
      (fermionKin S (G (u t)) gdom - G (fermionKin S (u t) (B.graph t)))
  | 3 => D.C j e k t

/-- The anchor-averaged Gibbs mode weight of one residual term. -/
def termMode (D : ShellAnchorData B y ha J) (m : Fin 4) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : ℝ :=
  if 0 < (Λ.supercell l hl).kin 0 e.2 then
    ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ k, ∑ t ∈ Finset.range J, canonicalGibbs B.levels t * ‖D.term m j e k t‖^2
  else 0

/-- The anchor-averaged reverse KMS heat term of one mode. -/
def heatMode (D : ShellAnchorData B y ha J) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) : ℝ :=
  if 0 < (Λ.supercell l hl).kin 0 e.2 then
    ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ k, (2*(∑' t, canonicalGibbs B.levels t *
      ‖(gatedReplacement S N (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
        (D.g j e.1 k) (physicalCountProfile S y ha).val
        ⟨shellGate j, (shellGate_smooth j).continuous⟩).adjoint (B.ψ t)‖^2)/(Real.exp 1*β)) *
      (Λ.supercell l hl).kin 0 e.2 * Real.exp (-β*(Λ.supercell l hl).kin 0 e.2/4)
  else 0

/-- The count-weighted kinetic energy and count moment of the window. -/
def windowCost (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a) (J k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
    (WardPilot.weightedKinetic S (physicalCountProfile S y ha).val (physicalCountProfile S y ha).val k (B.ψ t) +
      WardPilot.moment S (countWindow S y a) (2*(k+2)+1) (B.ψ t))

/-- A mode family summable on every shell with total over the `2N+2` shells
at most `A + C·windowCost`. -/
def ShellSumBound (n : ℕ) (F : ℕ → Fin 2 × (Fin 3 → ℤ) → ℝ) (A C W : ℝ) : Prop :=
  (∀ j, Summable (F j)) ∧ ∑ j ∈ Finset.range (2*n+2), ∑' e, F j e ≤ A + C * W

theorem residual_split (D : ShellAnchorData B y ha J) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) :
    B.shellModeResidual J (physicalCountProfile S y (div_pos ha four_pos)) (physicalCountProfile S y ha) j
        (D.g j) (D.hg j) (D.C j) e =
      (if 0 < (Λ.supercell l hl).kin 0 e.2 then ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ k, 2*(∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        ‖(D.term 0 j e k t + D.term 1 j e k t) + (D.term 2 j e k t + D.term 3 j e k t)‖^2) else 0) * 2 +
      2 * D.heatMode j e := by
  unfold GibbsCell.shellModeResidual heatMode
  split_ifs with hk
  · have : ∀ k t, D.term 0 j e k t + D.term 1 j e k t + (D.term 2 j e k t + D.term 3 j e k t) =
        taggedReplacement S (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
          (probeKinOp S (D.g j e.1 k) (D.hg j e.1 k)) N
          (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t)) -
        taggedReplacement S (probeKinOp S (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val
            e.1 e.2) (clipped_mode_graph S _ e.1 e.2)) (D.g j e.1 k) N
          (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t)) +
        (((Λ.supercell l hl).kin 0 e.2 : ℝ) : ℂ) • taggedReplacement S
          (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2) (D.g j e.1 k) N
          (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t)) +
        taggedReplacement S (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
          (D.g j e.1 k) N (fermionKin S (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t))
            (countMultiplier_graph S (physicalCountProfile S y ha) (shellGate j) (shellGate_smooth j)
              (B.fermionKet t) (B.graph t)).choose -
            physicalShell S N (physicalCountProfile S y ha).val j (fermionKin S (B.fermionKet t) (B.graph t))) +
        D.C j e k t := by
      intro k t; simp only [term]; abel
    simp only [this]
    unfold GibbsCell.anchorResidual
    dsimp only
    rw [Finset.sum_add_distrib]
    ring
  · simp

theorem norm_four_sq {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖(a+b)+(c+d)‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have h : ‖(a+b)+(c+d)‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
    calc _ ≤ ‖a+b‖ + ‖c+d‖ := norm_add_le _ _
      _ ≤ (‖a‖+‖b‖) + (‖c‖+‖d‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = _ := by ring
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖-‖b‖), sq_nonneg (‖a‖-‖c‖), sq_nonneg (‖a‖-‖d‖), sq_nonneg (‖b‖-‖c‖),
    sq_nonneg (‖b‖-‖d‖), sq_nonneg (‖c‖-‖d‖)]

theorem termMode_nonneg (D : ShellAnchorData B y ha J) (m : Fin 4) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) :
    0 ≤ D.termMode m j e := by
  unfold termMode
  split_ifs
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun t _ =>
      mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _))
  · exact le_rfl

/-- The squared-residual part of one mode is at most eight times the sum of
the four term weights. -/
theorem vector_part_le (D : ShellAnchorData B y ha J) (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) :
    let P := if 0 < (Λ.supercell l hl).kin 0 e.2 then ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ k, 2*(∑ t ∈ Finset.range J,
        canonicalGibbs B.levels t *
        ‖(D.term 0 j e k t + D.term 1 j e k t) + (D.term 2 j e k t + D.term 3 j e k t)‖^2) else 0
    0 ≤ P ∧ P ≤ 8 * (D.termMode 0 j e + D.termMode 1 j e + D.termMode 2 j e + D.termMode 3 j e) := by
  intro P
  unfold termMode
  dsimp only [P]
  split_ifs
  · have hc : (0:ℝ) ≤ ((8*2^j : ℕ) : ℝ)⁻¹ := by positivity
    constructor
    · exact mul_nonneg hc (Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun t _ => mul_nonneg (canonicalGibbs_pos _ _).le (sq_nonneg _)))
    · have each (k : Fin (8*2^j)) (t : ℕ) : canonicalGibbs B.levels t *
          ‖(D.term 0 j e k t + D.term 1 j e k t) + (D.term 2 j e k t + D.term 3 j e k t)‖^2 ≤
          4 * (canonicalGibbs B.levels t * ‖D.term 0 j e k t‖^2 + canonicalGibbs B.levels t * ‖D.term 1 j e k t‖^2 +
            canonicalGibbs B.levels t * ‖D.term 2 j e k t‖^2 + canonicalGibbs B.levels t * ‖D.term 3 j e k t‖^2) := by
        have := mul_le_mul_of_nonneg_left (norm_four_sq (D.term 0 j e k t) (D.term 1 j e k t)
          (D.term 2 j e k t) (D.term 3 j e k t)) (canonicalGibbs_pos B.levels t).le
        linarith
      let c : ℝ := ((8*2^j : ℕ) : ℝ)⁻¹
      let X (m : Fin 4) (k : Fin (8*2^j)) (t : ℕ) := canonicalGibbs B.levels t * ‖D.term m j e k t‖^2
      have sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t (_ : t ∈ Finset.range J) => each k t)
          (show (0:ℝ) ≤ 2 by norm_num)
      refine (mul_le_mul_of_nonneg_left sum hc).trans (le_of_eq ?_)
      have e1 : (∑ k, 2 * ∑ t ∈ Finset.range J, 4 * (X 0 k t + X 1 k t + X 2 k t + X 3 k t)) =
          8 * ((∑ k, ∑ t ∈ Finset.range J, X 0 k t) + (∑ k, ∑ t ∈ Finset.range J, X 1 k t) +
            (∑ k, ∑ t ∈ Finset.range J, X 2 k t) + (∑ k, ∑ t ∈ Finset.range J, X 3 k t)) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib]; ring
      change c * (∑ k, 2 * ∑ t ∈ Finset.range J, 4 * (X 0 k t + X 1 k t + X 2 k t + X 3 k t)) = _
      rw [e1]
      ring
  · simp

end ShellAnchorData

end ThermalCrystals.PhysicalBoundary
