import ThermalCrystals.SharedTaggedHessianHeatKinetic

/-! # `TaggedShellTransfer` from the shell-anchor terms with the wide cost

The statement `TaggedShellTransfer` is unchanged. It asks, at every small
radius `b`, for some core window of positive mass whose Hessian is paid by
the cost of the count profile of radius `b`. Here the shells, anchors and
cutoffs are built at the internal radius `a = b/2`, and the residual terms
may be paid by `wideCost` at `a`, which is exactly the cost of the count
profile of radius `b`. The core is `collarWindow S (b/32)`.

This is what the gate error term needs: the gate commutator of the count
shell of radius `a` lives on the support window of radius `2a`, and the
active tag count there is dominated by the count profile of radius `2a`
(see `SharedTaggedHessianGateTerm.lean`). -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

open ShellAnchorData

/-- Per window: the four residual term bounds and the heat bound give the
total anchor residual bound, for one window
and any cost value `W`. -/
theorem ShellAnchorData.residual_total {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a} {J : ℕ}
    (D : ShellAnchorData B y ha J) {A C W : ℝ}
    (terms : ∀ m, ShellSumBound N (D.termMode m) A C W) (heat : ShellSumBound N D.heatMode A C W) :
    (∀ j, Summable (B.shellModeResidual J (physicalCountProfile S y (div_pos ha four_pos))
      (physicalCountProfile S y ha) j (D.g j) (D.hg j) (D.C j))) ∧
    ∑ j ∈ Finset.range (2*N+2), ∑' e, B.shellModeResidual J (physicalCountProfile S y (div_pos ha four_pos))
      (physicalCountProfile S y ha) j (D.g j) (D.hg j) (D.C j) e ≤ 66*A + 66*C*W := by
  obtain ⟨hsum, htot⟩ := heat
  let P (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) := if 0 < (Λ.supercell l hl).kin 0 e.2 then
    ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ k, 2*(∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
      ‖(D.term 0 j e k t + D.term 1 j e k t) + (D.term 2 j e k t + D.term 3 j e k t)‖^2) else 0
  let Tm (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) :=
    D.termMode 0 j e + D.termMode 1 j e + D.termMode 2 j e + D.termMode 3 j e
  have sTm (j : ℕ) : Summable (Tm j) :=
    ((((terms 0).1 j).add ((terms 1).1 j)).add ((terms 2).1 j)).add ((terms 3).1 j)
  have sP (j : ℕ) : Summable (P j) :=
    Summable.of_nonneg_of_le (fun e => (vector_part_le D j e).1) (fun e => (vector_part_le D j e).2)
      ((sTm j).mul_left 8)
  have eq (j : ℕ) : B.shellModeResidual J (physicalCountProfile S y (div_pos ha four_pos))
      (physicalCountProfile S y ha) j (D.g j) (D.hg j) (D.C j) = fun e => P j e * 2 + 2 * D.heatMode j e :=
    funext fun e => residual_split D j e
  have sR (j : ℕ) := ((sP j).mul_right 2).add ((hsum j).mul_left 2)
  refine ⟨fun j => by rw [eq j]; exact sR j, ?_⟩
  have each (j : ℕ) : (∑' e, B.shellModeResidual J (physicalCountProfile S y (div_pos ha four_pos))
      (physicalCountProfile S y ha) j (D.g j) (D.hg j) (D.C j) e) ≤
      16 * (∑' e, D.termMode 0 j e + ∑' e, D.termMode 1 j e + ∑' e, D.termMode 2 j e +
        ∑' e, D.termMode 3 j e) + 2 * ∑' e, D.heatMode j e := by
    rw [eq j, Summable.tsum_add ((sP j).mul_right 2) ((hsum j).mul_left 2), tsum_mul_right, tsum_mul_left]
    have hP : (∑' e, P j e) ≤ 8 * ∑' e, Tm j e := by
      rw [← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun e => (vector_part_le D j e).2) (sP j) ((sTm j).mul_left 8)
    have hT : (∑' e, Tm j e) = ∑' e, D.termMode 0 j e + ∑' e, D.termMode 1 j e + ∑' e, D.termMode 2 j e +
        ∑' e, D.termMode 3 j e := by
      simp only [Tm]
      rw [Summable.tsum_add ((((terms 0).1 j).add ((terms 1).1 j)).add ((terms 2).1 j)) ((terms 3).1 j),
        Summable.tsum_add (((terms 0).1 j).add ((terms 1).1 j)) ((terms 2).1 j),
        Summable.tsum_add ((terms 0).1 j) ((terms 1).1 j)]
    linarith
  have total := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2*(M.q*l^3)+2)) => each j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  have t0 := (terms 0).2
  have t1 := (terms 1).2
  have t2 := (terms 2).2
  have t3 := (terms 3).2
  linarith

/-- Per window and mode: the canonical vacancy-averaged KMS transfer
(`GibbsCell.shell_anchor_transfer`) bounds the kinetic-squared shell mode
occupation by the anchor residual. -/
theorem ShellAnchorData.mode_le_residual {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a} {J : ℕ}
    (D : ShellAnchorData B y ha J) (fit : 2*a < greenInjectivityRadius S) (hN : 2 ≤ N)
    (j : ℕ) (e : Fin 2 × (Fin 3 → ℤ)) :
    (Λ.supercell l hl).kin 0 e.2 ^ 2 * (∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        annihilatorSquare S (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
          (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t)).val) ≤
      B.shellModeResidual J (physicalCountProfile S y (div_pos ha four_pos)) (physicalCountProfile S y ha) j
        (D.g j) (D.hg j) (D.C j) e := by
  let θ := physicalCountProfile S y (div_pos ha four_pos)
  let χ := physicalCountProfile S y ha
  have χr (x : Cell) := (countProfile_le_window S y ha fit x).1
  rw [GibbsCell.shellModeResidual]
  split_ifs with hk
  · have hJ : 0 < 8*2^j := by positivity
    exact B.shell_anchor_transfer hN (Finset.range J) e.1 (cutoffPlaneWave S θ.val e.1 e.2)
      (clipped_mode_graph S θ e.1 e.2) (cutoffPlaneWave_spin _ _ _ _) (D.g j e.1) (D.hg j e.1)
      (fun k => (D.anchors j e.1 k).1) (fun k => (D.anchors j e.1 k).2.1) χ (fun x => (χr x).1) j (D.E j e.1)
      (fun k => (D.anchors j e.1 k).2.2.1) (fun k => (D.anchors j e.1 k).2.2.2.2)
      (countWindow S y (a/2)) (countProfile_plateau _ y ha fit)
      (fun k => (D.anchors j e.1 k).2.2.2.1) (D.distinct j e.1) (by push_cast; exact le_refl _) hJ hk
      (D.C j e) (D.column j e)
  · have h0 : (Λ.supercell l hl).kin 0 e.2 = 0 := le_antisymm (not_lt.mp hk) (kin_nonneg _ _ _)
    rw [h0]; simp

/-- Per window: H1 and the cut-Hessian readout turn shell mode occupation
bounds into the core window Hessian bound. -/
theorem GibbsCell.window_of_modes (B : GibbsCell M β l hl) (hN : 1 ≤ N) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) {Bθ : ℝ} (hBθ : 0 ≤ Bθ)
    (bound : ∀ (x : Phys) (j : Fin 3), |axisDeriv (ballCount y (a/4)) j x| ≤ Bθ ∧
      |axisDeriv (axisDeriv (ballCount y (a/4)) j) j x| ≤ Bθ) (k J : ℕ)
    (T : ℕ → Fin 2 × (Fin 3 → ℤ) → ℝ) (sT : ∀ j, Summable (T j))
    (modes : ∀ j e, (Λ.supercell l hl).kin 0 e.2 ^ 2 * (∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        annihilatorSquare S (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
          (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t)).val) ≤ T j e) :
    windowHessian S (Finset.range J) (canonicalGibbs B.levels) B.ψ (collarWindow S (a/16)) (greenProjection S y) ≤
      36 * ∑ j ∈ Finset.range (2*N+2), ∑' e, T j e + 105 * Bθ^2 * windowCost B y ha J k := by
  have ha4 : 0 < a/4 := by positivity
  have kin := B.window_shell_kinematics hN y ha fit hBθ bound k J
  have shells : ∀ j, (∑ t ∈ Finset.range J, canonicalGibbs B.levels t * (((M.q*l^3:ℕ):ℝ) * ∑ e,
      ‖WardPilot.second (Λ.supercell l hl) (mult (Λ.supercell l hl) (SharedWard.tagCut ⟨0, hN⟩
        (physicalCountProfile (Λ.supercell l hl) y ha4).val)
        (physicalShell (Λ.supercell l hl) (M.q*l^3) (physicalCountProfile (Λ.supercell l hl) y ha).val j
          (B.fermionKet t)).val) ⟨0, hN⟩ e‖^2)) ≤ 12 * ∑' e, T j e := fun j =>
    B.shell_cut_hessian hN (Finset.range J) (physicalCountProfile (Λ.supercell l hl) y ha4)
      (physicalCountProfile (Λ.supercell l hl) y ha) j (T j) (sT j) (modes j)
  have sum_shells := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2*(M.q*l^3)+2)) => shells j
  rw [← Finset.mul_sum] at sum_shells
  change _ ≤ 3 * _ + 105 * Bθ^2 * windowCost B y ha J k at kin
  linarith

theorem physicalCountProfile_congr (S' : Lattice) (y : Phys) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a = b) :
    physicalCountProfile S' y ha = physicalCountProfile S' y hb := by
  subst h; rfl

/-- The wide cost at radius `b/2` is the cost of the count profile of radius `b`. -/
theorem wideCost_half (B : GibbsCell M β l hl) (y : Phys) {b : ℝ} (hb : 0 < b) (J k : ℕ) :
    ShellAnchorData.wideCost B y (half_pos hb) J k =
      ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        (WardPilot.weightedKinetic S (physicalCountProfile S y hb).val (physicalCountProfile S y hb).val k (B.ψ t) +
          WardPilot.moment S (countWindow S y b) (2*(k+2)+1) (B.ψ t)) := by
  unfold ShellAnchorData.wideCost
  rw [physicalCountProfile_congr S y (mul_pos two_pos (half_pos hb)) hb (by ring),
    show 2*(b/2) = b by ring]

/-- **`TaggedShellTransfer` from the shell-anchor terms with the wide cost.**
The statement of `TaggedShellTransfer` is unchanged: at radius `b` the
internal shells, anchors and cutoffs use radius `b/2`, the core is
`collarWindow S (b/32)`, and the wide cost at `b/2` is the cost of radius `b`. -/
theorem taggedShellTransfer_of_wideTerms (T : ShellAnchorTermsAt Λ M β wideCost) :
    TaggedShellTransfer Λ M β := by
  obtain ⟨k, a₀, ha₀, T⟩ := T
  refine ⟨k, 2*a₀, by positivity, fun b hb hle => ?_⟩
  have ha : 0 < b/2 := half_pos hb
  obtain ⟨A, C, hC, ev⟩ := T (b/2) ha (by linarith)
  have ha4 : 0 < b/2/4 := by positivity
  obtain ⟨Bθ, hBθ, bnd⟩ := ballCount_derivative_bound ha4
  have hBθ0 : 0 ≤ Bθ := by linarith
  let A' := max A 0
  let C' := C + 30 * Bθ^2
  have hC' : 0 ≤ C' := by positivity
  have hb32 : 0 < 2*(b/2/16) := by positivity
  refine ⟨∫ x, ballCount (0:Phys) (2*(b/2/16)) x, 36*(66*A'), 36*(66*C') + 105*Bθ^2,
    ballCount_pos_mass hb32, by positivity, ?_⟩
  filter_upwards [ev, eventually_fit Λ (show 0 < 2*(2*(b/2)) by positivity), eventually_ge_atTop 2]
    with l hev hfit hl2 hl B
  have fitW := hfit hl
  have fit : 2*(b/2) < greenInjectivityRadius (Λ.supercell l hl) := by linarith
  have fit0 : 2*(2*(b/2/16)) < greenInjectivityRadius (Λ.supercell l hl) := by linarith
  obtain ⟨mcol, rcol, icol, _⟩ := collarWindow_props (Λ.supercell l hl) (show 0 < b/2/16 by positivity) fit0
  have hN1 : 1 ≤ M.q*l^3 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero M.q_pos.ne' (by positivity))
  have hN : 2 ≤ M.q*l^3 := by
    have h1 : 1 ≤ M.q := M.q_pos
    have h2 : 8 ≤ l^3 := by
      calc 8 = 2^3 := by norm_num
        _ ≤ l^3 := Nat.pow_le_pow_left hl2 3
    nlinarith
  refine ⟨collarWindow (Λ.supercell l hl) (b/2/16), mcol, rcol, by rw [icol], fun J y => ?_⟩
  obtain ⟨D, terms, heat⟩ := hev hl B y J
  have hW : 0 ≤ wideCost l hl B y (b/2) ha J k := wideCost_nonneg B y ha fitW J k
  have hn : 0 ≤ windowCost B y ha J k := windowCost_nonneg B y ha fit J k
  have nw := windowCost_le_wide B y ha fitW J k
  have all : ∀ m, ShellSumBound (M.q*l^3) (D.termMode m) A' C' (wideCost l hl B y (b/2) ha J k) := by
    intro m
    by_cases hm : m = 1
    · subst hm
      have h := D.cutoff_term_bound fit hBθ0 (bnd y) k
      refine ⟨h.1, h.2.trans ?_⟩
      change 0 + 30 * Bθ^2 * windowCost B y ha J k ≤ A' + C' * ShellAnchorData.wideCost B y ha J k
      have : 0 ≤ A' := le_max_right _ _
      have : 0 ≤ C * ShellAnchorData.wideCost B y ha J k := mul_nonneg hC hW
      have : 30 * Bθ^2 * windowCost B y ha J k ≤ 30 * Bθ^2 * ShellAnchorData.wideCost B y ha J k :=
        mul_le_mul_of_nonneg_left nw (by positivity)
      dsimp only [C']; nlinarith
    · exact (terms m hm).mono (le_max_left _ _) (le_add_of_nonneg_right (by positivity)) hW
  have heat' : ShellSumBound (M.q*l^3) D.heatMode A' C' (wideCost l hl B y (b/2) ha J k) :=
    heat.mono (le_max_left _ _) (le_add_of_nonneg_right (by positivity)) hW
  obtain ⟨sR, tR⟩ := D.residual_total all heat'
  have modes := D.mode_le_residual fit hN
  have win := B.window_of_modes hN1 y ha fit hBθ0 (bnd y) k J _ sR modes
  have hw : ShellAnchorData.wideCost B y ha J k = _ := wideCost_half B y hb J k
  change _ ≤ 36 * (66*A') + (36 * (66*C') + 105*Bθ^2) * (∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
        (WardPilot.weightedKinetic (Λ.supercell l hl) (physicalCountProfile (Λ.supercell l hl) y hb).val
            (physicalCountProfile (Λ.supercell l hl) y hb).val k (B.ψ t) +
          WardPilot.moment (Λ.supercell l hl) (countWindow (Λ.supercell l hl) y b) (2*(k+2)+1) (B.ψ t)))
  rw [← hw]
  change _ ≤ 66*A' + 66*C' * ShellAnchorData.wideCost B y ha J k at tR
  have : 105 * Bθ^2 * windowCost B y ha J k ≤ 105 * Bθ^2 * ShellAnchorData.wideCost B y ha J k :=
    mul_le_mul_of_nonneg_left nw (by positivity)
  nlinarith

/-- **`TaggedShellTransfer` from the gate and Coulomb terms with the wide
cost.** The anchor kinetic and reverse heat terms are discharged. -/
theorem taggedShellTransfer_of_wide_gate_coulomb {k : ℕ} (h2 : GateErrorTerm Λ M β wideCost k)
    (h3 : CoulombColumnTerm Λ M β wideCost k) : TaggedShellTransfer Λ M β :=
  taggedShellTransfer_of_wideTerms (shellAnchorTermsAt_of_split (fun _ ha => wideCost_eventually_nonneg ha)
    (anchorKineticTerm_wide k) h2 h3 (reverseHeatTerm _ k))

end ThermalCrystals.PhysicalBoundary
