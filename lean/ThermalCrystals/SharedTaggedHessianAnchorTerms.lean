import ThermalCrystals.SharedTaggedHessianCutoffResidual
import ThermalCrystals.SharedTaggedHessianAnchors

/-! # The remaining shell-anchor terms, one statement each

The shell-anchor estimate asks for one anchor choice that bounds four
residual terms at once. Here the anchors are separated from the Coulomb
columns (`ShellAnchors`), the anchor existence is proved from
`physical_anchor_family`, and each term becomes its own Prop quantified over
every admissible anchor choice:

* `AnchorKineticTerm` (term `0`),
* `GateErrorTerm` (term `2`),
* `CoulombColumnTerm` (term `3`, which also supplies the columns),
* `ReverseHeatTerm` (the reverse KMS heat).

The cost functional is a parameter (`ShellCost`): `narrowCost` is the
`windowCost` for the count profile of radius `a`; `wideCost` is the same functional
for the count profile of radius `2a`. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.PhysicalBoundary
open TaggedHessian PhysicalSpectator RadialCountGate GateKinetic

private abbrev Mode (S : Lattice) := Lp ℂ 2 (spaceSpinMeasure S)
private instance (site : Lattice) (n : ℕ) : CompleteSpace (FermionSpace site n) :=
  (fermionSpace_isClosed site n).completeSpace_coe

/-! ## Window geometry of the count profiles -/

section Geometry

theorem countProfile_le_window (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) :
    (physicalCountProfile S y ha).val x ∈ Icc (0:ℝ) 1 ∧
      (physicalCountProfile S y ha).val x ≤ (countWindow S y a).indicator 1 x := by
  obtain ⟨_, L, _, left, _⟩ := BlobBudget.windowGate_lift S y (by linarith : 0 ≤ 2*a) fit
  rw [(countProfile_chart S y ha L left x 0).1]
  by_cases m : x ∈ greenProjection S '' closedBall y (2*a)
  · rw [indicator_of_mem m, indicator_of_mem (show x ∈ countWindow S y a from m)]
    exact ⟨ballCount_range _ _ _, (ballCount_range _ _ _).2⟩
  · rw [indicator_of_notMem m, indicator_of_notMem (show x ∉ countWindow S y a from m)]
    exact ⟨⟨le_rfl, zero_le_one⟩, le_rfl⟩

theorem countWindow_mono (S : Lattice) (y : Phys) {a b : ℝ} (h : a ≤ b) :
    countWindow S y a ⊆ countWindow S y b :=
  image_mono (closedBall_subset_closedBall (by linarith))

/-- The wide profile of radius `2a` is one on the support window of the
profile of radius `a`. -/
theorem wideProfile_plateau (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*(2*a) < greenInjectivityRadius S) :
    ∀ x ∈ countWindow S y a, (physicalCountProfile S y (mul_pos two_pos ha)).val x = 1 := by
  intro x hx
  apply countProfile_plateau S y (mul_pos two_pos ha) fit
  rwa [show 2*a/2 = a by ring]

/-- The cutoff profile of radius `a/4` is below the count profile of radius `a`. -/
theorem cutoff_le_profile (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (x : Cell) :
    (physicalCountProfile S y (div_pos ha four_pos)).val x ≤ (physicalCountProfile S y ha).val x ∧
    ((physicalCountProfile S y (div_pos ha four_pos)).val x ≠ 0 →
      (physicalCountProfile S y ha).val x = 1) := by
  have fit4 : 2*(a/4) < greenInjectivityRadius S := by linarith
  obtain ⟨r1, h1⟩ := countProfile_le_window S y (div_pos ha four_pos) fit4 x
  have one : x ∈ countWindow S y (a/4) → (physicalCountProfile S y ha).val x = 1 := fun hx =>
    countProfile_plateau S y ha fit x (countWindow_mono S y (by linarith) hx)
  by_cases hx : x ∈ countWindow S y (a/4)
  · rw [one hx]; exact ⟨r1.2, fun _ => rfl⟩
  · rw [indicator_of_notMem hx] at h1
    have z : (physicalCountProfile S y (div_pos ha four_pos)).val x = 0 := le_antisymm h1 r1.1
    exact ⟨z ▸ (countProfile_le_window S y ha fit x).1.1, fun h => absurd z h⟩

/-- The count profile of radius `a` is below the wide profile of radius `2a`. -/
theorem profile_le_wide (S : Lattice) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*(2*a) < greenInjectivityRadius S) (x : Cell) :
    (physicalCountProfile S y ha).val x ≤ (physicalCountProfile S y (mul_pos two_pos ha)).val x := by
  obtain ⟨r1, h1⟩ := countProfile_le_window S y ha (by linarith) x
  by_cases hx : x ∈ countWindow S y a
  · rw [wideProfile_plateau S y ha fit x hx]; exact r1.2
  · rw [indicator_of_notMem hx] at h1
    exact h1.trans (countProfile_le_window S y (mul_pos two_pos ha) fit x).1.1

end Geometry

/-! ## Monotonicity of the costs -/

section Mono
variable {S : Lattice} {n : ℕ}

theorem weight_eq (η χ : C(Cell, ℝ)) (k : ℕ) (i : Fin n) (q : SectorConfig n) :
    WardPilot.weight η χ k i q = η (q i).1 * (1 + ∑ m, χ (q m).1)^(k+2) := by
  simp only [WardPilot.weight, WardPilot.countBase, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.sum_apply]
  rfl

theorem weight_integrable (η χ : C(Cell, ℝ)) (k : ℕ) (i : Fin n) (v : SpaceSpinL2 S n) :
    Integrable (fun q => WardPilot.weight η χ k i q * ‖v q‖^2) (fermionConfigMeasure S n) :=
  ((Lp.memLp _).norm.integrable_sq).bdd_mul (WardPilot.weight η χ k i).continuous.aestronglyMeasurable
    (c := ‖WardPilot.weight η χ k i‖) (.of_forall fun q => (WardPilot.weight η χ k i).norm_coe_le_norm q)

theorem weightedKinetic_mono (u : SpaceSpinL2 S n) {η χ η' χ' : C(Cell, ℝ)}
    (hη : ∀ x, 0 ≤ η x) (hχ : ∀ x, 0 ≤ χ x) (hηη : ∀ x, η x ≤ η' x) (hχχ : ∀ x, χ x ≤ χ' x) (k : ℕ) :
    WardPilot.weightedKinetic S η χ k u ≤ WardPilot.weightedKinetic S η' χ' k u := by
  unfold WardPilot.weightedKinetic
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => ?_
  rw [pair_self, pair_self]
  refine integral_mono_of_nonneg (.of_forall fun q => ?_) (weight_integrable η' χ' k i _) (.of_forall fun q => ?_)
  · exact mul_nonneg ((hη _).trans (weight_lower η χ hη hχ k i q)) (sq_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [weight_eq, weight_eq]
    have s0 : 0 ≤ ∑ m, χ (q m).1 := Finset.sum_nonneg fun m _ => hχ _
    have s1 : ∑ m, χ (q m).1 ≤ ∑ m, χ' (q m).1 := Finset.sum_le_sum fun m _ => hχχ _
    exact mul_le_mul (hηη _) (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
      ((hη _).trans (hηη _))

theorem patchN_nonneg (U : Set Cell) (q : SectorConfig n) : 0 ≤ WardPilot.patchN U q := by
  rw [patchN_eq]; exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem patchN_mono {U V : Set Cell} (h : U ⊆ V) (q : SectorConfig n) :
    WardPilot.patchN U q ≤ WardPilot.patchN V q := by
  rw [patchN_eq, patchN_eq]
  exact Finset.sum_le_sum fun i _ => Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one) _

theorem patchN_le (U : Set Cell) (q : SectorConfig n) : WardPilot.patchN U q ≤ n := by
  rw [patchN_eq]
  calc _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        Set.indicator_le_self' (fun _ _ => zero_le_one) _
    _ = n := by simp

theorem patchN_measurable {U : Set Cell} (hU : MeasurableSet U) :
    Measurable (WardPilot.patchN (N := n) U) := by
  have : WardPilot.patchN (N := n) U = fun q => ∑ i, U.indicator 1 (q i).1 := funext (patchN_eq U)
  rw [this]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply i))

theorem moment_integrable' {U : Set Cell} (hU : MeasurableSet U) (m : ℕ) (u : SpaceSpinL2 S n) :
    Integrable (fun q => (1 + WardPilot.patchN U q)^m * ‖u q‖^2) (fermionConfigMeasure S n) :=
  ((Lp.memLp u).norm.integrable_sq).bdd_mul (((patchN_measurable hU).const_add 1).pow_const m).aestronglyMeasurable
    (c := (1+n)^m) (.of_forall fun q => by
      rw [Real.norm_of_nonneg (by have := patchN_nonneg (n := n) U q; positivity)]
      exact pow_le_pow_left₀ (by linarith [patchN_nonneg (n := n) U q]) (by linarith [patchN_le U q]) _)

theorem moment_mono {U V : Set Cell} (hUV : U ⊆ V) (hV : MeasurableSet V) (m : ℕ) (u : SpaceSpinL2 S n) :
    WardPilot.moment S U m u ≤ WardPilot.moment S V m u := by
  unfold WardPilot.moment
  refine integral_mono_of_nonneg (.of_forall fun q => ?_) (moment_integrable' hV m u) (.of_forall fun q => ?_)
  · have := patchN_nonneg (n := n) U q; positivity
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (by linarith [patchN_nonneg (n := n) U q]) (by linarith [patchN_mono hUV q]) _

end Mono

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "S" => Λ.supercell l hl
local notation "N" => M.q*l^3

/-! ## Costs -/

/-- The count-weighted kinetic energy and count moment of the window of the
profile of radius `2a` (count profile and weight of radius `2a`). -/
def ShellAnchorData.wideCost (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a) (J k : ℕ) : ℝ :=
  ∑ t ∈ Finset.range J, canonicalGibbs B.levels t *
    (WardPilot.weightedKinetic S (physicalCountProfile S y (mul_pos two_pos ha)).val
        (physicalCountProfile S y (mul_pos two_pos ha)).val k (B.ψ t) +
      WardPilot.moment S (countWindow S y (2*a)) (2*(k+2)+1) (B.ψ t))

/-- A cost functional for the shell-anchor terms. -/
abbrev ShellCost (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Type :=
  ∀ (l : ℕ) (hl : 1 ≤ l), GibbsCell M β l hl → Phys → ∀ (a : ℝ), 0 < a → ℕ → ℕ → ℝ

/-- The cost with the count profile of radius `a`. -/
def narrowCost : ShellCost Λ M β := fun _ _ B y _ ha J k => ShellAnchorData.windowCost B y ha J k

/-- The cost with the count profile of radius `2a`. -/
def wideCost : ShellCost Λ M β := fun _ _ B y _ ha J k => ShellAnchorData.wideCost B y ha J k

theorem windowCost_nonneg (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*a < greenInjectivityRadius S) (J k : ℕ) : 0 ≤ ShellAnchorData.windowCost B y ha J k :=
  Finset.sum_nonneg fun _t _ => mul_nonneg (canonicalGibbs_pos _ _).le (add_nonneg
    (weightedKinetic_nonneg _ _ _ (fun x => (countProfile_le_window S y ha fit x).1.1)
      (fun x => (countProfile_le_window S y ha fit x).1.1) k) (moment_nonneg _ _ _))

theorem wideCost_nonneg (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*(2*a) < greenInjectivityRadius S) (J k : ℕ) : 0 ≤ ShellAnchorData.wideCost B y ha J k :=
  Finset.sum_nonneg fun _t _ => mul_nonneg (canonicalGibbs_pos _ _).le (add_nonneg
    (weightedKinetic_nonneg _ _ _ (fun x => (countProfile_le_window S y _ fit x).1.1)
      (fun x => (countProfile_le_window S y _ fit x).1.1) k) (moment_nonneg _ _ _))

/-- The narrow cost is at most the wide cost. -/
theorem windowCost_le_wide (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a)
    (fit : 2*(2*a) < greenInjectivityRadius S) (J k : ℕ) :
    ShellAnchorData.windowCost B y ha J k ≤ ShellAnchorData.wideCost B y ha J k := by
  have fit1 : 2*a < greenInjectivityRadius S := by linarith
  have r (x : Cell) := (countProfile_le_window S y ha fit1 x).1.1
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (canonicalGibbs_pos _ _).le
  · exact weightedKinetic_mono _ r r (profile_le_wide S y ha fit) (profile_le_wide S y ha fit) k
  · exact moment_mono (countWindow_mono S y (by linarith)) (measurableSet_radialCoreBall S y (2*(2*a))) _ _

/-- Eventually in the supercell size, every window of radius `ρ` fits. -/
theorem eventually_fit (Λ : Lattice) {ρ : ℝ} (_hρ : 0 < ρ) :
    ∀ᶠ l in atTop, ∀ hl : 1 ≤ l, ρ < greenInjectivityRadius (Λ.supercell l hl) := by
  have inj := (greenInjectivityRadius_spec Λ).1
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (ρ / greenInjectivityRadius Λ)
  filter_upwards [eventually_ge_atTop L₀] with l hlL hl
  rw [BlobBudget.window_supercell_injectivity]
  exact (div_lt_iff₀ inj).mp (hL₀.trans_le (Nat.cast_le.mpr hlL))

theorem wideCost_eventually_nonneg {a : ℝ} (ha : 0 < a) :
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J k : ℕ),
      0 ≤ wideCost l hl B y a ha J k := by
  filter_upwards [eventually_fit Λ (show 0 < 2*(2*a) by positivity)] with l hfit hl B y J k
  exact wideCost_nonneg B y ha (hfit hl) J k

/-! ## Anchors without columns -/

/-- Anchor families on one physical window: `8·2^j` normalized same-spin
`H²` anchors per shell and spin, with disjoint supports in the plateau
window of the count profile of radius `a`. -/
structure ShellAnchors (B : GibbsCell M β l hl) (y : Phys) {a : ℝ} (ha : 0 < a) where
  g : (j : ℕ) → Fin 2 → Fin (8*2^j) → Mode S
  hg : ∀ j s k, sectorMemH2 S (oneElectron S (g j s k))
  E : (j : ℕ) → Fin 2 → Fin (8*2^j) → Set Cell
  anchors : ∀ j s k, ‖g j s k‖ = 1 ∧ modeSpin s (g j s k) ∧ MeasurableSet (E j s k) ∧
    E j s k ⊆ countWindow S y (a/2) ∧ ∀ᵐ x ∂spaceSpinMeasure S, x.1 ∉ E j s k → g j s k x = 0
  distinct : ∀ j s, Pairwise fun i k => Disjoint (E j s i) (E j s k)

/-- Coulomb columns for an anchor family: vectors representing the actual
Coulomb replacement kernel on the shell-gated Gibbs columns. -/
def ShellAnchors.Columns {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a}
    (Q : ShellAnchors B y ha) (J : ℕ)
    (C : (j : ℕ) → Fin 2 × (Fin 3 → ℤ) → Fin (8*2^j) → ℕ → FermionSpace S N) : Prop :=
  ∀ j e k, ∀ t ∈ Finset.range J, ∀ i,
    inner ℂ (B.fermionKet i) (C j e k t) = replacementKernel S
      (cutoffPlaneWave S (physicalCountProfile S y (div_pos ha four_pos)).val e.1 e.2)
      (Q.g j e.1 k) (coulomb M l hl B.green) (B.fermionKet i)
      (physicalShell S N (physicalCountProfile S y ha).val j (B.fermionKet t))

/-- The anchor data of an anchor family with Coulomb columns. -/
def ShellAnchors.withColumns {B : GibbsCell M β l hl} {y : Phys} {a : ℝ} {ha : 0 < a}
    (Q : ShellAnchors B y ha) {J : ℕ}
    (C : (j : ℕ) → Fin 2 × (Fin 3 → ℤ) → Fin (8*2^j) → ℕ → FermionSpace S N)
    (hC : Q.Columns J C) : ShellAnchorData B y ha J :=
  ⟨Q.g, Q.hg, Q.E, C, Q.anchors, Q.distinct, hC⟩

/-- Admissible anchor prices: the kinetic price `‖Δg‖² ≤ P·4^j` of every
anchor and the averaged density bound `(8·2^j)⁻¹Σₖ|gₖ|² ≤ P`. -/
def AnchorAdmissible (g : (j : ℕ) → Fin 2 → Fin (8*2^j) → Mode S)
    (hg : ∀ j s k, sectorMemH2 S (oneElectron S (g j s k))) (P : ℝ) : Prop :=
  (∀ j s k, ‖probeKinOp S (g j s k) (hg j s k)‖^2 ≤ P * 4^j) ∧
  (∀ j s, ∀ᵐ x ∂spaceSpinMeasure S, ((8*2^j : ℕ) : ℝ)⁻¹ * ∑ k, ‖g j s k x‖^2 ≤ P)

/-- **Anchor existence.** On every window of radius `a`, eventually in the
supercell size, there are admissible anchor families with prices depending
only on `a`. -/
theorem shell_anchors_exist {a : ℝ} (ha : 0 < a) :
    ∃ P : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys),
      ∃ Q : ShellAnchors B y ha, AnchorAdmissible Q.g Q.hg P := by
  obtain ⟨C, hC, fam⟩ := physical_anchor_family
  let h := a/4
  have hh : 0 < h := by positivity
  refine ⟨max (64 * (C * h⁻¹^4)) (C * h⁻¹^3), ?_⟩
  filter_upwards [eventually_fit Λ ha] with l hfit hl B y
  have small : 4*h < greenInjectivityRadius (Λ.supercell l hl) := by
    have := hfit hl; dsimp only [h]; linarith
  have F (j : ℕ) (s : Fin 2) := fam (Λ.supercell l hl) s y (8*2^j) (by positivity) h hh small
  choose g U spec disj dens using F
  have sub (j : ℕ) (s : Fin 2) (k : Fin (8*2^j)) : U j s k ⊆ countWindow (Λ.supercell l hl) y (a/2) := by
    have e : countWindow (Λ.supercell l hl) y (a/2) = greenProjection (Λ.supercell l hl) '' closedBall y (4*h) := by
      rw [countWindow_eq]; congr 2; dsimp only [h]; ring
    rw [e]; exact (spec j s k).2.2.2.1
  refine ⟨⟨g, fun j s k => (spec j s k).2.2.2.2.2.choose, U, fun j s k =>
    ⟨(spec j s k).1, (spec j s k).2.1, (spec j s k).2.2.1, sub j s k, (spec j s k).2.2.2.2.1⟩, disj⟩,
    fun j s k => ?_, fun j s => ?_⟩
  · have price := (spec j s k).2.2.2.2.2.choose_spec
    refine price.trans ?_
    have one : (1:ℝ) ≤ ((8*2^j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    have r : ((8*2^j : ℕ) : ℝ)^(4/3:ℝ) ≤ ((8*2^j : ℕ) : ℝ)^(2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    rw [Real.rpow_two] at r
    have e : (((8*2^j : ℕ) : ℝ))^2 = 64 * 4^j := by
      push_cast; rw [mul_pow, ← pow_mul, show (4:ℝ) = 2^2 by norm_num, ← pow_mul]; norm_num; ring_nf
    have hc : 0 ≤ C * h⁻¹^4 := by positivity
    calc C * h⁻¹^4 * ((8*2^j : ℕ) : ℝ)^(4/3:ℝ) ≤ C * h⁻¹^4 * (64 * 4^j) := by
          rw [← e]; exact mul_le_mul_of_nonneg_left r hc
      _ = (64 * (C * h⁻¹^4)) * 4^j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · filter_upwards [dens j s] with x hx
    exact hx.trans (le_max_right _ _)

/-! ## The four term obligations -/

open ShellAnchorData

/-- **Anchor kinetic term (term `0`).** For every admissible anchor choice,
the anchor-averaged anchor-kinetic residual `A(θe, Δg)Gⱼu`, summed over modes
and count shells, is at most `A + C·W`. -/
def AnchorKineticTerm (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ P : ℝ, ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ) (D : ShellAnchorData B y ha J),
      AnchorAdmissible D.g D.hg P →
        ShellSumBound (M.q*l^3) (D.termMode 0) A C (W l hl B y a ha J k)

/-- **Gate error term (term `2`).** For every anchor choice, the
anchor-averaged gate commutator residual `A(θe, g)(ΔGⱼ - GⱼΔ)u`, summed over
modes and count shells, is at most `A + C·W`. -/
def GateErrorTerm (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ) (D : ShellAnchorData B y ha J),
      ShellSumBound (M.q*l^3) (D.termMode 2) A C (W l hl B y a ha J k)

/-- **Reverse heat term.** For every anchor choice, the anchor-averaged
reverse KMS heat, summed over modes and count shells, is at most `A + C·W`. -/
def ReverseHeatTerm (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ) (D : ShellAnchorData B y ha J),
      ShellSumBound (M.q*l^3) D.heatMode A C (W l hl B y a ha J k)

/-- **Coulomb column term (term `3`).** For every admissible anchor family
there are Coulomb columns representing the actual Coulomb replacement kernel
on the shell-gated Gibbs columns whose anchor-averaged squared norms, summed
over modes and count shells, are at most `A + C·W`. -/
def CoulombColumnTerm (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) (k : ℕ) : Prop :=
  ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∀ P : ℝ, ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ) (Q : ShellAnchors B y ha),
      AnchorAdmissible Q.g Q.hg P →
        ∃ (Cc : (j : ℕ) → Fin 2 × (Fin 3 → ℤ) → Fin (8*2^j) → ℕ → FermionSpace (Λ.supercell l hl) (M.q*l^3))
          (hC : Q.Columns J Cc),
          ShellSumBound (M.q*l^3) ((Q.withColumns Cc hC).termMode 3) A C (W l hl B y a ha J k)

/-- The reduced residual terms for an arbitrary cost functional `W`: for one shell index `k`
and every small radius `a`, eventually in the supercell size there is anchor data whose term
modes other than `1` and whose heat mode are bounded by `A + C·W`. -/
def ShellAnchorTermsAt (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (W : ShellCost Λ M β) : Prop :=
  ∃ k : ℕ, ∃ a₀ > (0:ℝ), ∀ a (ha : 0 < a), a ≤ a₀ → ∃ A C : ℝ, 0 ≤ C ∧
    ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J : ℕ),
      ∃ D : ShellAnchorData B y ha J,
        (∀ m, m ≠ 1 → ShellSumBound (M.q*l^3) (D.termMode m) A C (W l hl B y a ha J k)) ∧
        ShellSumBound (M.q*l^3) D.heatMode A C (W l hl B y a ha J k)

/-- **The split.** The four term obligations, for one cost functional that is
eventually nonnegative, give the reduced residual terms for that cost. -/
theorem shellAnchorTermsAt_of_split {W : ShellCost Λ M β}
    (hW : ∀ a (ha : 0 < a), ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl) (y : Phys) (J k : ℕ),
      0 ≤ W l hl B y a ha J k)
    {k : ℕ} (h0 : AnchorKineticTerm Λ M β W k) (h2 : GateErrorTerm Λ M β W k)
    (h3 : CoulombColumnTerm Λ M β W k) (hh : ReverseHeatTerm Λ M β W k) :
    ShellAnchorTermsAt Λ M β W := by
  obtain ⟨a0, ha0, T0⟩ := h0
  obtain ⟨a2, ha2, T2⟩ := h2
  obtain ⟨a3, ha3, T3⟩ := h3
  obtain ⟨ah, hah, Th⟩ := hh
  refine ⟨k, min (min a0 a2) (min a3 ah), lt_min (lt_min ha0 ha2) (lt_min ha3 hah), fun a ha hle => ?_⟩
  have l0 : a ≤ a0 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : a ≤ a2 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : a ≤ a3 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have lh : a ≤ ah := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨P, evP⟩ := shell_anchors_exist (M := M) (β := β) ha
  obtain ⟨A0, C0, hC0, ev0⟩ := T0 a ha l0 P
  obtain ⟨A2, C2, hC2, ev2⟩ := T2 a ha l2
  obtain ⟨A3, C3, hC3, ev3⟩ := T3 a ha l3 P
  obtain ⟨Ah, Ch, hCh, evh⟩ := Th a ha lh
  let A := max (max A0 A2) (max A3 Ah)
  let C := C0 + C2 + C3 + Ch
  have hC : 0 ≤ C := by dsimp only [C]; linarith
  refine ⟨A, C, hC, ?_⟩
  filter_upwards [evP, ev0, ev2, ev3, evh, hW a ha] with l eP e0 e2 e3 eh eW hl B y J
  obtain ⟨Q, hQ⟩ := eP hl B y
  obtain ⟨Cc, hCc, b3⟩ := e3 hl B y J Q hQ
  let D := Q.withColumns Cc hCc
  have w := eW hl B y J k
  have hA0 : A0 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA2 : A2 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA3 : A3 ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAh : Ah ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, fun m hm => ?_, (eh hl B y J D).mono hAh (by dsimp only [C]; linarith) w⟩
  fin_cases m
  · exact (e0 hl B y J D hQ).mono hA0 (by dsimp only [C]; linarith) w
  · exact absurd rfl hm
  · exact (e2 hl B y J D).mono hA2 (by dsimp only [C]; linarith) w
  · exact b3.mono hA3 (by dsimp only [C]; linarith) w

end ThermalCrystals.PhysicalBoundary
