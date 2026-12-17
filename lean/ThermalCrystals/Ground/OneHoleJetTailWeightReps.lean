import ThermalCrystals.Ground.OneHoleJetFieldStatements
import ThermalCrystals.Ground.OneHoleJetTailWeights
import ThermalCrystals.Ground.TwoHoleTailWeightSymbols

/-! # The one-site weights of the one-tag tower

The weighted one-tag tower uses the spectator weights `𝔐^p 𝔖^q`, with the one-hole field
amplitude `𝔐 = oneHoleFieldFn` and the count majorant `𝔖 = oneHoleCountFn` at the receiver.
This file mirrors the two-hole weights of `TwoHoleTailWeights` and
`TwoHoleTailWeightSymbols` for one site.

* `oneHoleWeightRep`: the weight as a continuous spectator symbol, with `C¹` physical lift
  (`oneHoleWeightFn_smooth`) and permutation symmetry (`oneHoleWeightRep_perm`).
* `oneHoleWeightRep_le_half`: the weight is nonnegative and below the half-step heavier
  weight `𝔐^p 𝔖^{q+1/2}`.
* `oneHoleWeight_first_sq_le`: the squared slot gradients of `𝔐^p 𝔖^q` are bounded by a
  constant times the square of `𝔐^p 𝔖^{q+1/2}`, with one constant for all large cells, all
  receivers and all spectator configurations.
* `oneHoleWeight_ladder`: the ladder `W_j = 𝔐^a 𝔖^{b+j/2}` satisfies the hypotheses of
  `oneHole_weighted_tower_dominations` on its first `P` steps, with one constant.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic SpectatorSymbol

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

theorem one_le_oneHoleFieldFn (η : NeutralSmear) (c : Phys) (r_obs : ℝ)
    (y : Fin (spectators M l) → Cell) : 1 ≤ E.oneHoleFieldFn η c r_obs y := by
  unfold oneHoleFieldFn patchAmplitude
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      apply le_add_of_nonneg_right
      apply add_nonneg <;> exact integral_nonneg fun _ => sq_nonneg _

/-- The one-hole field amplitude has a `C¹` physical lift. -/
theorem oneHoleFieldFn_smooth (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs : ℝ) :
    ContDiff ℝ 1 (lift (Λ.supercell l hl) (E.oneHoleFieldFn η c r_obs)) := by
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c
    (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η c
      (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))) ∅ := contDiffOn_empty
  exact patchAmplitude_smooth E.cell.green_eq η hI hJ (isCompact_closedBall _ _) isCompact_empty

theorem one_le_oneHoleCountFn (c : Phys) (y : Fin (spectators M l) → Cell) :
    1 ≤ oneHoleCountFn M l hl c y :=
  one_le_twoHoleCountMajorant l _ _ y

/-- The one-hole count majorant has a `C¹` physical lift. -/
theorem oneHoleCountFn_smooth (c : Phys) :
    ContDiff ℝ 1 (lift (Λ.supercell l hl) (oneHoleCountFn M l hl c)) :=
  countSmooth (Λ.supercell l hl) l (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) c) (spectators M l)

/-- The one-site weight `𝔐^p 𝔖^q` as a function of the spectator cell positions. -/
def oneHoleWeightFn (η : NeutralSmear) (c : Phys) (r_obs p_exp q_exp : ℝ)
    (y : Fin (spectators M l) → Cell) : ℝ :=
  E.oneHoleFieldFn η c r_obs y ^ p_exp * oneHoleCountFn M l hl c y ^ q_exp

/-- The physical lift of the one-site weight is `C¹`. -/
theorem oneHoleWeightFn_smooth (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs p_exp q_exp : ℝ) :
    ContDiff ℝ 1 (lift (Λ.supercell l hl) (E.oneHoleWeightFn η c r_obs p_exp q_exp)) := by
  have hM' : ContDiff ℝ 1 fun x => lift (Λ.supercell l hl) (E.oneHoleFieldFn η c r_obs) x ^ p_exp :=
    (E.oneHoleFieldFn_smooth η hη c r_obs).rpow contDiff_const fun x =>
      (zero_lt_one.trans_le (E.one_le_oneHoleFieldFn η c r_obs _)).ne'
  have hS' : ContDiff ℝ 1 fun x => lift (Λ.supercell l hl) (oneHoleCountFn M l hl c) x ^ q_exp :=
    (oneHoleCountFn_smooth c).rpow contDiff_const fun x =>
      (zero_lt_one.trans_le (one_le_oneHoleCountFn c _)).ne'
  exact hM'.mul hS'

/-- The one-site weight `𝔐^p 𝔖^q` as a continuous spectator symbol. -/
def oneHoleWeightRep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs p_exp q_exp : ℝ) : Rep (spectators M l) :=
  rep (Λ.supercell l hl) _ (E.oneHoleWeightFn_smooth η hη c r_obs p_exp q_exp)

theorem oneHoleWeightRep_apply (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs p_exp q_exp : ℝ) (q : SectorConfig (spectators M l)) :
    E.oneHoleWeightRep η hη c r_obs p_exp q_exp q =
      E.oneHoleFieldFn η c r_obs (fun k => (q k).1) ^ p_exp *
        oneHoleCountFn M l hl c (fun k => (q k).1) ^ q_exp := rfl

theorem oneHoleWeightRep_perm (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs p_exp q_exp : ℝ) (π : Equiv.Perm (Fin (spectators M l)))
    (q : SectorConfig (spectators M l)) :
    E.oneHoleWeightRep η hη c r_obs p_exp q_exp (q ∘ π) =
      E.oneHoleWeightRep η hη c r_obs p_exp q_exp q := by
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c
    (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η c
      (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))) ∅ := contDiffOn_empty
  have hM := patchAmplitude_perm E.cell.green_eq η hI hJ (isCompact_closedBall _ _)
    isCompact_empty π q
  have hS := twoHoleCountMajorant_perm l (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) c) (fun i => (q i).1) π
  rw [oneHoleWeightRep_apply, oneHoleWeightRep_apply]
  have hM' : E.oneHoleFieldFn η c r_obs (fun i => (q (π i)).1) =
      E.oneHoleFieldFn η c r_obs (fun i => (q i).1) := hM
  have hS' : oneHoleCountFn M l hl c (fun i => (q (π i)).1) =
      oneHoleCountFn M l hl c (fun i => (q i).1) := hS
  change E.oneHoleFieldFn η c r_obs (fun i => (q (π i)).1) ^ p_exp *
      oneHoleCountFn M l hl c (fun i => (q (π i)).1) ^ q_exp = _
  rw [hM', hS']

/-- The half-step heavier weight dominates the weight. -/
theorem oneHoleWeightRep_le_half (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c : Phys) (r_obs p_exp q_exp : ℝ) (q : SectorConfig (spectators M l)) :
    0 ≤ E.oneHoleWeightRep η hη c r_obs p_exp q_exp q ∧
      E.oneHoleWeightRep η hη c r_obs p_exp q_exp q ≤
        E.oneHoleWeightRep η hη c r_obs p_exp (q_exp + 1/2) q := by
  rw [oneHoleWeightRep_apply, oneHoleWeightRep_apply]
  have F1 := E.one_le_oneHoleFieldFn η c r_obs (fun k => (q k).1)
  have G1 := one_le_oneHoleCountFn (hl := hl) c (fun k => (q k).1)
  have a0 := Real.rpow_nonneg (zero_le_one.trans F1) p_exp
  have b0 := Real.rpow_nonneg (zero_le_one.trans G1) q_exp
  refine ⟨mul_nonneg a0 b0, mul_le_mul_of_nonneg_left ?_ a0⟩
  exact Real.rpow_le_rpow_of_exponent_le G1 (by linarith)

end GroundCell

/-- **One-site weight symbol bound.** One constant, fixed before the cell size, the receiver
and the spectator configuration, bounds the slot gradients of `𝔐^p 𝔖^q` by the half-step
heavier weight `𝔐^p 𝔖^{q+1/2}`. The constant is `2B(p² + q²)`, with `B` from the joint field
and count gradient bound. -/
theorem oneHoleWeight_first_sq_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs : ℝ) :
    ∃ B ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys)
      (p_exp q_exp : ℝ) (q : SectorConfig (spectators M l)),
      (∑ i, ∑ j, ((first (E.oneHoleWeightFn_smooth η hη c r_obs p_exp q_exp)).d i j q)^2) ≤
        2 * B * (p_exp^2 + q_exp^2) *
          (E.oneHoleWeightRep η hη c r_obs p_exp (q_exp + 1/2) q)^2 := by
  obtain ⟨B, hB, L, cost⟩ := norming_physical_pair_cost Λ η hη r_obs r_obs
  refine ⟨B, hB, L, ?_⟩
  intro l hlL hl E c p_exp q_exp q
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c
    (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ : ContDiffOn ℝ 1 (twoHoleRestoredIonic M l hl E.cell.green η c
      (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))) ∅ := contDiffOn_empty
  have pair := cost l hlL hl E.cell.green_eq c c (isCompact_closedBall _ _) isCompact_empty
    Subset.rfl (empty_subset _) hI hJ q
  have hM : ContDiff ℝ 1 (lift (Λ.supercell l hl) (E.oneHoleFieldFn η c r_obs)) :=
    patchAmplitude_smooth E.cell.green_eq η hI hJ (isCompact_closedBall _ _) isCompact_empty
  have hS : ContDiff ℝ 1 (lift (Λ.supercell l hl) (oneHoleCountFn M l hl c)) :=
    countSmooth (Λ.supercell l hl) l (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) c) (spectators M l)
  have bm : (∑ i, ∑ j, ((first hM).d i j q)^2) ≤
      B * oneHoleCountFn M l hl c (fun k => (q k).1) :=
    (pair_parts_le _ _ q).2.trans pair
  have bs : (∑ i, ∑ j, ((first hS).d i j q)^2) ≤
      B * oneHoleCountFn M l hl c (fun k => (q k).1) :=
    (pair_parts_le _ _ q).1.trans pair
  exact rpow_mul_first_sq_le hM hS (E.oneHoleWeightFn_smooth η hη c r_obs p_exp q_exp)
    (E.one_le_oneHoleFieldFn η c r_obs) (fun y => GroundCell.one_le_oneHoleCountFn c y) hB q bm bs

/-- **The weight ladder.** For field power `a` and count powers `b ≥ 0`, the ladder
`W_j = 𝔐^a 𝔖^{b+j/2}` is nonnegative and increasing, and on its first `P` steps the squared
slot gradients of `W_j` are bounded by one constant times `W_{j+1}²`. These are the weight
hypotheses of `oneHole_weighted_tower_dominations`. -/
theorem oneHoleWeight_ladder {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs : ℝ) :
    ∃ B ≥ (0:ℝ), ∃ L : ℕ, ∀ (a b : ℝ), 0 ≤ b → ∀ P : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l)
      (E : GroundCell M l hl) (c : Phys),
      (∀ (j : ℕ) q, 0 ≤ E.oneHoleWeightRep η hη c r_obs a (b + (j : ℝ) / 2) q ∧
        E.oneHoleWeightRep η hη c r_obs a (b + (j : ℝ) / 2) q ≤
          E.oneHoleWeightRep η hη c r_obs a (b + ((j + 1 : ℕ) : ℝ) / 2) q) ∧
      ∀ j < P, ∀ q,
        (∑ i, ∑ k, ((first (E.oneHoleWeightFn_smooth η hη c r_obs a
          (b + (j : ℝ) / 2))).d i k q)^2) ≤
          2 * B * (a^2 + (b + (P : ℝ) / 2)^2) *
            (E.oneHoleWeightRep η hη c r_obs a (b + ((j + 1 : ℕ) : ℝ) / 2) q)^2 := by
  obtain ⟨B, hB, L, wt⟩ := oneHoleWeight_first_sq_le M η hη r_obs
  refine ⟨B, hB, L, fun a b hb P l hlL hl E c => ⟨fun j q => ?_, fun j hj q => ?_⟩⟩
  · have e : b + ((j + 1 : ℕ) : ℝ) / 2 = (b + (j : ℝ) / 2) + 1/2 := by push_cast; ring
    rw [e]
    exact E.oneHoleWeightRep_le_half η hη c r_obs a _ q
  · have e : b + ((j + 1 : ℕ) : ℝ) / 2 = (b + (j : ℝ) / 2) + 1/2 := by push_cast; ring
    rw [e]
    refine (wt l hlL hl E c a (b + (j : ℝ) / 2) q).trans ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hjP : (j : ℝ) ≤ P := by exact_mod_cast hj.le
    have h0 : 0 ≤ b + (j : ℝ) / 2 := by positivity
    have h1 : b + (j : ℝ) / 2 ≤ b + (P : ℝ) / 2 := by linarith
    nlinarith

end ThermalCrystals.Ground
