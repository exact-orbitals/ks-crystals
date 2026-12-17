import ThermalCrystals.Ground.TwoHoleTailReduction
import ThermalCrystals.Ground.GenericMultiplierPhysicalSymbols
import ThermalCrystals.Ground.NormingLocalMultiplier
import ThermalCrystals.Ground.PhysicalConormalGate

/-!
# The weighted depth masks of 2B (`twoHole_conormal_tail_2B_statement`) as conormal gate symbols

The 2B tail estimate uses the operator `J_i ∘ W` with `J_i = twoHoleDepthSmoothMask` and
`W = 𝔐^p 𝔖^q = twoHoleWeightMul`. This file writes `J_i ∘ W` as the column multiplier of
one spectator symbol, `twoHoleGateRep`, with `C¹` first derivatives
(`twoHoleGateFirst`) and permutation symmetry (`twoHoleGateRep_perm`). These are exactly
the inputs of `conormalGate`, so every weighted depth mask is a mask of the physical
conormal chart (`HasPhysicalConormalCharts`), with chart constants independent of the
weight.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic SpectatorSymbol

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The field amplitude `𝔐` as a function of the spectator cell positions. -/
def twoHoleFieldFn (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ)
    (y : Fin (M.q * l ^ 3 - 2) → Cell) : ℝ :=
  patchAmplitude (Λ.supercell l hl) E.cell.green η
    (twoHoleRestoredIonic M l hl E.cell.green η c Z)
    (twoHoleRestoredIonic M l hl E.cell.green η R ζ)
    (closedBall c r_obs) (closedBall R r_obs) y

theorem one_le_twoHoleFieldFn (η : NeutralSmear) (c R : Phys) (Z ζ r_obs : ℝ)
    (y : Fin (M.q * l ^ 3 - 2) → Cell) : 1 ≤ E.twoHoleFieldFn η c R Z ζ r_obs y := by
  unfold twoHoleFieldFn patchAmplitude
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      apply le_add_of_nonneg_right
      apply add_nonneg <;> exact integral_nonneg fun _ => sq_nonneg _

/-- The count majorant `𝔖` as a function of the spectator cell positions. -/
def twoHoleCountFn (c R : Phys) (y : Fin (M.q * l ^ 3 - 2) → Cell) : ℝ :=
  twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) y

/-- The weight `𝔐^p 𝔖^q` as a function of the spectator cell positions. -/
def twoHoleWeightFn (η : NeutralSmear) (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ)
    (y : Fin (M.q * l ^ 3 - 2) → Cell) : ℝ :=
  E.twoHoleFieldFn η c R Z ζ r_obs y ^ p_exp * twoHoleCountFn (hl := hl) c R y ^ q_exp

/-- The physical lift of the weight is `C¹`. -/
theorem twoHoleWeightFn_smooth (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ) :
    ContDiff ℝ 1 (lift (Λ.supercell l hl) (E.twoHoleWeightFn η c R Z ζ r_obs p_exp q_exp)) := by
  let S := Λ.supercell l hl
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R ζ).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall R r_obs)
  have hM : ContDiff ℝ 1 (lift S (E.twoHoleFieldFn η c R Z ζ r_obs)) :=
    patchAmplitude_smooth E.cell.green_eq η hI hJ (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  have hS : ContDiff ℝ 1 (lift S (twoHoleCountFn (hl := hl) c R)) :=
    countSmooth S l (cellPoint S c) (cellPoint S R) (M.q * l ^ 3 - 2)
  have hM' : ContDiff ℝ 1 fun x => lift S (E.twoHoleFieldFn η c R Z ζ r_obs) x ^ p_exp :=
    hM.rpow contDiff_const fun x =>
      (zero_lt_one.trans_le (E.one_le_twoHoleFieldFn η c R Z ζ r_obs _)).ne'
  have hS' : ContDiff ℝ 1 fun x => lift S (twoHoleCountFn (hl := hl) c R) x ^ q_exp :=
    hS.rpow contDiff_const fun x =>
      (zero_lt_one.trans_le (one_le_twoHoleCountMajorant l _ _ _)).ne'
  exact hM'.mul hS'

/-- The weight `𝔐^p 𝔖^q` as a continuous spectator symbol. -/
def twoHoleWeightRep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ) : Rep (M.q * l ^ 3 - 2) :=
  rep (Λ.supercell l hl) _ (E.twoHoleWeightFn_smooth η hη c R Z ζ r_obs p_exp q_exp)

theorem twoHoleWeightMul_eq_columnMult (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ) :
    E.twoHoleWeightMul η c R Z ζ r_obs p_exp q_exp =
      twoHoleColumnMult (Λ.supercell l hl) (E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp) :=
  rfl

theorem twoHoleWeightRep_perm (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp : ℝ) (π : Equiv.Perm (Fin (M.q * l ^ 3 - 2)))
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp (q ∘ π) =
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q := by
  let S := Λ.supercell l hl
  have hI := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη c Z).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ := ((twoHoleRestoredIonic_smooth M hl E.cell.green_eq η hη R ζ).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall R r_obs)
  have hM := patchAmplitude_perm E.cell.green_eq η hI hJ (isCompact_closedBall _ _)
    (isCompact_closedBall _ _) π q
  have hS := twoHoleCountMajorant_perm l (cellPoint S c) (cellPoint S R) (fun i => (q i).1) π
  change E.twoHoleFieldFn η c R Z ζ r_obs (fun i => (q (π i)).1) ^ p_exp *
      twoHoleCountFn (hl := hl) c R (fun i => (q (π i)).1) ^ q_exp =
    E.twoHoleFieldFn η c R Z ζ r_obs (fun i => (q i).1) ^ p_exp *
      twoHoleCountFn (hl := hl) c R (fun i => (q i).1) ^ q_exp
  have hM' : E.twoHoleFieldFn η c R Z ζ r_obs (fun i => (q (π i)).1) =
      E.twoHoleFieldFn η c R Z ζ r_obs (fun i => (q i).1) := hM
  have hS' : twoHoleCountFn (hl := hl) c R (fun i => (q (π i)).1) =
      twoHoleCountFn (hl := hl) c R (fun i => (q i).1) := hS
  rw [hM', hS']

/-- The smooth exterior mask at physical scale `δ` as a spectator symbol. -/
def twoHoleMaskRep (c R : Phys) (δ : ℝ) : Rep (M.q * l ^ 3 - 2) :=
  twoHoleSmoothRep (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) (δ / (l : ℝ))

theorem twoHolePhysicalSmoothMask_eq_columnMult (c R : Phys) (δ : ℝ) :
    E.twoHolePhysicalSmoothMask c R δ =
      twoHoleColumnMult (Λ.supercell l hl) (twoHoleMaskRep (hl := hl) c R δ) :=
  ContinuousLinearMap.ext fun v => (twoHoleColumnMult_smoothRep _ _ _ _ _ v).symm

/-- Products of spectator symbols act as compositions of column multipliers. -/
theorem twoHoleColumnMult_mul (S : Lattice) {n : ℕ} (g h : Rep n) :
    twoHoleColumnMult S (g * h) = (twoHoleColumnMult S g).comp (twoHoleColumnMult S h) := by
  ext1 v
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae (S := S) (g * h) v,
    twoHoleColumnMult_ae (S := S) g (twoHoleColumnMult S h v),
    twoHoleColumnMult_ae (S := S) h v] with p a b c
  rw [ContinuousLinearMap.comp_apply, b, a, c]
  simp only [ContinuousMap.mul_apply, Complex.ofReal_mul]
  ring

/-- The symbol of the weighted depth mask `J_i ∘ W`. -/
def twoHoleGateRep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (i : ℕ) : Rep (M.q * l ^ 3 - 2) :=
  twoHoleMaskRep (hl := hl) c R ((8 * δ) / (2 : ℝ) ^ i) *
    E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp

/-- `J_i ∘ W` is the column multiplier of `twoHoleGateRep`. -/
theorem twoHoleDepthMask_comp_weight (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (i : ℕ) :
    (E.twoHoleDepthSmoothMask c R δ i).comp (E.twoHoleWeightMul η c R Z ζ r_obs p_exp q_exp) =
      twoHoleColumnMult (Λ.supercell l hl) (E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i) := by
  rw [twoHoleGateRep, twoHoleColumnMult_mul, ← twoHoleWeightMul_eq_columnMult E η hη,
    ← twoHolePhysicalSmoothMask_eq_columnMult]
  rfl

/-- First derivatives of the weighted depth mask symbol. -/
def twoHoleGateFirst (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (i : ℕ) :
    FirstDerivatives (Λ.supercell l hl) (E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i) :=
  normingProductFirst
    (twoHoleSmoothFirstDerivatives (Λ.supercell l hl) _ _ _ _)
    (first (E.twoHoleWeightFn_smooth η hη c R Z ζ r_obs p_exp q_exp))

theorem twoHoleGateRep_perm (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (i : ℕ) (π : Equiv.Perm (Fin (M.q * l ^ 3 - 2)))
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i (q ∘ π) =
      E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i q := by
  simp only [twoHoleGateRep, ContinuousMap.mul_apply, twoHoleMaskRep, twoHoleSmoothRep_perm,
    E.twoHoleWeightRep_perm]

end GroundCell

end ThermalCrystals.Ground
