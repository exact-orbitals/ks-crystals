module

public import ThermalCrystals.Ground.OneHoleJetLiftMultiplierIMS
public import ThermalCrystals.Ground.TwoTagEnergyStep
public import ThermalCrystals.L2Norm

/-! Weighted one-tag masks at successive widths satisfy uniform value and gradient domination by the
narrower mask with one higher field-and-count power. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

section Multiplication

attribute [local instance] InnerProductSpace.complexToReal

variable (S : Lattice) {n : ℕ}

/-- Multiplication of a column by a symbol, as a real linear operator. -/
def symbolColumnMult (g : Rep n) : ColumnSpace S n →L[ℝ] ColumnSpace S n :=
  (columnMultCLM S n g).restrictScalars ℝ

variable {S}

theorem symbolColumnMult_apply (g : Rep n) (v : ColumnSpace S n) : symbolColumnMult S g v = columnMult S g v :=
  columnMultCLM_apply g v

theorem symbolColumnMult_mul (a b : Rep n) (v : ColumnSpace S n) :
    symbolColumnMult S (a * b) v = symbolColumnMult S a (symbolColumnMult S b v) := by
  simp only [symbolColumnMult_apply, columnMult_symbol_mul]

theorem norm_symbolColumnMult_le {g : Rep n} {B : ℝ} (hB : 0 ≤ B) (bound : ∀ q, |g q| ≤ B) :
    ‖symbolColumnMult S g‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  rw [symbolColumnMult_apply]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [columnMult_ae g v] with p h
  rw [h, norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)

variable (S) in
/-- Multiplication of a column is linear in the symbol. -/
def symbolColumnMultL : Rep n →L[ℝ] ColumnSpace S n →L[ℝ] ColumnSpace S n :=
  LinearMap.mkContinuous
    { toFun := symbolColumnMult S
      map_add' := fun g h => ContinuousLinearMap.ext fun v => by
        simp only [symbolColumnMult_apply, _root_.add_apply, columnMult_add_rep]
      map_smul' := fun a g => ContinuousLinearMap.ext fun v => by
        simp only [symbolColumnMult_apply, _root_.smul_apply, columnMult_smul_rep, RingHom.id_apply] }
    1 fun g => (one_mul ‖g‖).symm ▸ norm_symbolColumnMult_le (norm_nonneg g) g.norm_coe_le_norm

theorem symbolColumnMult_symmetric (g : Rep n) : (symbolColumnMult S g).toLinearMap.IsSymmetric := by
  intro u v
  have h : inner ℂ (columnMultCLM S n g u) v = inner ℂ u (columnMultCLM S n g v) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, columnMultCLM_adjoint]
  exact congrArg Complex.re h

end Multiplication

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

section Symbols

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (r_obs : ℝ)

/-- The mask of hole width `w` with the weight `(𝔐 𝔖) ^ m`. -/
def oneTagWeightedMask (w m : ℝ) : Rep n :=
  oneHoleSmoothRep (reducePosition S c) w n * E.oneHoleWeightRep η hη c r_obs m m

theorem oneTagWeightedMask_apply (w m : ℝ) (q : SectorConfig n) : E.oneTagWeightedMask η hη c r_obs w m q =
    oneHoleSmoothRep (reducePosition S c) w n q * E.oneHoleWeightRep η hη c r_obs m m q := rfl

theorem oneTagWeightedMask_perm (w m : ℝ) (π : Equiv.Perm (Fin n)) (q : SectorConfig n) :
    E.oneTagWeightedMask η hη c r_obs w m (q ∘ π) = E.oneTagWeightedMask η hη c r_obs w m q :=
  rep_mul_perm (oneHoleSmoothRep_perm _ w n) (E.oneHoleWeightRep_perm η hη c r_obs m m) π q

/-- The first derivatives of a weighted mask. -/
def oneTagWeightedMaskFirst (w m : ℝ) : FirstDerivatives S (E.oneTagWeightedMask η hη c r_obs w m) :=
  (oneHoleSmoothFirstDerivatives S n (reducePosition S c) w).mul
    (first (E.oneHoleWeightFn_smooth η hη c r_obs m m))

theorem oneHoleWeightRep_mul (a b a' b' : ℝ) (q : SectorConfig n) :
    E.oneHoleWeightRep η hη c r_obs a b q * E.oneHoleWeightRep η hη c r_obs a' b' q =
      E.oneHoleWeightRep η hη c r_obs (a + a') (b + b') q := by
  have F := zero_lt_one.trans_le (E.one_le_oneHoleFieldFn η c r_obs fun k => (q k).1)
  have G := zero_lt_one.trans_le (one_le_oneHoleCountFn (hl := hl) c fun k => (q k).1)
  rw [oneHoleWeightRep_apply, oneHoleWeightRep_apply, oneHoleWeightRep_apply, Real.rpow_add F,
    Real.rpow_add G]
  ring

theorem oneHoleWeightRep_mono {p q p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') (x : SectorConfig n) :
    0 ≤ E.oneHoleWeightRep η hη c r_obs p q x ∧
      E.oneHoleWeightRep η hη c r_obs p q x ≤ E.oneHoleWeightRep η hη c r_obs p' q' x := by
  have F := E.one_le_oneHoleFieldFn η c r_obs fun k => (x k).1
  have G := one_le_oneHoleCountFn (hl := hl) c fun k => (x k).1
  have a := Real.rpow_nonneg (zero_le_one.trans F) p
  have b := Real.rpow_nonneg (zero_le_one.trans G) q
  exact ⟨mul_nonneg a b, mul_le_mul (Real.rpow_le_rpow_of_exponent_le F hp)
    (Real.rpow_le_rpow_of_exponent_le G hq) b (Real.rpow_nonneg (zero_le_one.trans F) p')⟩

theorem oneHoleWeightRep_zero : E.oneHoleWeightRep η hη c r_obs 0 0 = 1 := by
  ext q
  rw [oneHoleWeightRep_apply, Real.rpow_zero, Real.rpow_zero, one_mul]
  rfl

theorem oneTagWeightedMask_zero (w : ℝ) :
    E.oneTagWeightedMask η hη c r_obs w 0 = oneHoleSmoothRep (reducePosition S c) w n := by
  rw [oneTagWeightedMask, oneHoleWeightRep_zero, mul_one]

theorem symbolColumnMult_oneTagWeightedMask_zero (w : ℝ) : symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w 0) =
    (oneHoleSmoothMask S n (reducePosition S c) w).restrictScalars ℝ := by
  ext1 v
  rw [oneTagWeightedMask_zero, symbolColumnMult_apply, ← oneHoleSmoothMask_eq_columnMult]
  rfl

/-- A mask times a finer weighted mask: the exponents add. -/
theorem oneTagWeightedMask_mul {w w' : ℝ} (hw : 0 < w) (h : 2 * w ≤ w') (m m' : ℝ) :
    E.oneTagWeightedMask η hη c r_obs w' m * E.oneTagWeightedMask η hη c r_obs w m' =
      E.oneTagWeightedMask η hη c r_obs w' (m + m') := by
  ext q
  have plateau := oneHoleSmoothRep_mul_of_scale (reducePosition S c) hw h n q
  rw [ContinuousMap.mul_apply, oneTagWeightedMask_apply, oneTagWeightedMask_apply, oneTagWeightedMask_apply,
    ← E.oneHoleWeightRep_mul η hη c r_obs m m m' m' q]
  linear_combination (E.oneHoleWeightRep η hη c r_obs m m q *
    E.oneHoleWeightRep η hη c r_obs m' m' q) * plateau

/-- A weighted mask absorbs a smooth mask of at most half its width. -/
theorem oneTagWeightedMask_absorb {w w' : ℝ} (hw : 0 < w) (h : 2 * w ≤ w') (m : ℝ) (v : ColumnSpace S n) :
    symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m) (oneHoleSmoothMask S n (reducePosition S c) w v) =
      symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m) v := by
  rw [oneHoleSmoothMask_eq_columnMult, ← symbolColumnMult_apply, ← E.oneTagWeightedMask_zero η hη c r_obs,
    ← symbolColumnMult_mul, E.oneTagWeightedMask_mul η hη c r_obs hw h, add_zero]

/-- A negative weight is bounded by one. -/
theorem abs_oneTagWeightedMask_le_one (w : ℝ) {m : ℝ} (hm : m ≤ 0) (q : SectorConfig n) :
    |E.oneTagWeightedMask η hη c r_obs w m q| ≤ 1 := by
  have W := E.oneHoleWeightRep_mono η hη c r_obs hm hm q
  have J : 0 ≤ oneHoleSmoothRep (reducePosition S c) w n q :=
    oneHoleSmoothSymbol_nonneg _ w n (0, 0, q)
  rw [oneHoleWeightRep_zero, ContinuousMap.one_apply] at W
  rw [oneTagWeightedMask_apply, abs_of_nonneg (mul_nonneg J W.1)]
  exact (mul_le_mul (oneHoleSmoothRep_le_one _ w n q) W.2 W.1 zero_le_one).trans_eq (one_mul 1)

end Symbols

end GroundCell

/-- The square sum of the first derivatives of a weighted mask is a bounded multiple of the square
of its successor, uniformly in the cell size. -/
theorem exists_oneTagWeightedMask_first_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C ≥ (1:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (m : ℝ),
      |m| ≤ A → ∀ δ' ≥ δ, ∀ q : SectorConfig (spectators M l),
      (∑ i, ∑ j, ((E.oneTagWeightedMaskFirst η hη c r_obs (2 * δ' / l) m).d i j q) ^ 2) ≤
        C ^ 2 * (E.oneTagWeightedMask η hη c r_obs (δ' / l) (m + 1) q) ^ 2 := by
  obtain ⟨B, hB, L, weight⟩ := oneHoleWeight_first_sq_le M η hη r_obs
  obtain ⟨K, hK, point⟩ := oneHole_weighted_cutoff_pointwise
  let D := 2 * (K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 + 2 * B * (A ^ 2 + A ^ 2))
  have hD : 0 ≤ D := by positivity
  refine ⟨1 + D, by linarith, L, ?_⟩
  intro l hlL hl E c m hm δ' hδ' q
  have hm2 : m ^ 2 ≤ A ^ 2 := sq_le_sq' (neg_le_of_abs_le hm) (le_of_abs_le hm)
  have mono (x : SectorConfig (spectators M l)) := E.oneHoleWeightRep_mono η hη c r_obs
    (show m ≤ m + 1 by linarith) (show m ≤ m + 1 by linarith) x
  have half (x : SectorConfig (spectators M l)) := E.oneHoleWeightRep_mono η hη c r_obs
    (show m ≤ m + 1 by linarith) (show m + 1/2 ≤ m + 1 by linarith) x
  have key := (point Λ l hl (reducePosition (Λ.supercell l hl) c) δ' (hδ.trans_le hδ') (spectators M l)
    (E.oneHoleWeightRep η hη c r_obs m m) (E.oneHoleWeightRep η hη c r_obs (m + 1) (m + 1))
    (first (E.oneHoleWeightFn_smooth η hη c r_obs m m)) (2 * B * (A ^ 2 + A ^ 2))
    (fun x => (abs_of_nonneg (mono x).1).trans_le (mono x).2)
    (fun x => (weight l hlL hl E c m m x).trans (mul_le_mul (by gcongr)
      (pow_le_pow_left₀ (half x).1 (half x).2 2) (sq_nonneg _) (by positivity))) q).2
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have scale : K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ') ^ 2 ≤ K * ‖toCoordCLM Λ‖ ^ 2 / (2 * δ) ^ 2 := by
    gcongr
  calc _ ≤ D := by simp only [D]; linarith
    _ ≤ (1 + D) ^ 2 := by nlinarith

namespace GroundCell

section Step

attribute [local instance] InnerProductSpace.complexToReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l
variable {gr : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {z : Cell}
  {width shift : ℝ} (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys)
  (r_obs : ℝ)

private theorem symbolColumnMult_loss {w w' m C : ℝ}
    (cost : ∀ q : SectorConfig n,
      (∑ i, ∑ j, ((E.oneTagWeightedMaskFirst η hη c r_obs w' m).d i j q) ^ 2) ≤
        C ^ 2 * (E.oneTagWeightedMask η hη c r_obs w (m + 1) q) ^ 2) (f : ColumnSpace S n) :
    (1/2:ℝ) * (∑ i, ∑ j, ‖columnMult S ((E.oneTagWeightedMaskFirst η hη c r_obs w' m).d i j) f‖ ^ 2) ≤
      ‖C • symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w (m + 1)) f‖ ^ 2 := by
  have sum := columnMult_sum_sq_le_of_pointwise
    (fun a : Fin n × Fin 3 => (E.oneTagWeightedMaskFirst η hη c r_obs w' m).d a.1 a.2)
    (E.oneTagWeightedMask η hη c r_obs w (m + 1)) (C := C ^ 2)
    (fun x => by rw [Fintype.sum_prod_type]; exact cost x) f
  rw [Fintype.sum_prod_type] at sum
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, symbolColumnMult_apply]
  have nonneg : 0 ≤ ∑ i, ∑ j,
      ‖columnMult S ((E.oneTagWeightedMaskFirst η hη c r_obs w' m).d i j) f‖ ^ 2 := by positivity
  linarith

theorem symbolColumnMult_split {w w' : ℝ} (hw : 0 < w) (h : 2 * w ≤ w') (m : ℝ)
    (f : ColumnSpace S n) : symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m) f =
      symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' (-1))
        (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w (m + 1)) f) := by
  rw [← symbolColumnMult_mul, E.oneTagWeightedMask_mul η hη c r_obs hw h, neg_add_cancel_comm_assoc]

theorem symbolColumnMult_mask_symbol {w w' : ℝ} (hw : 0 < w) (h : 2 * w ≤ w') (m : ℝ)
    (f : ColumnSpace S n) : symbolColumnMult S (oneHoleSmoothRep (reducePosition S c) w n)
      (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m) f) =
        symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m) f := by
  rw [← E.oneTagWeightedMask_zero η hη c r_obs w, ← symbolColumnMult_mul, mul_comm,
    E.oneTagWeightedMask_mul η hη c r_obs hw h, add_zero]

/-- The weighted mask as a step to its successor. -/
def oneTagStep (Q : E.OneHoleShiftedExteriorForm gr z width shift) {w₀ w w' m C : ℝ}
    (hw₀ : 0 < w₀) (h₀ : 2 * w₀ ≤ w') (hw : 0 < w) (h : 2 * w ≤ w') (hC : 1 ≤ C)
    (cost : ∀ q : SectorConfig n,
      (∑ i, ∑ j, ((E.oneTagWeightedMaskFirst η hη c r_obs w' m).d i j q) ^ 2) ≤
        C ^ 2 * (E.oneTagWeightedMask η hη c r_obs w (m + 1) q) ^ 2) :
    MaskStep (Q.evaluation.restrictScalars ℝ)
      (symbolColumnMult S (oneHoleSmoothRep (reducePosition S c) w₀ n))
      (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' m))
      (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w (m + 1))) C where
  factor := symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs w' (-1))
  formMask := (multForm Q (E.oneTagWeightedMaskFirst η hη c r_obs w' m)
    (E.oneTagWeightedMask_perm η hη c r_obs w' m)).restrictScalars ℝ
  loss := C • ContinuousLinearMap.id ℝ _
  nonneg := zero_le_one.trans hC
  factor_norm := (norm_symbolColumnMult_le zero_le_one
    (E.abs_oneTagWeightedMask_le_one η hη c r_obs w' (by norm_num))).trans hC
  loss_norm := norm_smul_id_le (zero_le_one.trans hC)
  split := E.symbolColumnMult_split η hη c r_obs hw h m
  compat := ContinuousLinearMap.ext fun u =>
    (evaluation_multForm Q (E.oneTagWeightedMaskFirst η hη c r_obs w' m)
      (E.oneTagWeightedMask_perm η hη c r_obs w' m) u).trans (symbolColumnMult_apply _ _).symm
  sym := symbolColumnMult_symmetric _
  fixed := E.symbolColumnMult_mask_symbol η hη c r_obs hw₀ h₀ m
  ims u := (oneHole_lift_cutoff_ims Q (E.oneTagWeightedMaskFirst η hη c r_obs w' m)
    (E.oneTagWeightedMask_perm η hη c r_obs w' m) u).trans_le
      (add_le_add_right (by exact E.symbolColumnMult_loss η hη c r_obs cost (Q.evaluation u)) _)

end Step

end GroundCell

end ThermalCrystals.Ground
