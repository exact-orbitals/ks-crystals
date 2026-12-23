module

public import ThermalCrystals.Ground.ExteriorMultiplier
public import ThermalCrystals.Ground.TwoTagEnergyStep
public import ThermalCrystals.Ground.ConormalSpectatorMask
public import ThermalCrystals.Ground.ConormalSpectatorMultiplier
public import ThermalCrystals.Ground.TwoHoleTailPads
public import ThermalCrystals.L2Norm

/-! # The weighted masks of the column

The mask `J_i 𝔐^p 𝔖^q` is bounded by its successor `J_{i+1} 𝔐^(p+1) 𝔖^(q+1)`
(`exists_weightedMask_le`): the quotient is bounded by one, and the localization error of the form
is a bounded multiple of the successor, with a constant that does not depend on the cell size. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Ground

section Real

attribute [local instance] InnerProductSpace.complexToReal

/-- A complex linear operator, as a real linear operator between the real Hilbert spaces. -/
abbrev realOperator {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : F →L[ℂ] H) : F →L[ℝ] H :=
  A.restrictScalars ℝ

end Real

namespace GroundCell
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

section Symbols

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys)
  (Z ζ r_obs p q p' q' δ : ℝ)

theorem twoHoleMaskRep_nonneg (δ : ℝ) (x : SectorConfig nₛ) :
    0 ≤ twoHoleMaskRep (M := M) (hl := hl) c R δ x :=
  twoHoleSmoothRep_nonneg nₛ (reducePosition S c) (reducePosition S R) (δ / (l : ℝ)) x

theorem twoHoleMaskRep_le_one (δ : ℝ) (x : SectorConfig nₛ) :
    twoHoleMaskRep (M := M) (hl := hl) c R δ x ≤ 1 :=
  twoHoleSmoothRep_le_one nₛ (reducePosition S c) (reducePosition S R) (δ / (l : ℝ)) x

/-- A finer mask is one on the support of every mask at least twice as coarse. -/
theorem twoHoleMaskRep_mul {δ δ' : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ δ') (x : SectorConfig nₛ) :
    twoHoleMaskRep (M := M) (hl := hl) c R δ x * twoHoleMaskRep (M := M) (hl := hl) c R δ' x =
      twoHoleMaskRep (M := M) (hl := hl) c R δ' x := by
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  refine twoHoleSmoothRep_mul_of_scale nₛ (reducePosition S c) (reducePosition S R) (div_pos hδ lpos)
    (div_pos (by linarith) lpos) ?_ x
  rw [mul_div_assoc', mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) lpos.le

private theorem scale_le {δ : ℝ} (hδ : 0 < δ) {i m : ℕ} (h : i + 1 ≤ m) :
    2 * ((8 * δ) / (2:ℝ) ^ m) ≤ (8 * δ) / (2:ℝ) ^ i := by
  have p : (2:ℝ) ^ (i + 1) ≤ 2 ^ m := pow_le_pow_right₀ one_le_two h
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 8 * δ)
  rw [pow_succ] at this
  linarith

private theorem weight_add (x : SectorConfig nₛ) :
    E.twoHoleWeightRep η hη c R Z ζ r_obs p q x * E.twoHoleWeightRep η hη c R Z ζ r_obs p' q' x =
      E.twoHoleWeightRep η hη c R Z ζ r_obs (p + p') (q + q') x := by
  let y : Fin nₛ → Cell := fun k => (x k).1
  have F0 := zero_lt_one.trans_le (E.one_le_twoHoleFieldFn η c R Z ζ r_obs y)
  have G0 : 0 < twoHoleCountFn (hl := hl) c R y := zero_lt_one.trans_le
    (one_le_twoHoleCountMajorant l (reducePosition S c) (reducePosition S R) y)
  change (E.twoHoleFieldFn η c R Z ζ r_obs y ^ p * twoHoleCountFn (hl := hl) c R y ^ q) *
      (E.twoHoleFieldFn η c R Z ζ r_obs y ^ p' * twoHoleCountFn (hl := hl) c R y ^ q') =
    E.twoHoleFieldFn η c R Z ζ r_obs y ^ (p + p') * twoHoleCountFn (hl := hl) c R y ^ (q + q')
  rw [Real.rpow_add F0, Real.rpow_add G0]
  ring

private theorem weight_mono (hp : p ≤ p') (hq : q ≤ q') (x : SectorConfig nₛ) :
    0 ≤ E.twoHoleWeightRep η hη c R Z ζ r_obs p q x ∧
      E.twoHoleWeightRep η hη c R Z ζ r_obs p q x ≤ E.twoHoleWeightRep η hη c R Z ζ
          r_obs p' q' x := by
  let y : Fin nₛ → Cell := fun k => (x k).1
  have F1 := E.one_le_twoHoleFieldFn η c R Z ζ r_obs y
  have G1 : 1 ≤ twoHoleCountFn (hl := hl) c R y :=
    one_le_twoHoleCountMajorant l (reducePosition S c) (reducePosition S R) y
  have a0 := Real.rpow_nonneg (zero_le_one.trans F1) p
  have b0 := Real.rpow_nonneg (zero_le_one.trans G1) q
  exact ⟨mul_nonneg a0 b0, mul_le_mul (Real.rpow_le_rpow_of_exponent_le F1 hp)
    (Real.rpow_le_rpow_of_exponent_le G1 hq) b0 (Real.rpow_nonneg (zero_le_one.trans F1) p')⟩

private theorem weight_zero (x : SectorConfig nₛ) :
    E.twoHoleWeightRep η hη c R Z ζ r_obs 0 0 x = 1 := by
  change (_:ℝ) ^ (0:ℝ) * (_:ℝ) ^ (0:ℝ) = 1
  rw [Real.rpow_zero, Real.rpow_zero, one_mul]

theorem weightedMask_apply (i : ℕ) (x : SectorConfig nₛ) :
    E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i x =
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) x *
        E.twoHoleWeightRep η hη c R Z ζ r_obs p q x := rfl

/-- A mask times a finer weighted mask: the depths collapse and the exponents add. -/
theorem weightedMask_mul (hδ : 0 < δ) {i j : ℕ} (hij : i + 1 ≤ j) (x : SectorConfig nₛ) :
    E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i x * E.twoHoleWeightedMask η hη c R Z ζ
        r_obs p' q' δ j x =
      E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + p') (q + q') δ i x := by
  have plateau := twoHoleMaskRep_mul (M := M) (hl := hl) c R
    (by positivity : 0 < (8 * δ) / (2:ℝ) ^ j) (scale_le hδ hij) x
  rw [weightedMask_apply, weightedMask_apply, weightedMask_apply,
    ← E.weight_add η hη c R Z ζ r_obs p q p' q' x]
  linear_combination (E.twoHoleWeightRep η hη c R Z ζ r_obs p q x *
    E.twoHoleWeightRep η hη c R Z ζ r_obs p' q' x) * plateau

theorem maskRep_mul_weightedMask (hδ : 0 < δ) {i j : ℕ} (hij : i + 1 ≤ j) (x : SectorConfig nₛ) :
    twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ j) x *
        E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i x =
      E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i x := by
  have plateau := twoHoleMaskRep_mul (M := M) (hl := hl) c R
    (by positivity : 0 < (8 * δ) / (2:ℝ) ^ j) (scale_le hδ hij) x
  rw [weightedMask_apply, ← mul_assoc, plateau]

theorem weightedMask_nonneg (i : ℕ) (x : SectorConfig nₛ) :
    0 ≤ E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i x :=
  mul_nonneg (twoHoleMaskRep_nonneg c R _ x) (E.weight_mono η hη c R Z ζ r_obs p q p q
      le_rfl le_rfl x).1

/-- Negative weights are bounded by one. -/
theorem abs_weightedMask_le_one (hp : p ≤ 0) (hq : q ≤ 0) (i : ℕ) (x : SectorConfig nₛ) :
    |E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i x| ≤ 1 := by
  rw [abs_of_nonneg (E.weightedMask_nonneg η hη c R Z ζ r_obs p q δ i x), weightedMask_apply]
  have w := E.weight_mono η hη c R Z ζ r_obs p q 0 0 hp hq x
  rw [weight_zero] at w
  exact (mul_le_mul (twoHoleMaskRep_le_one c R _ x) w.2 w.1 zero_le_one).trans_eq (one_mul 1)

end Symbols

/-- The square sum of the first derivatives of a weighted mask is a bounded multiple of the square
of its successor, uniformly in the cell size. -/
theorem exists_weightedMask_le (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs A : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl) (c R :
        Phys) (Z ζ p q : ℝ),
      |p| ≤ A → |q| ≤ A → ∀ i ≤ m, ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ a, ∑ j, ((E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i).d a j x) ^ 2) ≤
        C ^ 2 * (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1) x) ^ 2 := by
  obtain ⟨B, hB, K, hK, L, bound⟩ := twoHoleWeightedMask_first_sq_le_uniform M η hη r_obs
  let D := 2 * (2 * B * (A ^ 2 + A ^ 2)) + K * ((2:ℝ) ^ m) ^ 2 / (8 * δ) ^ 2
  have hD : 0 ≤ D := by positivity
  refine ⟨1 + D, by linarith, L, ?_⟩
  intro l hlL hl E c R Z ζ p q hp hq i hi x
  refine (bound l hlL hl E c R Z ζ p q δ hδ i x).trans ?_
  have hp2 : p ^ 2 ≤ A ^ 2 := sq_le_sq' (neg_le_of_abs_le hp) (le_of_abs_le hp)
  have hq2 : q ^ 2 ≤ A ^ 2 := sq_le_sq' (neg_le_of_abs_le hq) (le_of_abs_le hq)
  have const : 2 * (2 * B * (p ^ 2 + q ^ 2)) + K / ((8 * δ) / (2:ℝ) ^ i) ^ 2 ≤ (1 + D) ^ 2 := by
    have scale : K / ((8 * δ) / (2:ℝ) ^ i) ^ 2 ≤ K * ((2:ℝ) ^ m) ^ 2 / (8 * δ) ^ 2 := by
      rw [div_pow, div_div_eq_mul_div]
      have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 ^ i) (pow_le_pow_right₀ one_le_two hi) 2
      gcongr
    have first : 2 * (2 * B * (p ^ 2 + q ^ 2)) ≤ 2 * (2 * B * (A ^ 2 + A ^ 2)) := by gcongr
    calc _ ≤ D := add_le_add first scale
      _ ≤ (1 + D) ^ 2 := by nlinarith
  have w := E.weight_mono η hη c R Z ζ r_obs p (q + 1/2) (p + 1) (q + 1)
      (by linarith) (by linarith) x
  have m0 := twoHoleMaskRep_nonneg (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + 1)) x
  refine mul_le_mul const ?_ (sq_nonneg _) (sq_nonneg _)
  exact pow_le_pow_left₀ (mul_nonneg m0 w.1) (mul_le_mul_of_nonneg_left w.2 m0) 2

section Step

attribute [local instance] InnerProductSpace.complexToReal

variable {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {X Y : Cell} {δ' C' : ℝ}

/-- The evaluation of the form space, as a real linear operator. -/
abbrev realEvaluation {E : GroundCell M l hl} {gr : GreenLocalRepresentative S E.cell.green}
    (Q : E.NormingExteriorForm hN gr X Y δ' C') := realOperator Q.evaluation

private theorem real_symmetric (g : Rep nₛ) : (symbolMult S g).toLinearMap.IsSymmetric := by
  intro u v
  have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleColumnMult S g)
  exact congrArg Complex.re (sym u v)

/-- The localization formula of the form space for a symmetric multiplier. -/
private theorem ims_norm (Q : E.NormingExteriorForm hN gr X Y δ' C') {g : Rep nₛ}
    (A : FirstDerivatives S g) (sg : ∀ (π : Equiv.Perm (Fin nₛ)) q, g (q ∘ π) = g q)
        (u : Q.Carrier) :
    ‖conormalSpectatorMap Q A sg u‖ ^ 2 =
      inner ℝ u (conormalSpectatorMap Q A sg (conormalSpectatorMap Q A sg u)) +
        (∑ i, ∑ j, ‖twoHoleColumnMult S (A.d i j) (Q.evaluation u)‖ ^ 2) / 2 := by
  have read (a b : Q.Carrier) : referenceChartPair Q a b 0 = inner ℂ a b := (Q.represents a b).symm
  have h := referenceChartPair_ims (Q := Q) A sg (conormalSpectatorMap Q A sg)
    (conormalSpectatorMap_act Q A sg) 0 u
  rw [read, read] at h
  have sq : (inner ℂ (conormalSpectatorMap Q A sg u) (conormalSpectatorMap Q A sg u)).re =
      ‖conormalSpectatorMap Q A sg u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [sq] at h
  rw [h, real_inner_comm]
  rfl

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ r_obs p q δ : ℝ)

theorem symbolMult_split (hδ : 0 < δ) (i : ℕ) (f : ColumnSpace' S nₛ) :
    symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i) f =
      symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs (-1) (-1) δ i)
        (symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1)) f) := by
  rw [← symbolMult_mul]
  have same : E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i =
      E.twoHoleWeightedMask η hη c R Z ζ r_obs (-1) (-1) δ i *
        E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1) := by
    ext x
    rw [ContinuousMap.mul_apply, E.weightedMask_mul η hη c R Z ζ r_obs _ _ _ _ δ hδ le_rfl x,
      neg_add_cancel_comm_assoc, neg_add_cancel_comm_assoc]
  rw [← same]

theorem symbolMult_mask_weight (hδ : 0 < δ) {i m : ℕ} (him : i + 1 ≤ m) (f : ColumnSpace' S nₛ) :
    symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m))
        (symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i) f) =
      symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i) f := by
  rw [← symbolMult_mul]
  have same : twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m) *
      E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i = E.twoHoleWeightedMask η hη c R Z ζ
          r_obs p q δ i := by
    ext x
    exact E.maskRep_mul_weightedMask η hη c R Z ζ r_obs p q δ hδ him x
  rw [same]

private theorem weightedMask_loss {C : ℝ} (i : ℕ)
    (first : ∀ x : SectorConfig nₛ,
      (∑ a, ∑ j, ((E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i).d a j x) ^ 2) ≤
        C ^ 2 * (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1) x) ^ 2)
    (f : ColumnSpace' S nₛ) :
    (∑ a, ∑ j, ‖twoHoleColumnMult S
        ((E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i).d a j) f‖ ^ 2) / 2 ≤
      ‖C • symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1)) f‖ ^ 2 := by
  have sum := twoHoleColumnMult_sum_sq_le
    (fun a : Fin nₛ × Fin 3 => (E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i).d a.1 a.2)
    (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1)) (c := C)
    (fun x => by rw [Fintype.sum_prod_type]; exact first x) f
  rw [Fintype.sum_prod_type] at sum
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have nonneg : 0 ≤ ∑ a, ∑ j, ‖twoHoleColumnMult S
      ((E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i).d a j) f‖ ^ 2 := by positivity
  exact (half_le_self nonneg).trans sum

/-- The weighted mask `J_i 𝔐^p 𝔖^q` as a step to its successor. -/
def weightedMaskStep (Q : E.NormingExteriorForm hN gr X Y δ' C') (hδ : 0 < δ) {i m : ℕ} (him : i + 1 ≤ m)
    {C : ℝ} (hC : 1 ≤ C)
    (first : ∀ x : SectorConfig nₛ,
      (∑ a, ∑ j, ((E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i).d a j x) ^ 2) ≤
        C ^ 2 * (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1) x) ^ 2) :
    MaskStep (realEvaluation Q)
      (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m)))
      (symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs p q δ i))
      (symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs (p + 1) (q + 1) δ (i + 1))) C where
  factor := symbolMult S (E.twoHoleWeightedMask η hη c R Z ζ r_obs (-1) (-1) δ i)
  formMask := (conormalSpectatorMap Q (E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i)
    (E.twoHoleWeightedMask_perm η hη c R Z ζ r_obs p q δ i)).restrictScalars ℝ
  loss := C • ContinuousLinearMap.id ℝ _
  nonneg := zero_le_one.trans hC
  factor_norm := (norm_symbolMult_le zero_le_one
    (E.abs_weightedMask_le_one η hη c R Z ζ r_obs (-1) (-1) δ (by norm_num) (by norm_num) i)).trans hC
  loss_norm := norm_smul_id_le (zero_le_one.trans hC)
  split := E.symbolMult_split η hη c R Z ζ r_obs p q δ hδ i
  compat := ContinuousLinearMap.ext fun u => conormalSpectatorMap_act Q _ _ u
  sym := by exact real_symmetric _
  fixed := E.symbolMult_mask_weight η hη c R Z ζ r_obs p q δ hδ him
  ims := fun u => by
    exact (E.ims_norm Q (E.twoHoleWeightedMaskFirst η hη c R Z ζ r_obs p q δ i)
      (E.twoHoleWeightedMask_perm η hη c R Z ζ r_obs p q δ i) u).trans_le
        (add_le_add_right (E.weightedMask_loss η hη c R Z ζ r_obs p q δ i first (Q.evaluation u)) _)

end Step

end GroundCell

end ThermalCrystals.Ground
