module

public import ThermalCrystals.Ground.TestedMode
public import ThermalCrystals.Ground.TwoTagLiftedForms
public import ThermalCrystals.Ground.TwoTagRegularity

/-! # Form vectors that a mask fixes

A form vector `Θ` with `J_i Θ = Θ` does not see the mask `J_i` in the form pairing
(`localTest`). Against such a vector the form at the tags `(0, y)` is the inner product of the form
space minus the change of the potential and the shift (`AxisPotential`). -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal ComplexConjugate
namespace ThermalCrystals.Ground.GroundCell
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

attribute [local instance] InnerProductSpace.complexToReal

/-- Multiplication by a real symbol is symmetric. -/
theorem symbolMult_symm {n : ℕ} (g : Rep n) (u v : ColumnSpace' S n) :
    inner ℂ (symbolMult S g u) v = inner ℂ u (symbolMult S g v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [symbolMult_ae g u, symbolMult_ae g v] with p h₁ h₂
  rw [h₁, h₂]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Real symbol multipliers commute on the column space. -/
theorem symbolMult_comm {n : ℕ} (g h : Rep n) (v : ColumnSpace' S n) :
    symbolMult S g (symbolMult S h v) = symbolMult S h (symbolMult S g v) := by
  rw [← symbolMult_mul, ← symbolMult_mul, mul_comm]

section Test

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ)
  {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {w C' : ℝ}
  (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (w / (l:ℝ)) C')

/-- Without weights the weighted mask is the mask. -/
theorem tagWeightedMask_zero (i : ℕ) (v : ColumnSpace' S nₛ) :
    symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i) v =
      Ground.twoHoleSmoothMask S nₛ (reducePosition S c) (reducePosition S R) ((8 * δ) / (2:ℝ) ^ i / (l:ℝ)) v := by
  have : Γ.tagWeightedMask η hη c R r_obs δ 0 0 i = twoHoleSmoothRep nₛ (reducePosition S c) (reducePosition S R)
      ((8 * δ) / (2:ℝ) ^ i / (l:ℝ)) := by
    refine ContinuousMap.ext fun x => ?_
    rw [tagWeightedMask, weightedMask_apply]
    have : Γ.twoHoleWeightRep η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs 0 0 x = 1 := by
      exact (congrArg₂ (· * ·) (Real.rpow_zero _) (Real.rpow_zero _)).trans (mul_one 1)
    rw [this, mul_one]
    rfl
  rw [this]
  exact twoHoleColumnMult_smoothRep _ _ _ _ _ v

/-- **A form vector that the mask `J_i` fixes does not see the mask in the form pairing.** -/
theorem localTest (i : ℕ) {Θ : Q.Carrier}
    (fixed : symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i) (Q.evaluation Θ) = Q.evaluation Θ) :
    LocalTest (realEvaluation Q) (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i))
      (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i)) Θ where
  fixed := fixed
  sym x := by
    refine congrArg Complex.re ((symbolMult_symm _ _ _).trans ?_)
    exact congrArg (inner ℂ x) fixed
  form x y h := by
    have slices (v : Q.Carrier) := ((Q.mem_domain_iff _).mpr ⟨v, rfl⟩).memH1
    have pair : inner ℂ Θ y = inner ℂ Θ x := by
      have h' : Q.evaluation y =
        symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i) (Q.evaluation x) := h
      rw [Q.represents, Q.represents, twoHoleShiftedFormPair, twoHoleShiftedFormPair, h',
        ← symbolMult_symm, fixed, tagWeightedMask_zero, Γ.twoHoleRegularFormPair_smoothMask_of_fixed _ _ _ _
          _ _ _ _ (slices Θ) (by rw [← tagWeightedMask_zero Γ η hη c R r_obs, fixed]) (slices x)]
    exact (inner_re_symm (𝕜 := ℂ) y Θ).trans
      ((congrArg Complex.re pair).trans (inner_re_symm (𝕜 := ℂ) Θ x))

end Test

section Axis

/-- `A y` is minus the change of the potential from the tags `(0, 0)` to the tags `(0, y)`, where a
mask `T` lives: against a vector that `T` fixes, the form at `(0, y)` is the inner product of the
form space, minus `A y`, minus the shift. -/
structure AxisPotential {hn : 2 ≤ M.q * l ^ 3}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    (Q : Γ.TagForm hn gr c R w C')
    (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (r : ℝ)
    (A : Phys → ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) : Prop where
  cont : ContinuousOn A (ball 0 r)
  bound : ∃ B, ∀ y ∈ ball (0 : Phys) r, ‖A y‖ ≤ B
  form : ∀ y ∈ ball (0 : Phys) r, ∀ u Θ : Q.Carrier, T (Q.evaluation Θ) = Q.evaluation Θ →
    (Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 y (Q.evaluation u)
        (Q.evaluation Θ)).re =
      (inner ℂ u Θ).re - (inner ℂ (A y (Q.evaluation u)) (Q.evaluation Θ)).re -
        C' * (inner ℂ (Q.evaluation u) (Q.evaluation Θ)).re

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ)
variable {a b C C' r : ℝ} {K last : ℕ} {hn : 2 ≤ M.q * l ^ 3}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {F : Phys × Phys → C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)}

/-- The weighted masks commute with the potential. -/
theorem symbol_potential_comm (hδ : 0 < δ) (p q : ℝ) {i m : ℕ} (hm : m ≤ last)
    (G : C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)) (x : ColumnSpace' S nₛ) :
    symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        ((-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) G) x) =
      (-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) G)
        (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i) x) := by
  rw [_root_.neg_apply, _root_.neg_apply, map_neg, exteriorMult_apply, symbolMult_comm]

private theorem neg_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : H →L[ℝ] H)
    (x y : H) {t a c : ℝ} (h : t = a + (inner ℂ (A x) y).re - c) :
    t = a - (inner ℂ ((-A) x) y).re - c := by
  rw [h, _root_.neg_apply, inner_neg_left, Complex.neg_re, sub_neg_eq_add]

private theorem near_axis {y : Phys} (hy : y ∈ ball (0 : Phys) r) : ‖((0 : Phys), y)‖ < r := by
  have small := mem_ball_zero_iff.mp hy
  exact max_lt (by rw [norm_zero]; exact (norm_nonneg _).trans_lt small) small

private theorem axis_form (Q : Γ.TagForm hn gr c R ((8 * δ) / (2:ℝ) ^ last) C') (hδ : 0 < δ)
    (jets : IncrementJets Γ (Nat.sub_add_cancel hn).symm gr η c R r_obs
      ((8 * δ) / (2:ℝ) ^ last) a C K F)
    (mat : JointPotentialMatrix Q b) (p q : ℝ) {i m : ℕ} (him : i + 1 ≤ m) (hm : m ≤ last)
    (hra : r ≤ a) (hrb : r ≤ b) {y : Phys} (hy : y ∈ ball (0 : Phys) r) (u Θ : Q.Carrier)
    (fixed : symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i) (Q.evaluation Θ) = Q.evaluation Θ) :
    (Γ.twoHoleRegularFormPair (Nat.sub_add_cancel hn).symm gr (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (centreCharge M c) (centreCharge M R) 0 y (Q.evaluation u)
        (Q.evaluation Θ)).re =
      (inner ℂ u Θ).re - (inner ℂ ((-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ
        hm) (F (0, y))) (Q.evaluation u)) (Q.evaluation Θ)).re -
        C' * (inner ℂ (Q.evaluation u) (Q.evaluation Θ)).re := by
  have size := near_axis hy
  have mask : symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m))
      (Q.evaluation Θ) = Q.evaluation Θ := by
    rw [← fixed, symbolMult_comm, Γ.tagWeightedMask_absorb η hη c R r_obs δ hδ p q him]
  have read := Γ.regularForm_eq mat (size.le.trans hrb)
    (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F (0, y))
    (jets.value _ (mem_ball_zero_iff.mpr (size.trans_le hra))) u Θ mask
  rw [twoHoleSiteCharge_reducePosition, twoHoleSiteCharge_reducePosition] at read
  exact neg_form _ _ _ read

/-- The regular potential on the axis `x = 0` of a system. -/
theorem axisPotential (Q : Γ.TagForm hn gr c R ((8 * δ) / (2:ℝ) ^ last) C') (hδ : 0 < δ)
    (hC : 0 ≤ C)
    (jets : IncrementJets Γ (Nat.sub_add_cancel hn).symm gr η c R r_obs
      ((8 * δ) / (2:ℝ) ^ last) a C K F)
    (mat : JointPotentialMatrix Q b) (p q : ℝ) {i m : ℕ} (him : i + 1 ≤ m) (hm : m ≤ last)
    (hra : r ≤ a) (hrb : r ≤ b) :
    Γ.AxisPotential Q (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)) r fun y =>
      -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F (0, y)) where
  cont := ((exteriorMult S _).continuous.comp_continuousOn (jets.smooth.continuousOn.comp
    (by fun_prop) fun _ hy => mem_ball_zero_iff.mpr ((near_axis hy).trans_le hra))).neg
  bound := by
    obtain ⟨B, -, bound⟩ := Γ.exists_potential_bound η hη c R r_obs δ jets hC hδ hm
    exact ⟨B, fun y hy => bound _ (mem_ball_zero_iff.mpr ((near_axis hy).trans_le hra))⟩
  form _ hy u Θ fixed := Γ.axis_form η hη c R r_obs δ Q hδ jets mat p q him hm hra hrb hy u Θ fixed

end Axis

end ThermalCrystals.Ground.GroundCell
