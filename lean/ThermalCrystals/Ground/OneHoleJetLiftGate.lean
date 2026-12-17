import ThermalCrystals.Ground.OneHoleJetLiftMoments
import ThermalCrystals.Ground.OneHoleJetRowChart

/-! # Physical spectator IMS on the real one-hole lift

Use the unscaled evaluation of the shifted form. Its scalar shift commutes
with the gate. The kinetic loss is one half the sum of all spectator
derivative squares and is controlled by the half-width mass with one extra
count power.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
attribute [local instance] InnerProductSpace.complexToReal

private theorem weighted_column_symmetric {S : Lattice} {n : ℕ} (U : Rep n)
    (K : ColumnSpace S n →L[ℝ] ColumnSpace S n)
    (act : ∀ v, K v = columnMult S U v) : K.toLinearMap.IsSymmetric := by
  let A : InnerProductSpace ℝ (ColumnSpace S n) := inferInstance
  let B : InnerProductSpace ℝ (ColumnSpace S n) := InnerProductSpace.complexToReal
  have pair (x y : ColumnSpace S n) : @inner ℝ _ A.toInner x y = (inner ℂ x y).re := by
    have eq : @inner ℝ _ A.toInner x y = @inner ℝ _ B.toInner x y :=
      (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
        _ _ A x y).trans
      (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
        _ _ B x y).symm
    exact eq.trans (real_inner_eq_re_inner ℂ x y)
  intro u v
  have h : inner ℂ (K u) v = inner ℂ u (K v) := by
    rw [act u, act v, ← gateCLM_apply, ← gateCLM_apply,
      ← ContinuousLinearMap.adjoint_inner_left, gateCLM_adjoint]
  exact (pair (K u) v).trans ((congrArg Complex.re h).trans (pair u (K v)).symm)

private theorem weighted_column_cost {S : Lattice} {n : ℕ}
    (d : Fin n → Fin 3 → Rep n) (T : Rep n) {C : ℝ}
    (cost : ∀ q : SectorConfig n, (∑ i, ∑ j, (d i j q)^2) ≤ 2 * C * (T q)^2)
    (v : ColumnSpace S n) :
    (1/2 : ℝ) * (∑ i, ∑ j, ‖columnMult S (d i j) v‖^2) ≤ C * ‖columnMult S T v‖^2 := by
  have paid := columnMult_sum_sq_le_of_pointwise (S := S) (ι := Fin n × Fin 3)
    (fun ij => d ij.1 ij.2) T (C := 2*C)
    (fun q => by rw [Fintype.sum_prod_type]; exact cost q) v
  rw [Fintype.sum_prod_type] at paid
  exact (mul_le_mul_of_nonneg_left paid (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
    (by ring)

section Cell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {z : Cell} {width shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g z width shift)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

/-- The realized IMS identity includes the shift and has the physical
coefficient, since the lift uses evaluation without a square-root scaling. -/
theorem oneHole_lift_gate_ims {gate : Rep n} (d : FirstDerivatives S gate)
    (sym : ∀ (π : Equiv.Perm (Fin n)) q, gate (q ∘ π) = gate q) (f : Q.Carrier) :
    ‖gateForm Q d sym f‖ ^ 2 = inner ℝ f (gateForm Q d sym (gateForm Q d sym f)) +
      (1/2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (d.d i j) (Q.evaluation f)‖ ^ 2 := by
  let κ := shift + oneHoleNuclearPart M l hl g z 0
  have pair (a b : Q.Carrier) : inner ℝ a b =
      (E.oneHoleShiftedFormPair g z κ 0 (Q.evaluation a) (Q.evaluation b)).re :=
    (real_inner_eq_re_inner ℂ a b).trans (congrArg Complex.re (Q.represents a b))
  have both (v : ColumnSpace S n) :
      inner ℂ (columnMult S gate v) (columnMult S gate v) =
        inner ℂ (columnMult S gate (columnMult S gate v)) v := by
    simp only [← gateCLM_apply]
    rw [← ContinuousLinearMap.adjoint_inner_left, gateCLM_adjoint]
  have ims := E.oneHoleRegularFormPair_gate_ims g z width (twoHoleSiteCharge M l hl z)
    0 d sym (Q.evaluation_mem f)
  rw [← real_inner_self_eq_norm_sq (gateForm Q d sym f),
    ← real_inner_comm f (gateForm Q d sym (gateForm Q d sym f)), pair, pair]
  simp only [evaluation_gateForm, GroundCell.oneHoleShiftedFormPair, Complex.add_re, both, ims]
  ring

/-- A pointwise budget on the derivative of a weighted target gate supplies
the real operator on the carrier, the test support and the IMS inequality.
The ambient maps have exactly the order of composition used in the cutoff
mass estimates. -/
theorem oneHole_lift_gate_of_cost {w w' : ℝ} (hw : 0 < w)
    (W T : Rep n) (dW : FirstDerivatives S W)
    (perm : ∀ (π : Equiv.Perm (Fin n)) q, W (q ∘ π) = W q)
    {C : ℝ} (hC : 0 ≤ C)
    (cost : ∀ q : SectorConfig n,
      (∑ i, ∑ j, (((oneHoleSmoothFirstDerivatives S n z w).mul dW).d i j q) ^ 2) ≤
        2 * C * ((oneHoleSmoothRep z w' n * T) q) ^ 2) :
    let I := Q.evaluation.restrictScalars ℝ
    let K := ((gateCLM S n W).comp (oneHoleSmoothMask S n z w)).restrictScalars ℝ
    let J := ((gateCLM S n T).comp (oneHoleSmoothMask S n z w')).restrictScalars ℝ
    ∃ A : Q.Carrier →L[ℝ] Q.Carrier, I.comp A = K.comp I ∧ K.toLinearMap.IsSymmetric ∧
      (∀ f, OneHoleFormDomain z w (Q.evaluation (A (A f)))) ∧
      ∀ f, ‖A f‖ ^ 2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖ ^ 2 := by
  intro I K J
  let U := oneHoleSmoothRep z w n * W
  let d : FirstDerivatives S U := (oneHoleSmoothFirstDerivatives S n z w).mul dW
  have sym : ∀ (π : Equiv.Perm (Fin n)) q, U (q ∘ π) = U q :=
    rep_mul_perm (oneHoleSmoothRep_perm z w n) perm
  let A := (gateForm Q d sym).restrictScalars ℝ
  have applyK (v : ColumnSpace S n) : K v = columnMult S U v := by
    change gateCLM S n W (oneHoleSmoothMask S n z w v) = _
    rw [gateCLM_apply, oneHoleSmoothMask_eq_columnMult, columnMult_comm]
    exact (columnMult_gate_mul _ _ _).symm
  have applyJ (v : ColumnSpace S n) :
      J v = columnMult S (oneHoleSmoothRep z w' n * T) v := by
    change gateCLM S n T (oneHoleSmoothMask S n z w' v) = _
    rw [gateCLM_apply, oneHoleSmoothMask_eq_columnMult, columnMult_comm]
    exact (columnMult_gate_mul _ _ _).symm
  have ev (f : Q.Carrier) : Q.evaluation (A f) = columnMult S U (Q.evaluation f) :=
    evaluation_gateForm Q d sym f
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro f
    exact (ev f).trans (applyK (I f)).symm
  · exact weighted_column_symmetric U K applyK
  · intro f
    have dom := Q.evaluation_mem (A (A f))
    refine ⟨dom.fermion, dom.memH1, dom.kin_summable, ?_⟩
    rw [ev (A f)]
    dsimp only [U]
    rw [columnMult_gate_mul, ← oneHoleSmoothMask_eq_columnMult]
    exact oneHoleSmoothMask_exterior S n z hw _
  · intro f
    have eq : ‖A f‖ ^ 2 = inner ℝ f (A (A f)) +
        (1/2 : ℝ) * ∑ i, ∑ j, ‖columnMult S (d.d i j) (Q.evaluation f)‖ ^ 2 :=
      oneHole_lift_gate_ims Q d sym f
    rw [eq, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hC, applyJ]
    exact add_le_add le_rfl (weighted_column_cost d.d (oneHoleSmoothRep z w' n * T)
      (C := C) cost (Q.evaluation f))

end Cell

open LiftRegularity Metric Set

private theorem cut_scaled_error {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (J : H →L[ℝ] H)
    {C : ℝ} (hC : 0 ≤ C) (χ : Cutoff n) (v : Column n H) :
    ‖cutColumn χ ((Real.sqrt C • J).compLpL 2 volume v)‖ ^ 2 =
      C * ‖cutColumn χ (J.compLpL 2 volume v)‖ ^ 2 := by
  have scale (w : Column n H) : (Real.sqrt C • J).compLpL 2 volume w =
      Real.sqrt C • (J.compLpL 2 volume w) := by
    apply Lp.ext
    filter_upwards [(Real.sqrt C • J).coeFn_compLpL w,
      Lp.coeFn_smul (Real.sqrt C) (J.compLpL 2 volume w), J.coeFn_compLpL w] with x a b c
    exact a.trans ((congrArg (fun y : H => Real.sqrt C • y) c).symm.trans b.symm)
  rw [← cutColumn_compLp, ← cutColumn_compLp, scale, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hC]

end ThermalCrystals.Ground
