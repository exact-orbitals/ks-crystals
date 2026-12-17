import ThermalCrystals.Ground.OneHoleJetLiftGate
import ThermalCrystals.Ground.NormingFormMultiplier
import ThermalCrystals.Ground.OneHoleFormTrace

/-! # Full-width form bound from an interior mixed graph

The smooth gate and its complementary gate are applied on the same
shifted carrier. Their squares add to four. The IMS error is controlled
by the full configuration gradient, uniformly in the spectator number.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic LiftRegularity
open private complement complement_pos complementD complement_cost
  from ThermalCrystals.Ground.NormingFormMultiplier
open private oneHoleShiftedExteriorForm_norm_sq from ThermalCrystals.Ground.OneHoleFormTrace
attribute [local instance] InnerProductSpace.complexToReal

private theorem unit_column {S : Lattice} {n : ℕ} (u : ColumnSpace S n) :
    columnMult S (1 : Rep n) u = u := by
  apply Lp.ext
  filter_upwards [columnMult_ae (1 : Rep n) u] with p h
  rw [h]
  change ((1:ℝ) : ℂ) * u p = u p
  simp

private theorem gate_gradient_column {S : Lattice} {n : ℕ} {b : Rep n}
    (D : FirstDerivatives S b) {L : ℝ} (bound : ∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ L)
    (u : ColumnSpace S n) :
    (∑ i, ∑ j, ‖columnMult S (D.d i j) u‖^2) ≤ L*‖u‖^2 := by
  have h := columnMult_sum_sq_le_of_pointwise (S := S) (ι := Fin n × Fin 3)
    (fun ij => D.d ij.1 ij.2) (1 : Rep n) (C := L) (fun q => by
      rw [Fintype.sum_prod_type]
      change _ ≤ L * (1:ℝ)^2
      simpa only [one_pow,mul_one] using bound q) u
  rwa [Fintype.sum_prod_type,unit_column] at h

private theorem transverse_mass {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (v : Column N H) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

private theorem transverse_norm_bound {m : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (u : energyGraph m I) :
    ‖energyTransverse I u‖ ≤ ‖u‖ := by
  change ‖u.val.ofLp.1‖ ≤ ‖u.val‖
  exact WithLp.norm_fst_le _ u.val

private theorem gate_square_bound {a b f g x y r : ℝ}
    (ha : a = f + 1/2*x) (hb : b = g + 1/2*y)
    (hx : x ≤ r) (hy : y ≤ r) (h : 0 ≤ b) :
    a ≤ (f + g) + r := by
  linarith only [ha, hb, hx, hy, h]

section Cell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {z : Cell} {width shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g z width shift)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

theorem oneHole_lift_gate_norm {b : Rep n} (D : FirstDerivatives S b)
    (hb : ∀ q, |b q| ≤ 1) (sym : ∀ (π : Equiv.Perm (Fin n)) q, b (q ∘ π) = b q)
    {L : ℝ} (bound : ∀ q, ∑ i, ∑ j, (D.d i j q)^2 ≤ L) (u : Q.Carrier) :
    ‖gateForm Q D sym u‖^2 ≤ 4*‖u‖^2 + L*‖Q.evaluation u‖^2 := by
  let a := complement b
  let d := complementD D hb
  have sy (π : Equiv.Perm (Fin n)) (q) : a (q ∘ π) = a q := by
    simp [a,complement,sym]
  let A := gateForm Q D sym
  let B := gateForm Q d sy
  have part : A (A u) + B (B u) = (4:ℂ) • u := by
    apply Q.evaluation_injective'
    simp only [map_add,map_smul,A,B,evaluation_gateForm]
    let f := Q.evaluation u
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (columnMult S b (columnMult S b f))
        (columnMult S a (columnMult S a f)),Lp.coeFn_smul (4:ℂ) f,
      columnMult_ae b (columnMult S b f),columnMult_ae a (columnMult S a f),
      columnMult_ae b f,columnMult_ae a f] with p add sm bb aa bf af
    change (columnMult S b (columnMult S b f) + columnMult S a (columnMult S a f)) p =
      ((4:ℂ) • f) p
    rw [add,sm]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,bb,aa,bf,af]
    have eq : (b p.2.2)^2 + (a p.2.2)^2 = 4 := by
      change _ + (Real.sqrt _)^2 = 4
      rw [Real.sq_sqrt (complement_pos hb _).le]
      ring
    have ec := congrArg Complex.ofReal eq
    push_cast at ec
    linear_combination (f p)*ec
  have pair : inner ℝ u (A (A u)) + inner ℝ u (B (B u)) = 4*‖u‖^2 := by
    have four : (4 : ℂ) • u = (4 : ℝ) • u := by
      simpa only [Complex.ofReal_ofNat] using (Complex.coe_smul (4 : ℝ) u)
    rw [← inner_add_right, part, four, inner_smul_right, real_inner_self_eq_norm_sq]
  have main := gate_gradient_column D bound (Q.evaluation u)
  have rest := gate_gradient_column d (L := L)
    (fun q => (complement_cost D hb q).trans (bound q)) (Q.evaluation u)
  have first := oneHole_lift_gate_ims Q D sym u
  have second := oneHole_lift_gate_ims Q d sy u
  have pos := sq_nonneg ‖B u‖
  have total := gate_square_bound first second main rest pos
  exact total.trans_eq (congrArg (fun t => t + L*‖Q.evaluation u‖^2) pair)

/-- Read a full-width form level. Only the interior carrier is used
for the estimate. The sharp inner mask drops out before taking the form. -/
theorem oneHole_lift_form_level {w L : ℝ} (hw : 0 < w) (hshift : 0 ≤ shift) (hL : 0 ≤ L)
    (grad : ∀ q, ∑ i, ∑ j, ((oneHoleSmoothFirstDerivatives S n z w).d i j q)^2 ≤ L)
    {N : ℕ} (u : energyGraph N (Q.evaluation.restrictScalars ℝ)) {B : ℝ} (hu : ‖u‖ ≤ B) :
    let I := Q.evaluation.restrictScalars ℝ
    let U := fun x => oneHoleSmoothMask S n z w (oneHoleMask S n z (w/2) (energyValue I u x))
    (∀ᵐ x ∂volume, OneHoleFormDomain z w (U x)) ∧
    Integrable (fun x => holeForm E z (U x)) volume ∧
    (∫ x, holeForm E z (U x)) ≤ (4+L)*B^2 := by
  intro I U
  let D := oneHoleSmoothFirstDerivatives S n z w
  let sym := oneHoleSmoothRep_perm z w n
  let A := gateForm Q D sym
  let v := energyTransverse I u
  let V := fun x => A (v x)
  have val : ∀ᵐ x ∂volume, U x = Q.evaluation (V x) := by
    filter_upwards [I.coeFn_compLpL v] with x hx
    change oneHoleSmoothMask S n z w (oneHoleMask S n z (w/2) (I.compLpL 2 volume v x)) =
      Q.evaluation (gateForm Q D sym (v x))
    rw [oneHoleSmoothMask_comp_inner_oneHoleMask S n z hw,hx,oneHoleSmoothMask_eq_columnMult,
      evaluation_gateForm] <;> rfl
  have dom : ∀ᵐ x ∂volume, OneHoleFormDomain z w (U x) := by
    filter_upwards [val] with x he
    have m : OneHoleFormDomain z width (U x) := by
      rw [he]
      exact Q.evaluation_mem (V x)
    exact ⟨m.fermion,m.memH1,m.kin_summable,
      oneHoleSmoothMask_exterior S n z hw (oneHoleMask S n z (w/2) (energyValue I u x))⟩
  have mv : MemLp V 2 volume := A.comp_memLp' (Lp.memLp v)
  have eq : (fun x => holeForm E z (U x)) =ᵐ[volume]
      fun x => ‖V x‖^2 - shift*‖Q.evaluation (V x)‖^2 := by
    filter_upwards [val] with x he
    rw [he,oneHoleShiftedExteriorForm_norm_sq E g z width shift Q (V x),add_sub_cancel_right]
  have hv : Integrable (fun x => ‖V x‖^2) volume := mv.integrable_norm_pow (by norm_num)
  have he : Integrable (fun x => ‖Q.evaluation (V x)‖^2) volume :=
    (Q.evaluation.comp_memLp' mv).integrable_norm_pow (by norm_num)
  have hf : Integrable (fun x => holeForm E z (U x)) volume :=
    (hv.sub (he.const_mul shift)).congr eq.symm
  have hi : Integrable (fun x => ‖v x‖^2) volume := (Lp.memLp v).integrable_norm_pow (by norm_num)
  have mass : ‖v‖^2 = ∫ x, ‖v x‖^2 := transverse_mass v
  have small : ‖v‖ ≤ B := (transverse_norm_bound (m := N) I u).trans hu
  refine ⟨dom,hf,le_trans (integral_mono_ae hf (hi.const_mul (4+L)) ?_) ?_⟩
  · filter_upwards [eq] with x hx
    rw [hx]
    have h : ‖Q.evaluation (v x)‖ ≤ ‖v x‖ :=
      (Q.evaluation.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    have cap : ‖V x‖^2 ≤ 4*‖v x‖^2 + L*‖Q.evaluation (v x)‖^2 :=
      oneHole_lift_gate_norm Q D (abs_oneHoleSmoothRep_le z w n) sym grad (v x)
    refine (sub_le_self _ (mul_nonneg hshift (sq_nonneg _))).trans (cap.trans ?_)
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hL)
  · rw [integral_const_mul,← mass]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) small 2) (by positivity)

end Cell
end ThermalCrystals.Ground
