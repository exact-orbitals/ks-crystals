import ThermalCrystals.Ground.OneHoleJetLiftGate
import ThermalCrystals.Ground.OneHoleJetLiftRow

/-! # Successive spectator gates on one fixed half-width support

A derivative consumes one power of the half-width mask. This makes the
error operator for a triple gate the value operator of a double gate with
one additional count power. Both are admissible in the same physical row.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
attribute [local instance] InnerProductSpace.complexToReal

section Powers
variable {n : ℕ} {S : Lattice}

/-- Repeated multiplication, keeping the smooth mask at a fixed width. -/
def oneHoleLiftPower (b W : Rep n) : ℕ → Rep n
  | 0 => W
  | m+1 => b * oneHoleLiftPower b W m

private def derivatives {b W : Rep n} (db : FirstDerivatives S b) (dW : FirstDerivatives S W) :
    (m : ℕ) → FirstDerivatives S (oneHoleLiftPower b W m)
  | 0 => dW
  | m+1 => db.mul (derivatives db dW m)

private theorem power_perm {b W : Rep n}
    (hb : ∀ (π : Equiv.Perm (Fin n)) t, b (t ∘ π) = b t)
    (hw : ∀ (π : Equiv.Perm (Fin n)) t, W (t ∘ π) = W t) (m : ℕ) :
    ∀ (π : Equiv.Perm (Fin n)) t, oneHoleLiftPower b W m (t ∘ π) = oneHoleLiftPower b W m t := by
  induction m with
  | zero => exact hw
  | succ m ih => exact rep_mul_perm hb ih

private theorem power_apply (b W : Rep n) (m : ℕ) (t : SectorConfig n) :
    oneHoleLiftPower b W m t = b t ^ m * W t := by
  induction m with
  | zero => simp [oneHoleLiftPower]
  | succ m ih =>
    change b t * oneHoleLiftPower b W m t = _
    rw [ih,pow_succ]
    ring

private theorem deriv_product {b W : Rep n} (db : FirstDerivatives S b) (dW : FirstDerivatives S W)
    (t : SectorConfig n) :
    (∑ i, ∑ j, ((db.mul dW).d i j t)^2) ≤
      2 * ((W t)^2 * (∑ i, ∑ j, (db.d i j t)^2) +
        (b t)^2 * (∑ i, ∑ j, (dW.d i j t)^2)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  change (db.d i j t * W t + b t * dW.d i j t)^2 ≤ _
  nlinarith only [sq_nonneg (db.d i j t * W t - b t * dW.d i j t)]

private def powerCost (G D : ℝ) : ℕ → ℝ
  | 0 => 2 * (G + D)
  | m+1 => 2 * (G + powerCost G D m)

private theorem powerCost_nonneg {G D : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D) (m : ℕ) :
    0 ≤ powerCost G D m := by
  induction m with
  | zero => rw [powerCost]; positivity
  | succ m ih => rw [powerCost]; positivity

private theorem power_cost {b W T : Rep n} (db : FirstDerivatives S b) (dW : FirstDerivatives S W)
    {G D : ℝ} (hG : 0 ≤ G) (t : SectorConfig n)
    (hb : |b t| ≤ 1) (hw : |W t| ≤ T t)
    (bg : (∑ i, ∑ j, (db.d i j t)^2) ≤ G)
    (wg : (∑ i, ∑ j, (dW.d i j t)^2) ≤ D * (T t)^2) (m : ℕ) :
    (∑ i, ∑ j, ((derivatives db dW (m+1)).d i j t)^2) ≤
      powerCost G D m * (oneHoleLiftPower b T m t)^2 := by
  have hW : (W t)^2 ≤ (T t)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  have bound (j : ℕ) : (oneHoleLiftPower b W j t)^2 * (∑ i, ∑ k, (db.d i k t)^2) ≤
      (oneHoleLiftPower b T j t)^2 * G := by
    refine (mul_le_mul_of_nonneg_left bg (sq_nonneg (oneHoleLiftPower b W j t))).trans
      (mul_le_mul_of_nonneg_right ?_ hG)
    rw [power_apply,power_apply,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left hW (sq_nonneg _)
  induction m with
  | zero =>
    have hb2 : (b t)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    have wg' := (mul_le_of_le_one_left
      (show 0 ≤ ∑ i, ∑ j, (dW.d i j t)^2 by positivity) hb2).trans wg
    refine (deriv_product db dW t).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (bound 0) wg') (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    simp only [powerCost,oneHoleLiftPower]
    ring
  | succ m ih =>
    refine (deriv_product db (derivatives db dW (m+1)) t).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add (bound (m+1))
      (mul_le_mul_of_nonneg_left ih (sq_nonneg (b t)))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    rw [powerCost]
    change 2 * ((b t * oneHoleLiftPower b T m t)^2 * G + _) =
      2 * (G + powerCost G D m) * (b t * oneHoleLiftPower b T m t)^2
    ring

/-- One mandatory half-width mask and m further powers of that mask. -/
def oneHoleLiftGateMap (S : Lattice) (z : Cell) (w : ℝ) (W : Rep n) (m : ℕ) :
    ColumnSpace S n →L[ℂ] ColumnSpace S n :=
  (gateCLM S n (oneHoleLiftPower (oneHoleSmoothRep z w n) W m)).comp (oneHoleSmoothMask S n z w)

private theorem power_action (z : Cell) (w : ℝ) (W : Rep n) (m : ℕ) (v : ColumnSpace S n) :
    oneHoleLiftGateMap S z w W (m+1) v =
      oneHoleSmoothMask S n z w (oneHoleLiftGateMap S z w W m v) := by
  simp only [oneHoleLiftGateMap, ContinuousLinearMap.comp_apply, gateCLM_apply,
    oneHoleLiftPower, oneHoleSmoothMask_eq_columnMult, columnMult_gate_mul]

/-- All the auxiliary maps are contractions of the same weighted gate. -/
theorem oneHole_lift_power_contract (z : Cell) (w : ℝ) (W : Rep n) (m : ℕ) (v : ColumnSpace S n) :
    ‖oneHoleLiftGateMap S z w W m v‖ ≤ ‖gateCLM S n W (oneHoleSmoothMask S n z w v)‖ := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [power_action]
    exact (norm_oneHoleSmoothMask_apply_le _ _ _ _ _).trans ih

/-- The prescribed outer mask extracts exactly the same weighted column
from every power. No new loss is introduced at the readout. -/
theorem oneHole_lift_power_read (z : Cell) {w : ℝ} (hw : 0 < w)
    (W : Rep n) (m : ℕ) (v : ColumnSpace S n) :
    oneHoleSmoothMask S n z (2*w) (oneHoleLiftGateMap S z w W m v) =
      gateCLM S n W (oneHoleSmoothMask S n z (2*w) v) := by
  induction m with
  | zero =>
    change oneHoleSmoothMask S n z (2*w) (gateCLM S n W (oneHoleSmoothMask S n z w v)) = _
    have comm (u : ColumnSpace S n) :
        oneHoleSmoothMask S n z (2*w) (gateCLM S n W u) =
          gateCLM S n W (oneHoleSmoothMask S n z (2*w) u) := by
      simp only [gateCLM_apply,oneHoleSmoothMask_eq_columnMult]
      exact columnMult_comm _ _ _
    rw [comm,oneHoleSmoothMask_padded S n z hw]
  | succ m ih => rw [power_action,oneHoleSmoothMask_padded S n z hw,ih]

end Powers

section Realization
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    {E : GroundCell M l hl} {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {z : Cell} {raw shift : ℝ} (Q : E.OneHoleShiftedExteriorForm g z raw shift)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem double_test {w : ℝ} (W : Rep n) (d : FirstDerivatives S W)
    (perm : ∀ (π : Equiv.Perm (Fin n)) t, W (t ∘ π) = W t)
    (A : Q.Carrier →L[ℝ] Q.Carrier)
    (compat : (Q.evaluation.restrictScalars ℝ).comp A =
      (((gateCLM S n W).comp (oneHoleSmoothMask S n z w)).restrictScalars ℝ).comp
        (Q.evaluation.restrictScalars ℝ))
    (dom : ∀ f, OneHoleFormDomain z w (Q.evaluation (A (A f)))) (f : Q.Carrier) :
    OneHoleLiftTest z w raw (Q.evaluation (A (A f))) := by
  let B := gateForm Q d perm
  let b := oneHoleSmoothMask S n z w
  let T := gateCLM S n W
  have ev (u : Q.Carrier) : Q.evaluation (A u) = T (b (Q.evaluation u)) :=
    DFunLike.congr_fun compat u
  have evB (u : Q.Carrier) : Q.evaluation (B u) = T (Q.evaluation u) := by
    dsimp only [T]
    rw [gateCLM_apply]
    exact evaluation_gateForm Q d perm u
  have comm (u : ColumnSpace S n) : T (b u) = b (T u) := by
    simp only [T,b,gateCLM_apply,oneHoleSmoothMask_eq_columnMult]
    exact columnMult_comm _ _ _
  refine ⟨dom f,Q.evaluation (B (B f)),Q.evaluation_mem _,?_⟩
  change Q.evaluation (A (A f)) = b (b (Q.evaluation (B (B f))))
  rw [ev,ev,evB,evB,comm,comm,comm]

end Realization

/-- Successive gates share the same physical test class. At level m+1
the error is exactly the level m operator at count power q+1, scaled by
a constant chosen before l, E and the form realization. -/
theorem oneHole_lift_power_gate {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    {δ : ℝ} (hδ : 0 < δ) (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs : ℝ) (p q m : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ) (Q : E.OneHoleShiftedExteriorForm g (cellPoint (Λ.supercell l hl) c)
          (δ / 4 / (l : ℝ)) shift),
        let S := Λ.supercell l hl
        let z := cellPoint S c
        let w := δ / 2 / (l : ℝ)
        let I := Q.evaluation.restrictScalars ℝ
        let W := E.oneHoleWeightRep η hη c r_obs p q
        let T := E.oneHoleWeightRep η hη c r_obs p ((q+1 : ℕ) : ℝ)
        let K := (oneHoleLiftGateMap S z w W (m+1)).restrictScalars ℝ
        let J := (oneHoleLiftGateMap S z w T m).restrictScalars ℝ
        ∃ A : Q.Carrier →L[ℝ] Q.Carrier, I.comp A = K.comp I ∧ K.toLinearMap.IsSymmetric ∧
          (∀ f, OneHoleLiftTest z w (δ / 4 / (l : ℝ)) (Q.evaluation (A (A f)))) ∧
          ∀ f, ‖A f‖ ^ 2 ≤ inner ℝ f (A (A f)) + ‖(Real.sqrt C • J) (I f)‖ ^ 2 := by
  obtain ⟨B,hB,L,dw⟩ := oneHoleWeight_first_sq_le M η hη r_obs
  obtain ⟨D,hD,grad⟩ := oneHoleSmoothFirstDerivatives_grad_sq_le
  let CW := 2 * B * ((p : ℝ)^2 + (q : ℝ)^2)
  let G := D * ‖toCoordCLM Λ‖ ^ 2 / (δ/2) ^ 2
  have hCW : 0 ≤ CW := by dsimp only [CW]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  let C := G + powerCost G CW m
  have hC : 0 ≤ C := add_nonneg hG (powerCost_nonneg hG hCW m)
  refine ⟨C,L,hC,?_⟩
  intro l hl hL E g shift Q S z w I W T K J
  let n := spectators M l
  let b := oneHoleSmoothRep z w n
  let db := oneHoleSmoothFirstDerivatives S n z w
  let dW : FirstDerivatives S W := first (E.oneHoleWeightFn_smooth η hη c r_obs p q)
  let V := E.oneHoleWeightRep η hη c r_obs p ((q : ℝ) + 1/2)
  have dom (u : SectorConfig n) : 0 ≤ W u ∧ W u ≤ V u ∧ V u ≤ T u := by
    obtain ⟨hw, hv⟩ := E.oneHoleWeightRep_le_half η hη c r_obs p q u
    refine ⟨hw, hv, ?_⟩
    have h := (E.oneHoleWeightRep_le_half η hη c r_obs p ((q : ℝ) + 1/2) u).2
    rw [show (q : ℝ) + 1/2 + 1/2 = ((q+1 : ℕ) : ℝ) by push_cast; ring] at h
    exact h
  have step (u : SectorConfig n) :
      (∑ i, ∑ j, ((db.mul (derivatives db dW (m+1))).d i j u)^2) ≤
        2*C * ((b * oneHoleLiftPower b T m) u)^2 := by
    have hb : |b u| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ b u from oneHoleSmoothSymbol_nonneg z w n (0,0,u))]
      exact oneHoleSmoothSymbol_le_one z w n (0,0,u)
    have hW : |W u| ≤ T u := by
      rw [abs_of_nonneg (dom u).1]
      exact (dom u).2.1.trans (dom u).2.2
    have hdW : (∑ i, ∑ j, (dW.d i j u)^2) ≤ CW * (T u)^2 :=
      (dw l hL hl E c p q u).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((dom u).1.trans (dom u).2.1) (dom u).2.2 2) hCW)
    exact power_cost db dW hG u hb hW (grad Λ l hl z (δ/2) (half_pos hδ) n u) hdW (m+1)
  have hw : 0 < w := div_pos (half_pos hδ) (Nat.cast_pos.mpr (show 0 < l from hl))
  have perm := power_perm (oneHoleSmoothRep_perm z w n)
    (E.oneHoleWeightRep_perm η hη c r_obs p q) (m+1)
  obtain ⟨A,compat,sym,range,ims⟩ := oneHole_lift_gate_of_cost Q (w' := w) hw
    (oneHoleLiftPower b W (m+1)) (oneHoleLiftPower b T m)
    (derivatives db dW (m+1)) perm hC step
  exact ⟨A,compat,sym,double_test Q _ (derivatives db dW (m+1)) perm A compat range,ims⟩

end ThermalCrystals.Ground
