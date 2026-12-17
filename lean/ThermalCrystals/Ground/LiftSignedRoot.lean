import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Gain

/-! # Testing a signed equation on its own state

The estimate at X order zero uses the actual observed value of the
state. No norm of the embedding or the gate enters the bound.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H Q Y : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem root_bound {x s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (e : x^2 ≤ r + s*x) : x ≤ s + Real.sqrt r := by
  by_contra! h
  have h₀ := Real.sqrt_nonneg r
  have a : Real.sqrt r < x := by linarith only [h,hs]
  have b := mul_lt_mul_of_pos_right (show Real.sqrt r < x-s by linarith only [h])
    (h₀.trans_lt a)
  nlinarith only [b, e, Real.sq_sqrt hr, mul_le_mul_of_nonneg_left a.le h₀]

/-- Test on the undifferenced graph itself. No embedding constant of the
physical cell is used. The ordinary forcing sees the measured value,
and only the form flux pays against the unknown graph norm. -/
theorem m1_receiver_root_gain (I : Q →L[ℝ] H) (A : Q →L[ℝ] Q) (P : H →L[ℝ] H)
    (N : H →L[ℝ] Y)
    (cmp : I.comp A = P.comp I) (sym : P.toLinearMap.IsSymmetric)
    (ims : ∀ v, ‖A v‖^2 ≤ inner ℝ v (A (A v)) + ‖N (I v)‖^2)
    (w : energyGraph n I) (G : Column n H) (S : Column n Q)
    (law : M1ReceiverEquation I A P cmp w G S)
    {g s u l : ℝ} (hg : ‖G‖ ≤ g) (hs : ‖S‖ ≤ s)
    (hu : ‖P.compLpL 2 volume (energyValue I w)‖ ≤ u)
    (hl : ‖N.compLpL 2 volume (energyValue I w)‖ ≤ l) :
    ‖transverseMask I A P cmp w‖ ≤ s + Real.sqrt (g*u + l^2) := by
  let θ := transverseMask I A P cmp w
  have hv : ‖energyValue I θ‖ ≤ u := by
    unfold θ
    rw [transverseMask_value]
    exact hu
  have force := (real_inner_le_norm G (energyValue I θ)).trans
    (mul_le_mul hg hv (norm_nonneg _) ((norm_nonneg G).trans hg))
  have flux := (real_inner_le_norm S (energyTransverse I θ)).trans
    (mul_le_mul hs (show ‖energyTransverse I θ‖ ≤ ‖θ‖ from WithLp.norm_fst_le _ θ.val)
      (norm_nonneg _) ((norm_nonneg S).trans hs))
  have sq := squared_mask_energy I A P N cmp sym ims w
  have eq := law w
  dsimp only at eq
  rw [eq] at sq
  apply root_bound ((norm_nonneg S).trans hs)
    (add_nonneg (mul_nonneg ((norm_nonneg G).trans hg) ((norm_nonneg _).trans hu)) (sq_nonneg _))
  exact (sq.trans (add_le_add (add_le_add force flux)
    (pow_le_pow_left₀ (norm_nonneg _) hl 2))).trans_eq (add_right_comm _ _ _)

end ThermalCrystals.Ground.LiftRegularity
