module

public import ThermalCrystals.Ground.OneHoleResidualAnnularCollar

/-! # Recovering the target trace by multiplying a wider trace -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set

namespace ThermalCrystals.Ground.AnnularResidual

open Interacting Transport SmoothMultiplier

private theorem recover_mask {S : Lattice} {n : ℕ} (z : Cell) {e d : ℝ}
    (he : 0 < e) (pad : 2*e ≤ d) (v : ColumnSpace S n) :
    oneHoleSmoothMask S n z d (oneHoleSmoothMask S n z e v) =
      oneHoleSmoothMask S n z d v := by
  apply Lp.ext
  filter_upwards [oneHoleSmoothMask_coe S n z d (oneHoleSmoothMask S n z e v),
    oneHoleSmoothMask_coe S n z e v, oneHoleSmoothMask_coe S n z d v] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases hp : p ∈ oneHoleSupport z d n
  · rw [oneHoleSmoothSymbol_eq_one he (oneHoleSupport_anti z pad n hp),
      Complex.ofReal_one, one_mul]
  · rw [oneHoleSmoothSymbol_eq_zero (by linarith : 0 < d) hp, Complex.ofReal_zero,
      zero_mul, zero_mul]

/-- Multiplication by the target mask identifies the trace recovered from the wider free
coefficient. -/
theorem recover_trace
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) {e d : ℝ} (he : 0 < e) (pad : 2*e ≤ d) (k : ℕ) :
    ∃ L : ℕ, ∀ l (hl : 1 ≤ l), L ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
      let S := Λ.supercell l hl
      oneHoleSmoothMask S (spectators M l) (reducePosition S c) (d/(l:ℝ))
          (oneHoleMaskedTrace E c Z e k a) = oneHoleMaskedTrace E c Z d k a := by
  obtain ⟨r, _, _, _, L, hr, _, _, _, _, data⟩ := one_tag_trace_jet M c ρ_c Z e hc he k
  obtain ⟨t, _, _, _, P, ht, _, _, _, _, data'⟩ := one_tag_trace_jet M c ρ_c Z d hc (by linarith) k
  refine ⟨max L P, ?_⟩
  intro l hl hL E a S
  let B := oneHoleSmoothMask S (spectators M l) (reducePosition S c) (d/(l:ℝ))
  obtain ⟨_, _, _, J, hJ, _, pr, zero, _, _⟩ := data l hl (le_of_max_le_left hL) E a
  obtain ⟨_, _, _, K, hK, _, ps, zero', _, _⟩ := data' l hl (le_of_max_le_right hL) E a
  obtain ⟨cj, ej⟩ := sobolevEmbed_continuous_ae hJ (show 2*k+3 < 2*(k+4) by omega)
  obtain ⟨ck, ek⟩ := sobolevEmbed_continuous_ae hK (show 2*k+3 < 2*(k+4) by omega)
  let U := ball (0 : MixedSobolev.PartialWaveSpace k) (min r t)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have ep : 2 * (e/(l:ℝ)) ≤ d/(l:ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right pad hl'.le
  have ae : (fun X => B (hilbertRep (J []) X)) =ᵐ[volume.restrict U] hilbertRep (K []) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [ej, ek, pr, ps] with X hj hk hx hy inside
    rw [hj, hk, hx (ball_subset_ball (min_le_left _ _) inside),
      hy (ball_subset_ball (min_le_right _ _) inside)]
    exact recover_mask (reducePosition S c) (div_pos he hl') ep (oneHoleLiftedProfile E c Z k a X)
  have op : IsOpen U := isOpen_ball
  have eq := Measure.eqOn_of_ae_eq ae (B.continuous.comp cj).continuousOn ck.continuousOn
    (by rw [op.interior_eq]; exact subset_closure)
  exact (congrArg B zero.symm).trans ((eq (mem_ball_self (lt_min hr ht))).trans zero')

end ThermalCrystals.Ground.AnnularResidual
