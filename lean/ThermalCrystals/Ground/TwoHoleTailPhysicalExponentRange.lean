import ThermalCrystals.Ground.TwoHoleTailWeightSymbols

/-! Uniform gate cost on the complete range of statement exponents, from the gate symbol bound
`twoHoleGate_first_sq_le_uniform`, whose constants are fixed before the exponents and the cell. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary Transport GateKinetic SpectatorSymbol

theorem physical_root_symbol_range {Λ : Lattice} (M : NeutralMotif Λ)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (r_obs qmax δg : ℝ) (hδg : 0 < δg) (top : ℕ) :
    ∃ cS ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (c R : Phys) (Z ζ p q : ℝ), 0 ≤ p → p ≤ 2 → 0 ≤ q → q ≤ qmax →
      ∀ j ≤ top, ∀ z : SectorConfig (M.q*l^3-2),
      (∑ i, ∑ k, ((Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg j).d i k z)^2) ≤
        cS^2 * (Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+((j+1:ℕ):ℝ)/2) δg (j+1) z)^2 := by
  obtain ⟨Bw,hBw,K,hK,L,cap⟩ := twoHoleGate_first_sq_le_uniform M η hη r_obs
  let B := 2 * (2 * Bw * (2^2 + (qmax+(top:ℝ)/2)^2)) + K / ((8*δg)/(2:ℝ)^top)^2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, L, ?_⟩
  intro l hlL hl Γ c R Z ζ p q hp hp' hq hq' j hj z
  have le : (8*δg)/(2:ℝ)^top ≤ (8*δg)/(2:ℝ)^j :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj)
  have idx : (j:ℝ) ≤ top := by exact_mod_cast hj
  have b := cap l hlL hl Γ c R Z ζ p (q+(j:ℝ)/2) δg hδg j z
  have ex : q+(j:ℝ)/2+1/2 = q+((j+1:ℕ):ℝ)/2 := by push_cast; ring
  rw [ex] at b
  have next : Γ.twoHoleGateRep η hη c R Z ζ r_obs p (q+((j+1:ℕ):ℝ)/2) δg (j+1) z =
      twoHoleMaskRep (hl := hl) c R ((8*δg)/(2:ℝ)^(j+1)) z *
        Γ.twoHoleWeightRep η hη c R Z ζ r_obs p (q+((j+1:ℕ):ℝ)/2) z := rfl
  rw [Real.sq_sqrt hB, next]
  unfold B
  have exps : p^2 + (q+(j:ℝ)/2)^2 ≤ 2^2 + (qmax+(top:ℝ)/2)^2 :=
    add_le_add (pow_le_pow_left₀ hp hp' 2) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  refine b.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (sq_nonneg _))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exps (by positivity)) zero_le_two
  · exact div_le_div_of_nonneg_left hK (by positivity) (pow_le_pow_left₀ (by positivity) le 2)

end ThermalCrystals.Ground.GroundCell
