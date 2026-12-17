import ThermalCrystals.Ground.TwoHoleTailPhysicalGateFactor
import ThermalCrystals.Ground.TwoHoleTailPhysicalPadCutoff
import ThermalCrystals.Ground.TwoHoleTailWeightSymbols

/-! A uniform spectator factor bound before choosing the ground cell. -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine ColumnEngine.TransverseDomain

/-- A product of two numbers in `[0, 1]` has square at most one. -/
theorem sq_mul_le_one_of_unit {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    (a * b) ^ 2 ≤ 1 := by
  have ab0 : 0 ≤ a * b := mul_nonneg a0 b0
  have ab1 : a * b ≤ 1 := by
    calc a * b ≤ 1 * 1 := mul_le_mul a1 b1 b0 zero_le_one
      _ = 1 := one_mul 1
  calc (a * b) ^ 2 = (a * b) * (a * b) := sq _
    _ ≤ 1 * 1 := mul_le_mul ab1 ab1 ab0 zero_le_one
    _ = 1 := one_mul 1

namespace GroundCell

/-- **The rung factor data.** The factor `m_j = J_j 𝔐^0 𝔖^{-1/2}` between the rung gates
`g_j = J_j 𝔐^p 𝔖^{q+j/2}` and `g_{j+1}` satisfies `m_j g_{j+1} = g_j` (`twoHoleGateRep_factor`),
`|m_j| ≤ 1` (`twoHoleGateRep_factor_abs_le_one`) and the sup bound
`Σ |∂ m_j|² ≤ C + K/(8δ/2^j)²` (`twoHoleGate_first_sq_le` with `p = 0`, `q = -1/2`: the next mask
and the weight `𝔐^0 𝔖^0` are at most one). `C`, `K` and `L₀` are fixed before the cell, the
centres, the charges, `δ` and the rung. Nothing depends on a shift. -/
theorem rung_factor_bounds {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs p q : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (c R : Phys) (Z ζ δ : ℝ), 0 < δ → ∀ (j : ℕ),
      (∀ q' : SectorConfig (M.q * l ^ 3 - 2), E.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δ j q' *
          E.twoHoleGateRep η hη c R Z ζ r_obs p (q + ((j+1:ℕ):ℝ)/2) δ (j+1) q' =
        E.twoHoleGateRep η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δ j q') ∧
      (∀ q' : SectorConfig (M.q * l ^ 3 - 2), |E.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δ j q'| ≤ 1) ∧
      (∀ q' : SectorConfig (M.q * l ^ 3 - 2),
        (∑ a, ∑ i, ((E.twoHoleGateFirst η hη c R Z ζ r_obs 0 (-1/2) δ j).d a i q')^2) ≤
          C + K / ((8 * δ) / (2:ℝ) ^ j)^2) := by
  obtain ⟨C, hC, K, hK, L₀, bd⟩ := twoHoleGate_first_sq_le M η hη r_obs 0 (-1/2)
  refine ⟨C, hC, K, hK, L₀, ?_⟩
  intro l hlL hl E c R Z ζ δ hδ j
  refine ⟨fun q' => ?_, fun q' => E.twoHoleGateRep_factor_abs_le_one η hη c R Z ζ r_obs δ j q',
    fun q' => ?_⟩
  · have h := E.twoHoleGateRep_factor η hη c R Z ζ r_obs p (q + (j:ℝ)/2) δ hδ j q'
    have ex : q + (j:ℝ)/2 + 1/2 = q + ((j+1:ℕ):ℝ)/2 := by push_cast; ring
    rw [ex] at h
    exact h
  · have h := bd l hlL hl E c R Z ζ δ hδ j q'
    have m0 : 0 ≤ twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (j + 1)) q' :=
      twoHoleSmoothRep_nonneg (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) ((8 * δ) / (2:ℝ) ^ (j + 1) / (l:ℝ)) q'
    have m1 : twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (j + 1)) q' ≤ 1 :=
      twoHoleSmoothRep_le_one (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) ((8 * δ) / (2:ℝ) ^ (j + 1) / (l:ℝ)) q'
    have w0 : 0 ≤ E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2 + 1/2) q' :=
      (twoHoleWeightRep_le_half E η hη c R Z ζ r_obs 0 (-1/2 + 1/2) q').1
    have w1 : E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2 + 1/2) q' ≤ 1 := by
      change E.twoHoleWeightFn η c R Z ζ r_obs 0 (-1/2 + 1/2) (fun k => (q' k).1) ≤ 1
      unfold twoHoleWeightFn twoHoleCountFn
      rw [Real.rpow_zero, one_mul]
      exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_twoHoleCountMajorant l
        (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R) (fun k => (q' k).1))
        (by norm_num)
    have p1 := sq_mul_le_one_of_unit m0 m1 w0 w1
    have hCK : 0 ≤ C + K / ((8 * δ) / (2:ℝ) ^ j)^2 := add_nonneg hC (div_nonneg hK (sq_nonneg _))
    exact h.trans ((mul_le_mul_of_nonneg_left p1 hCK).trans_eq (mul_one _))

/-- The finite range of rung costs is paid before fixing l or the shift. -/
theorem physical_uniform_rung_factor {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs δg : ℝ) (hδg : 0 < δg) (top : ℕ) :
    ∃ Lm ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (E : GroundCell M l hl)
      (c R : Phys) (Z ζ p q : ℝ) (j : ℕ), j ≤ top →
      let g := fun k : ℕ => E.twoHoleGateRep η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
      let m := E.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δg j
      let d := E.twoHoleGateFirst η hη c R Z ζ r_obs 0 (-1/2) δg j
      (∀ z, m z * g (j+1) z = g j z) ∧ (∀ z, |m z| ≤ 1) ∧
      ∀ z, (∑ a, ∑ i, (d.d a i z)^2) ≤ Lm := by
  obtain ⟨C, hC, K, hK, L, factor⟩ := rung_factor_bounds M η hη r_obs 0 0
  obtain ⟨Lm, hLm, upper⟩ := exists_uniform_pad_bound
    (fun j => C + K / ((8 * δg) / (2:ℝ)^j)^2)
    (fun j => add_nonneg hC (div_nonneg hK (sq_nonneg _))) top
  refine ⟨Lm, hLm, L, ?_⟩
  intro l hL hl E c R Z ζ p q j hj g m d
  obtain ⟨_, unit, norm⟩ := factor l hL hl E c R Z ζ δg hδg j
  refine ⟨?_, unit, fun z => (norm z).trans (upper j hj)⟩
  intro z
  have fac := E.twoHoleGateRep_factor η hη c R Z ζ r_obs p (q+(j:ℝ)/2) δg hδg j z
  have ex : q+(j:ℝ)/2+1/2 = q+((j+1:ℕ):ℝ)/2 := by push_cast; ring
  rw [ex] at fac
  exact fac

end GroundCell

end ThermalCrystals.Ground
