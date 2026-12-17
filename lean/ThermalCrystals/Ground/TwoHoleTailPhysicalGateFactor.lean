import ThermalCrystals.Ground.TwoHoleTailPads

/-!
# Division-free factor between consecutive physical gate rungs

The rung-`j` gate is `g_j = J_j · 𝔐^p 𝔖^q` and the next rung is `g_{j+1} = J_{j+1} · 𝔐^p 𝔖^{q+1/2}`
with `J_j` the smooth two-hole mask of width `8δ/2^j`. The mask `J_{j+1}` is one on the support of
`J_j` (`twoHoleSmoothRep_mul_of_scale`, the widths halve), so

  `g_j = m_j · g_{j+1}`,  `m_j = J_j · 𝔐^0 𝔖^{-1/2}`,

with no division by a vanishing mask (`twoHoleGateRep_factor`). The factor is itself a rung gate
(field exponent `0`, count exponent `-1/2`), so its slot derivatives are bounded by
`twoHoleGate_first_sq_le`, and `|m_j| ≤ 1` (`twoHoleGateRep_factor_abs_le_one`), which is the
range hypothesis of `normingExteriorForm_multiplier` (the Q → Q bound by the norming IMS).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine ColumnEngine.TransverseDomain

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Division-free rung factor.** `m_j · g_{j+1} = g_j` with `m_j` the rung-`j` gate of field
exponent `0` and count exponent `-1/2`. -/
theorem twoHoleGateRep_factor (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (hδ : 0 < δ) (j : ℕ)
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δ j q *
        E.twoHoleGateRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) δ (j+1) q =
      E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ j q := by
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  let y : Fin (M.q * l ^ 3 - 2) → Cell := fun k => (q k).1
  have F1 := E.one_le_twoHoleFieldFn η c R Z ζ r_obs y
  have G1 := one_le_twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) y
  have G0 : 0 < twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) y := zero_lt_one.trans_le G1
  -- the masks: the finer-width mask of rung `j+1` is one on the support of rung `j`
  have plateau : twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (j+1)) q *
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ j) q =
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ j) q := by
    have e : (8 * δ) / (2:ℝ) ^ (j+1) / (l:ℝ) = (8 * δ) / (2:ℝ) ^ j / (l:ℝ) / 2 := by
      rw [pow_succ]; field_simp
    change twoHoleSmoothRep _ _ _ ((8 * δ) / (2:ℝ) ^ (j+1) / (l:ℝ)) q *
      twoHoleSmoothRep _ _ _ ((8 * δ) / (2:ℝ) ^ j / (l:ℝ)) q =
      twoHoleSmoothRep _ _ _ ((8 * δ) / (2:ℝ) ^ j / (l:ℝ)) q
    rw [e]
    exact twoHoleSmoothRep_mul_of_scale _ _ _ (by positivity) (by positivity) (by linarith) q
  -- the weights: `𝔖^{-1/2} · 𝔐^p 𝔖^{q+1/2} = 𝔐^p 𝔖^q`
  have weight : E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2) q *
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q =
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q := by
    change E.twoHoleWeightFn η c R Z ζ r_obs 0 (-1/2) y *
      E.twoHoleWeightFn η c R Z ζ r_obs p_exp (q_exp + 1/2) y =
      E.twoHoleWeightFn η c R Z ζ r_obs p_exp q_exp y
    unfold twoHoleWeightFn twoHoleCountFn
    rw [Real.rpow_zero, one_mul]
    have add := Real.rpow_add G0 (-1/2) (q_exp + 1/2)
    have ex : (-1/2 : ℝ) + (q_exp + 1/2) = q_exp := by ring
    rw [ex] at add
    rw [add]
    ring
  change (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ j) q *
      E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2) q) *
      (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (j+1)) q *
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q) =
    twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ j) q *
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q
  rw [← weight]
  linear_combination (E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2) q *
    E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q) * plateau

/-- The rung factor takes values in `[0, 1]`. -/
theorem twoHoleGateRep_factor_abs_le_one (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs δ : ℝ) (j : ℕ) (q : SectorConfig (M.q * l ^ 3 - 2)) :
    |E.twoHoleGateRep η hη c R Z ζ r_obs 0 (-1/2) δ j q| ≤ 1 := by
  let y : Fin (M.q * l ^ 3 - 2) → Cell := fun k => (q k).1
  have G1 := one_le_twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) y
  have m0 := twoHoleSmoothRep_nonneg (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) ((8 * δ) / (2:ℝ) ^ j / (l:ℝ)) q
  have m1 := twoHoleSmoothRep_le_one (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
    (cellPoint (Λ.supercell l hl) R) ((8 * δ) / (2:ℝ) ^ j / (l:ℝ)) q
  have w0 : 0 ≤ E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2) q :=
    (twoHoleWeightRep_le_half E η hη c R Z ζ r_obs 0 (-1/2) q).1
  have w1 : E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2) q ≤ 1 := by
    change E.twoHoleWeightFn η c R Z ζ r_obs 0 (-1/2) y ≤ 1
    unfold twoHoleWeightFn twoHoleCountFn
    rw [Real.rpow_zero, one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos G1 (by norm_num)
  change |twoHoleSmoothRep _ _ _ ((8 * δ) / (2:ℝ) ^ j / (l:ℝ)) q *
    E.twoHoleWeightRep η hη c R Z ζ r_obs 0 (-1/2) q| ≤ 1
  rw [abs_of_nonneg (mul_nonneg m0 w0)]
  calc _ ≤ 1 * 1 := mul_le_mul m1 w1 w0 zero_le_one
    _ = 1 := one_mul 1

end GroundCell

end ThermalCrystals.Ground
