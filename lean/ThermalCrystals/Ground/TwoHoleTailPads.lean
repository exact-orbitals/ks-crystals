import ThermalCrystals.Ground.TwoHoleTailWeightSymbols
import ThermalCrystals.Ground.GenericAngularTransverseMask

/-!
# Plateau, cutoff and symbol domination between consecutive pads

The 2B (`twoHole_conormal_tail_2B_statement`) induction consumes one pad per step. Pad `i+1` must dominate pad `i` in three ways:

* the gate symbols at every pad lie inside the plateau of the form-scale mask
  (`twoHoleSmoothRep_mul_of_scale`, `twoHoleGateRep_keep`), which is the `keep` hypothesis of
  `twoColumn_root_rows`;
* a cutoff that is one on the support of the previous cutoff dominates its value and its
  partial derivatives (`cutoffPartial_le_of_nested`);
* the gate symbol at rung `i` is below the gate symbol at rung `i+1` with the half-step heavier
  weight (`twoHoleGateRep_abs_le_next`).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine ColumnEngine.TransverseDomain

/-- A coarse two-hole factor is one on the support of a factor at least twice as fine. -/
theorem twoHoleFactor_mul_of_scale (c R θ : Cell) {δa δb : ℝ} (ha : 0 < δa) (hb : 0 < δb)
    (h : 4 * δa ≤ 2 * δb) : twoHoleFactor c R δa θ * twoHoleFactor c R δb θ = twoHoleFactor c R δb θ := by
  by_cases z : twoHoleFactor c R δb θ = 0
  · rw [z, mul_zero]
  have far : 2 * δb ≤ dist c θ ∧ 2 * δb ≤ dist R θ := by
    by_contra k
    simp only [not_and_or, not_le] at k
    exact z (twoHoleFactor_eq_zero_of_near hb k)
  rw [twoHoleFactor, holeFactor_eq_one ha (h.trans far.1), holeFactor_eq_one ha (h.trans far.2),
    one_mul, one_mul]

/-- The form-scale mask is one on the support of every mask at least twice as coarse. -/
theorem twoHoleSmoothRep_mul_of_scale (n : ℕ) (c R : Cell) {δa δb : ℝ} (ha : 0 < δa) (hb : 0 < δb)
    (h : 4 * δa ≤ 2 * δb) (q : SectorConfig n) :
    twoHoleSmoothRep n c R δa q * twoHoleSmoothRep n c R δb q = twoHoleSmoothRep n c R δb q := by
  change (∏ i, twoHoleFactor c R δa (q i).1) * (∏ i, twoHoleFactor c R δb (q i).1) =
    ∏ i, twoHoleFactor c R δb (q i).1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => twoHoleFactor_mul_of_scale c R (q i).1 ha hb h

/-- A continuous cutoff equal to one on the support of `f` is one on its closed support. -/
theorem eq_one_on_tsupport {f f' : Phys → ℝ} (hf' : Continuous f') (nest : ∀ y, f' y * f y = f y)
    {y : Phys} (hy : y ∈ tsupport f) : f' y = 1 := by
  have closed : IsClosed {y | f' y = 1} := isClosed_eq hf' continuous_const
  refine closure_minimal (fun z hz => ?_) closed hy
  change f z ≠ 0 at hz
  exact mul_right_cancel₀ hz ((nest z).trans (one_mul _).symm)

/-- The partial derivatives of a compactly supported smooth cutoff are dominated by any
continuous cutoff that is one on its support. -/
theorem cutoffPartial_le_of_nested {f f' : Phys → ℝ} (sm : ContDiff ℝ ∞ f) (cp : HasCompactSupport f)
    (hf' : Continuous f') (nest : ∀ y, f' y * f y = f y) :
    ∃ B ≥ (0:ℝ), ∀ j y, |cutoffPartial f j y| ≤ B * |f' y| := by
  have cfd : Continuous (fderiv ℝ f) := sm.continuous_fderiv (by simp)
  have cpd : HasCompactSupport (fderiv ℝ f) := cp.fderiv (𝕜 := ℝ)
  obtain ⟨B, hB⟩ := cpd.exists_bound_of_continuous cfd
  refine ⟨max B 0, le_max_right _ _, fun j y => ?_⟩
  by_cases hy : y ∈ tsupport f
  · rw [eq_one_on_tsupport hf' nest hy, abs_one, mul_one]
    have le := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] at le
    exact (Real.norm_eq_abs _ ▸ le).trans ((hB y).trans (le_max_left _ _))
  · have z : fderiv ℝ f y = 0 := by
      by_contra k
      exact hy (support_fderiv_subset ℝ k)
    simp only [cutoffPartial, z, zero_apply, abs_zero]
    positivity

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- Every rung gate lies inside the plateau of a form-scale mask four times finer than the
gate's finest rung. -/
theorem twoHoleGateRep_keep (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (hδ : 0 < δ) (i : ℕ) {width : ℝ} (hw : 0 < width)
    (fine : 4 * width ≤ 2 * ((8 * δ) / (2:ℝ) ^ i / (l:ℝ)))
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    twoHoleSmoothRep (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) width q *
      E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i q =
    E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i q := by
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  change _ * (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) q *
    E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q) = _
  rw [← mul_assoc]
  congr 1
  exact twoHoleSmoothRep_mul_of_scale _ _ _ hw (by positivity) fine q

/-- The gate symbol at rung `i` is below the gate at rung `i+1` with half-step heavier weight. -/
theorem twoHoleGateRep_abs_le_next (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ r_obs p_exp q_exp δ : ℝ) (hδ : 0 < δ) (i : ℕ)
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    |E.twoHoleGateRep η hη c R Z ζ r_obs p_exp q_exp δ i q| ≤
      1 * |E.twoHoleGateRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) δ (i+1) q| := by
  have lpos : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hl)
  rw [one_mul]
  change |twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) q *
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp q_exp q| ≤
    |twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i+1)) q *
      E.twoHoleWeightRep η hη c R Z ζ r_obs p_exp (q_exp + 1/2) q|
  obtain ⟨w0, ww⟩ := twoHoleWeightRep_le_half E η hη c R Z ζ r_obs p_exp q_exp q
  have m0 : 0 ≤ twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) q :=
    twoHoleSmoothRep_nonneg (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) ((8 * δ) / (2:ℝ) ^ i / (l:ℝ)) q
  have mm : twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) q ≤
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i+1)) q := by
    have e : (8 * δ) / (2:ℝ) ^ (i+1) / (l:ℝ) = (8 * δ) / (2:ℝ) ^ i / (l:ℝ) / 2 := by
      rw [pow_succ]; field_simp
    have key := twoHoleSmoothRep_le_half (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) (δ := (8 * δ) / (2:ℝ) ^ i / (l:ℝ)) (by positivity) q
    rw [← e] at key
    exact key
  rw [abs_of_nonneg (mul_nonneg m0 w0), abs_of_nonneg (mul_nonneg (m0.trans mm) (w0.trans ww))]
  exact mul_le_mul mm ww w0 (m0.trans mm)

end GroundCell

end ThermalCrystals.Ground
