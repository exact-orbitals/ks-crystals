import ThermalCrystals.Ground.TwoHoleCountMoments
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.TransportChart

/-! # Uniform smooth count powers on the one-hole ground law

Use the summable windows and Jensen estimate of `TwoHoleCountMoments` before
selecting a tag. Both centres of the count majorant are the same receiver.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GroundCell
open private windowMass windowMass_nonneg windowMass_summable window_jensen window_measurable
  from ThermalCrystals.Ground.TwoHoleCountMoments

private abbrev Windows := (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)

private def sameCentreWindow (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c : Phys) : Windows → Set Cell :=
  Sum.elim (twoHoleCountWindow Λ l hl 1 c) (twoHoleCountWindow Λ l hl 1 c)

/-- Arbitrarily high powers of the smooth count at one centre have a uniform
ground-law moment, with the constant chosen before the cell, ensemble and centre. -/
theorem oneHole_ground_smooth_count_moment {Λ : Lattice} (M : NeutralMotif Λ) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys),
      ∫⁻ X, ENNReal.ofReal ((twoHoleCountMajorant l (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) c) (fun i => (X i).1)) ^ p) ∂E.configurationLaw ≤
        ENNReal.ofReal C := by
  obtain ⟨r, hr, a, ha, D, hD, inputs⟩ := groundCountExpMoment_physical M
  obtain ⟨cover, nonempty, hit⟩ := exists_radialCoreBall_chart_cover (twoHoleCountWindowRadius Λ 1) hr
  let P := p + 1
  let K := (cover.card : ℝ) ^ (P + 1) * twoTagMomentConst a D P
  have hK : 0 ≤ K := by
    have hden : 0 ≤ 1 - Real.exp (-a / 2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    dsimp [K, twoTagMomentConst]
    positivity
  let w : Windows → ℝ := windowMass 1
  let W := ∑' i, w i
  have hw : Summable w := windowMass_summable 1
  have w0 (i) : 0 ≤ w i := windowMass_nonneg 1 i
  have W0 : 0 ≤ W := tsum_nonneg w0
  refine ⟨W ^ p * (W * K), by positivity, ?_⟩
  intro l hl E c
  let S := Λ.supercell l hl
  let U := sameCentreWindow Λ l hl c
  let A (j : Windows) (X : SectorConfig (M.q * l ^ 3)) := 1 + taggedCount (U j) X
  let F (X : SectorConfig (M.q * l ^ 3)) := twoHoleCountMajorant l (cellPoint S c)
    (cellPoint S c) (fun i => (X i).1)
  have Umeas (j) : MeasurableSet (U j) := by cases j <;> apply measurableSet_twoHoleCountWindow
  have A0 (j X) : 0 ≤ A j X := by dsimp [A]; linarith [taggedCount_nonneg' (U j) X]
  have Acap (j X) : A j X ≤ 1 + (M.q * l ^ 3 : ℕ) := by
    simpa only [A, add_comm] using add_le_add_left (taggedCount_le' (U j) X) 1
  have cap (z : Phys) :
      ∫⁻ X, ENNReal.ofReal ((1 + taggedCount (radialCoreBall S z (twoHoleCountWindowRadius Λ 1)) X) ^ P)
        ∂E.configurationLaw ≤ ENNReal.ofReal K := by
    have localCap (j) (_ : j ∈ cover) :=
      E.count_pow_lintegral_le P (by linarith : 0 < a / 2) Subset.rfl (inputs E (z+j)).2
    have H := E.count_pow_lintegral_le_cover nonempty (hit S z)
      (fun j _ => measurableSet_radialCoreBall S (z+j) r) P localCap
    dsimp only [K]
    rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact H
  have each (j) : (∫⁻ X, ENNReal.ofReal (A j X ^ P) ∂E.configurationLaw) ≤ ENNReal.ofReal K := by
    cases j <;> exact cap _
  let B (j : Windows) (X : SectorConfig (M.q * l ^ 3)) := w j * A j X ^ P
  have sumB (X) : Summable (fun j => B j X) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (w0 j) (pow_nonneg (A0 j X) _))
      (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A0 j X) (Acap j X) _) (w0 j))
      (hw.mul_right _)
  have point (X) : F X ^ p ≤ W ^ p * ∑' j, B j X := by
    have hFX : 1 ≤ F X := one_le_twoHoleCountMajorant ..
    let q : ColumnIndex' (M.q * l ^ 3) := (0, 0, 0, X)
    have hwin : F X ≤ ∑' j, w j * A j X := by
      change twoHoleCountMajorant l (greenProjection S c) (greenProjection S c)
        (fun i => (X i).1) ≤ ∑' j, w j * A j X
      simpa only [w, A, U, sameCentreWindow, q, twoSpecCount, taggedCount_eq_sum, windowMass]
        using twoHoleCountMajorant_le_shiftedWindows Λ l hl one_pos c c q
    exact (pow_le_pow_right₀ hFX (Nat.le_succ _)).trans
      ((pow_le_pow_left₀ (zero_le_one.trans hFX) hwin _).trans
        (window_jensen hw w0 (fun j => A0 j X) (fun j => Acap j X) p))
  have Bmeas (j) : AEMeasurable (fun X => ENNReal.ofReal (B j X)) E.configurationLaw :=
    ((Measurable.const_mul (((measurable_taggedCount (Umeas j)).const_add 1).pow_const P)
      (w j)).ennreal_ofReal).aemeasurable
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal (W ^ p) * ∑' j, ENNReal.ofReal (B j X) ∂E.configurationLaw := by
      apply lintegral_mono
      intro X
      change ENNReal.ofReal (F X ^ p) ≤
        ENNReal.ofReal (W ^ p) * ∑' j, ENNReal.ofReal (w j * A j X ^ P)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (w0 j) (pow_nonneg (A0 j X) _))
        (sumB X), ← ENNReal.ofReal_mul (pow_nonneg W0 _)]
      exact ENNReal.ofReal_le_ofReal (point X)
    _ = ENNReal.ofReal (W ^ p) * ∑' j, ∫⁻ X, ENNReal.ofReal (B j X) ∂E.configurationLaw := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum Bmeas]
    _ ≤ ENNReal.ofReal (W ^ p) * ∑' j, ENNReal.ofReal (w j) * ENNReal.ofReal K := by
      apply mul_le_mul_right
      refine tsum_le_tsum fun j => ?_
      simp_rw [B, ENNReal.ofReal_mul (w0 j)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (each j) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg w0 hw,
        ← ENNReal.ofReal_mul W0, ← ENNReal.ofReal_mul (pow_nonneg W0 _)]

end ThermalCrystals.Ground
