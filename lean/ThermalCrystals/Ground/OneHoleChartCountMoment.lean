module

public import ThermalCrystals.Ground.TwoHoleCountMoments
public import ThermalCrystals.Ground.CountMoment
public import ThermalCrystals.Ground.TransportChart

/-! All smooth occupation-count moments at a single centre are bounded uniformly in the ground
ensemble. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open Interacting Transport GroundCell

/-- The two lattice-window indices used in the smooth count majorant. -/
private abbrev Windows := (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ)

/-- The count window centred at the same observation point for both indices of the majorant. -/
private def sameCentreWindow (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (c : Phys) : Windows → Set Cell :=
  Sum.elim (twoHoleCountWindow Λ l hl 1 c) (twoHoleCountWindow Λ l hl 1 c)

/-- Arbitrarily high powers of the smooth count at one centre have a uniform
ground-law moment, with the constant chosen before the cell, ensemble and centre. -/
theorem oneHole_ground_smooth_count_moment {Λ : Lattice} (M : NeutralMotif Λ) (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys),
      ∫⁻ X, ENNReal.ofReal ((twoHoleCountMajorant l (reducePosition (Λ.supercell l hl) c)
          (reducePosition (Λ.supercell l hl) c) (fun i => (X i).1)) ^ p) ∂E.configurationLaw ≤
        ENNReal.ofReal C := by
  let P := p + 1
  obtain ⟨K, hK, cap⟩ := ground_count_moment M (twoHoleCountWindowRadius Λ 1) P
  let w : Windows → ℝ := windowMass 1
  let W := ∑' i, w i
  have hw : Summable w := windowMass_summable 1
  have w0 (i) : 0 ≤ w i := windowMass_nonneg 1 i
  have W0 : 0 ≤ W := tsum_nonneg w0
  refine ⟨W ^ p * (W * K), by positivity, ?_⟩
  intro l hl E c
  let S := Λ.supercell l hl
  let U := sameCentreWindow Λ l hl c
  let A (j : Windows) (X : SectorConfig (M.q * l ^ 3)) := 1 + electronCount (U j) X
  let F (X : SectorConfig (M.q * l ^ 3)) := twoHoleCountMajorant l (reducePosition S c)
    (reducePosition S c) (fun i => (X i).1)
  have Umeas (j) : MeasurableSet (U j) := by cases j <;> apply measurableSet_twoHoleCountWindow
  have A0 (j X) : 0 ≤ A j X := by dsimp [A]; linarith [electronCount_nonneg (U j) X]
  have Acap (j X) : A j X ≤ 1 + (M.q * l ^ 3 : ℕ) := by
    simpa only [A, add_comm] using add_le_add_left (electronCount_le_card (U j) X) 1
  have each (j) : (∫⁻ X, ENNReal.ofReal (A j X ^ P) ∂E.configurationLaw) ≤ ENNReal.ofReal K := by
    cases j <;> exact cap E _
  let B (j : Windows) (X : SectorConfig (M.q * l ^ 3)) := w j * A j X ^ P
  have sumB (X) : Summable (fun j => B j X) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (w0 j) (pow_nonneg (A0 j X) _))
      (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A0 j X) (Acap j X) _) (w0 j))
      (hw.mul_right _)
  have point (X) : F X ^ p ≤ W ^ p * ∑' j, B j X := by
    have hFX : 1 ≤ F X := one_le_twoHoleCountMajorant ..
    let q : TwoColumnIndex (M.q * l ^ 3) := (0, 0, 0, X)
    have hwin : F X ≤ ∑' j, w j * A j X := by
      change twoHoleCountMajorant l (greenProjection S c) (greenProjection S c)
        (fun i => (X i).1) ≤ ∑' j, w j * A j X
      simpa only [w, A, U, sameCentreWindow, q, twoSpecCount, electronCount_eq_sum, windowMass]
        using twoHoleCountMajorant_le_shiftedWindows Λ l hl one_pos c c q
    exact (pow_le_pow_right₀ hFX (Nat.le_succ _)).trans
      ((pow_le_pow_left₀ (zero_le_one.trans hFX) hwin _).trans
        (window_jensen hw w0 (fun j => A0 j X) (fun j => Acap j X) p))
  have Bmeas (j) : AEMeasurable (fun X => ENNReal.ofReal (B j X)) E.configurationLaw :=
    ((Measurable.const_mul (((measurable_electronCount (Umeas j)).const_add 1).pow_const P)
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
