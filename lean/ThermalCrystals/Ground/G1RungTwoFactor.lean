import ThermalCrystals.Ground.G1RungTwoFactorStatements

/-! # Exact cancellation of the single field payment at the wider output mask -/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

theorem g1_rungTwo_paid_factor_holds : E.g1_rungTwo_paid_factor_statement := by
  intro η ρ hη c R Z ζ o δ hδ b hb X Y F T v
  let j₂ := twoHoleSmooth X Y ((2 * δ) / (l : ℝ)) n
  let j₃ := twoHoleSmooth X Y (δ / (l : ℝ)) n
  let B : ColumnIndex' n → ℝ := fun p => b p / F p
  have h₂ : BddSymbol j₂ := ⟨measurable_twoHoleSmooth _ _ _ _, 1, abs_twoHoleSmooth_le _ _ _ _⟩
  have h₃ : BddSymbol j₃ := ⟨measurable_twoHoleSmooth _ _ _ _, 1, abs_twoHoleSmooth_le _ _ _ _⟩
  let W := E.twoHoleWeightRep η hη c R Z ζ o 1 0
  have hw : (fun p : ColumnIndex' n => W p.2.2.2) = F := by
    funext p
    change E.twoHoleWeightFn η c R Z ζ o 1 0 (fun i => (p.2.2.2 i).1) =
      E.twoHoleFieldFn η c R Z ζ o (fun i => (p.2.2.2 i).1)
    simp only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one]
  have hF : BddSymbol F := by
    rw [← hw]
    exact ⟨W.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)),
      ‖W‖, fun p => by simpa only [Real.norm_eq_abs] using W.norm_coe_le_norm p.2.2.2⟩
  have hF₁ (p : ColumnIndex' n) : 1 ≤ F p := E.one_le_twoHoleFieldFn η c R Z ζ o _
  have hB : BddSymbol B := by
    obtain ⟨C,hC⟩ := hb.bdd
    refine ⟨hb.meas.div hF.meas, C, fun p => ?_⟩
    have hp := zero_lt_one.trans_le (hF₁ p)
    change |b p / F p| ≤ C
    rw [abs_div, abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) (hF₁ p)).trans (hC p)
  have he : j₂ * b = (j₂ * B) * (j₃ * F) := by
    funext p
    have hp := zero_lt_one.trans_le (hF₁ p)
    have hδl : 0 < δ / (l : ℝ) := by positivity
    have ha : j₂ p * j₃ p = j₂ p :=
      twoHoleSmooth_mul_of_two_le hδl (by rw [mul_div_assoc]) p
    change j₂ p * b p = (j₂ p * (b p / F p)) * (j₃ p * F p)
    calc
      _ = (j₂ p * j₃ p) * b p := by rw [ha]
      _ = (j₂ p * j₃ p) * ((b p / F p) * F p) := by rw [div_mul_cancel₀ _ hp.ne']
      _ = _ := by ring
  have hW : E.twoHoleWeightMul η c R Z ζ o 1 0 = spectatorMul' S n F := by
    unfold twoHoleWeightMul
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, F]
  rw [hW]
  change ((spectatorMul' S n j₂).comp (spectatorMul' S n b)) v =
      ((spectatorMul' S n (j₂ * B)).comp
        ((spectatorMul' S n j₃).comp (spectatorMul' S n F))) v
  rw [← spectatorMul'_mul h₂ hb, ← spectatorMul'_mul h₃ hF,
    ← spectatorMul'_mul (h₂.mul hB) (h₃.mul hF), he]

end ThermalCrystals.Ground.GroundCell
