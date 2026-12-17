import ThermalCrystals.Ground.G1FirstLiftModeReadout
import ThermalCrystals.Ground.TheoremJBSourceIncrement
import ThermalCrystals.Ground.G1RungTwoFactor

/-! # Field cancellation and common lower profiles of the once-gated top source

The observation radii in the conormal and first-lift estimates may differ.
Both multipliers return to the same physical column before angular coupling.
-/

noncomputable section
open MeasureTheory Metric

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S ncol

/-- The depth-zero output symbol divided by the field paid at depth two. -/
def g2TopFactor (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ)
    (q : ColumnIndex' ncol → ℝ) : K →L[ℂ] K :=
  let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((8 * δ) / (l : ℝ)) ncol
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  spectatorMul' S ncol (fun p => j p * (q p / F p))

/-- Equation (2) for any bounded symbol, including a Taylor coefficient
or remainder. Only the fixed-cell boundedness of the field is used. -/
theorem g2_top_factor_cancel (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (q : ColumnIndex' ncol → ℝ) (hq : BddSymbol q) (v : K) :
    E.g2TopFactor η c R Z ζ o δ q
      (E.twoHolePhysicalSmoothMask c R (2 * δ) (E.twoHoleWeightMul η c R Z ζ o 1 0 v)) =
    E.twoHolePhysicalSmoothMask c R (8 * δ) (spectatorMul' S ncol q v) := by
  let X := cellPoint S c
  let Y := cellPoint S R
  let j₀ := twoHoleSmooth X Y ((8 * δ) / (l : ℝ)) ncol
  let j₁ := twoHoleSmooth X Y ((2 * δ) / (l : ℝ)) ncol
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  let B : ColumnIndex' ncol → ℝ := fun p => q p / F p
  have h₀ : BddSymbol j₀ := ⟨measurable_twoHoleSmooth _ _ _ _, 1, abs_twoHoleSmooth_le _ _ _ _⟩
  have h₁ : BddSymbol j₁ := ⟨measurable_twoHoleSmooth _ _ _ _, 1, abs_twoHoleSmooth_le _ _ _ _⟩
  let W := E.twoHoleWeightRep η hη c R Z ζ o 1 0
  have hw : (fun p : ColumnIndex' ncol => W p.2.2.2) = F := by
    funext p
    change E.twoHoleWeightFn η c R Z ζ o 1 0 (fun i => (p.2.2.2 i).1) =
      E.twoHoleFieldFn η c R Z ζ o (fun i => (p.2.2.2 i).1)
    simp only [twoHoleWeightFn, Real.rpow_one, Real.rpow_zero, mul_one]
  have hF : BddSymbol F := by
    rw [← hw]
    exact ⟨W.continuous.measurable.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)),
      ‖W‖, fun p => by simpa only [Real.norm_eq_abs] using W.norm_coe_le_norm p.2.2.2⟩
  have hpos (p : ColumnIndex' ncol) : 1 ≤ F p := E.one_le_twoHoleFieldFn η c R Z ζ o _
  have hB : BddSymbol B := by
    obtain ⟨C,hC⟩ := hq.bdd
    refine ⟨hq.meas.div hF.meas, C, fun p => ?_⟩
    change |q p / F p| ≤ C
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le (hpos p))]
    exact (div_le_self (abs_nonneg _) (hpos p)).trans (hC p)
  have he : (j₀ * B) * (j₁ * F) = j₀ * q := by
    funext p
    have hs : 2 * ((2 * δ) / (l : ℝ)) ≤ (8 * δ) / (l : ℝ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have ha : j₀ p * j₁ p = j₀ p := twoHoleSmooth_mul_of_two_le (by positivity) hs p
    change (j₀ p * (q p / F p)) * (j₁ p * F p) = j₀ p * q p
    calc
      _ = (j₀ p * j₁ p) * ((q p / F p) * F p) := by ring
      _ = _ := by rw [ha, div_mul_cancel₀ _ (zero_lt_one.trans_le (hpos p)).ne']
  have hW : E.twoHoleWeightMul η c R Z ζ o 1 0 = spectatorMul' S ncol F := by
    unfold twoHoleWeightMul
    simp only [Real.rpow_one, Real.rpow_zero, mul_one, F]
  rw [hW]
  change ((spectatorMul' S ncol (j₀ * B)).comp
      ((spectatorMul' S ncol j₁).comp (spectatorMul' S ncol F))) v =
    ((spectatorMul' S ncol j₀).comp (spectatorMul' S ncol q)) v
  rw [← spectatorMul'_mul h₁ hF, ← spectatorMul'_mul (h₀.mul hB) (h₁.mul hF),
    ← spectatorMul'_mul h₀ hq, he]

end ThermalCrystals.Ground.GroundCell
