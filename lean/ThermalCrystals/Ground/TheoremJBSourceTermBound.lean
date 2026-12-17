import ThermalCrystals.Ground.TheoremJBSourceModeRep
import ThermalCrystals.Ground.TheoremJBSourceMultiplier

/-!
# Theorem J (R-inst-B): bounds of one Taylor term

-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground

section Mask
variable {S : Lattice} {n : ℕ}

end Mask

/-- `|e^{−ζ s} − e^{−ζ s'}| ≤ ζ |s − s'|` for `ζ, s, s' ≥ 0`. -/
theorem abs_exp_neg_mul_sub_le {ζ s s' : ℝ} (hζ : 0 ≤ ζ) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |Real.exp (-(ζ * s)) - Real.exp (-(ζ * s'))| ≤ ζ * |s - s'| := by
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-b) ≤ Real.exp (-a) ∧
      Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    refine ⟨Real.exp_le_exp.2 (by linarith), ?_⟩
    have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
    have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
    rw [h1]
    nlinarith
  rcases le_total s s' with h | h
  · obtain ⟨k1, k2⟩ := key (ζ * s) (ζ * s') (mul_nonneg hζ hs) (mul_le_mul_of_nonneg_left h hζ)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · obtain ⟨k1, k2⟩ := key (ζ * s') (ζ * s) (mul_nonneg hζ hs') (mul_le_mul_of_nonneg_left h hζ)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

section Weighted
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

end Weighted

end ThermalCrystals.Ground
