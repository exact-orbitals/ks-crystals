import ThermalCrystals.Ground.FirstLiftMixedInverse
import ThermalCrystals.Ground.FirstLiftOrdered

/-! # The dyadic form mass of a receiver row on the fine exterior chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine DyadicAssembly
open private g1_openDyadic_cover from ThermalCrystals.Ground.G1RungTwoDyadicWeakGlue
open private firstLift_inverse_rate firstLift_dyadic_le from ThermalCrystals.Ground.FirstLiftMixedInverse
open private firstLift_fill from ThermalCrystals.Ground.FirstLiftOrdered

/-- The form part of T2 comes with an extra squared shell radius.
Its mass is summable without any derivative estimate on the multiplier. -/
theorem firstLift_seed_mass {F : Type*} [NormedAddCommGroup F]
    {r s ε A : ℝ} (hr : 0 < r) (he : ε < 1/2) (v : Phys × Phys → F)
    (shell : ∀ t : ℝ, 0 < t → t ≤ r/2 →
      let U := g1RungTwoAnnulus t ×ˢ ball (0 : Phys) s
      MemLp v 2 (volume.restrict U) ∧
      t ^ (-(3:ℝ)) * (t^2 * ∫ z in U, ‖v z‖^2) ≤ (A * t ^ (-ε))^2) :
    let U := ball (0 : Phys) (r/2) ×ˢ ball (0 : Phys) s
    MemLp v 2 (volume.restrict U) ∧
      (∫⁻ z in U, ‖v z‖ₑ^2) ≤ ENNReal.ofReal (firstLiftInverseCost r ε A) := by
  intro U
  let Y := ball (0 : Phys) s
  let P := (ball (0 : Phys) (r/2) \ {0}) ×ˢ Y
  have fill : (volume : Measure (Phys × Phys)).restrict P = volume.restrict U :=
    firstLift_fill 0 r s
  rw [← fill]
  let t := dyadicShellRadius (r/2)
  let V (m : ℕ) := g1RungTwoAnnulus (t m) ×ˢ Y
  have ht (m : ℕ) : 0 < t m := dyadicShellRadius_pos (half_pos hr) m
  have row (m : ℕ) := shell (t m) (ht m) (firstLift_dyadic_le (half_pos hr) m)
  have sub : P ⊆ ⋃ m, V m := by
    intro z hz
    obtain ⟨m,h⟩ := mem_iUnion.mp (g1_openDyadic_cover (half_pos hr) hz.1)
    exact mem_iUnion.mpr ⟨m,h,hz.2⟩
  have meas : AEStronglyMeasurable v (volume.restrict P) :=
    (aestronglyMeasurable_iUnion_iff.mpr (fun m => (row m).1.aestronglyMeasurable)).mono_measure
      (Measure.restrict_mono_set volume sub)
  have cost (m : ℕ) : (∫⁻ z in V m, ‖v z‖ₑ^2) ≤
      ENNReal.ofReal (4*A^2 * (t m) ^ (1-2*ε)) := by
    have h := (row m).1.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
    have pos : ∀ᵐ z ∂volume.restrict (V m), 0 ≤ ‖v z‖^2 := ae_of_all _ fun _ => sq_nonneg _
    simp_rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal h pos]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (firstLift_inverse_rate (ht m) (row m).2)
    have eq : (2/t m)^2 * (t m)^2 = 4 := by
      rw [← mul_pow,div_mul_cancel₀ _ (ht m).ne']
      norm_num
    rw [← mul_assoc,eq]
    exact le_mul_of_one_le_left (integral_nonneg_of_ae pos) (by norm_num)
  have bound : (∫⁻ z in P, ‖v z‖ₑ^2) ≤ ENNReal.ofReal (firstLiftInverseCost r ε A) := by
    calc
      _ ≤ ∫⁻ z in ⋃ m, V m, ‖v z‖ₑ^2 := lintegral_mono_set sub
      _ ≤ ∑' m, ∫⁻ z in V m, ‖v z‖ₑ^2 := lintegral_iUnion_le _ _
      _ ≤ ∑' m, ENNReal.ofReal (4*A^2 * (t m) ^ (1-2*ε)) := tsum_le_tsum cost
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (show 0 ≤ 4*A^2 by positivity) (Real.rpow_nonneg (ht m).le (1-2*ε)))
        ((dyadicShellRadius_rpow_summable (half_pos hr)
          (show 0 < 1-2*ε by linarith)).mul_left (4*A^2))).symm
  exact ⟨(memLp_two_iff_lintegral meas).mpr (bound.trans_lt ENNReal.ofReal_lt_top),bound⟩

end ThermalCrystals.Ground
