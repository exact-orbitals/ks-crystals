import ThermalCrystals.NearbyWeightedSobolev
import ThermalCrystals.GroundSmallPowerPoincare

/-! Weighted Poincaré–Sobolev for the mean-free part of a nearby Bloch
bottom orbital, in the same physical lattice and normalized cell measure. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Nearby BottomLower

private theorem mean_zero_mass {L : Lattice} {w : Cell → ℂ} (hw : MemH1 w) (hz : coeff w 0 = 0) :
    (∫ x, ‖w x‖^2 ∂μcell) ≤ groundPoincareConst L * (kinForm L 0 w w).re := by
  have hp := parseval hw.1
  have hk := (Uniqueness.hasSum_kinetic_norm_sq L 0 hw).mul_left (groundPoincareConst L)
  apply hasSum_le (fun n => ?_) hp hk
  by_cases hn : n=0
  · subst n; simp [hz]
  · rw [←mul_assoc]; exact le_mul_of_one_le_left (sq_nonneg _) (kinetic_gap L hn)

/-- The constant depends on the physical lattice and the 8/5 bound of the
ground square. It applies to the complex, zero-Fourier-mode-free remainder. -/
theorem mean_zero_weighted_moment (L : Lattice) {W : ℝ} (hW : 0 ≤ W) :
    ∃ C ≥ (0:ℝ), ∀ {g : Cell → ℝ} {w : Cell → ℂ},
      eLpNorm (fun x => g x^2) (ENNReal.ofReal (8/5:ℝ)) μcell ≤ ENNReal.ofReal W →
      ∀ hw : MemH1 w, coeff w 0 = 0 →
      Integrable (fun x => g x^2*‖w x‖^(9/4:ℝ)) μcell ∧
      (∫ x, g x^2*‖w x‖^(9/4:ℝ) ∂μcell)^(8/9:ℝ) ≤ C * (kinForm L 0 w w).re := by
  let c := kinCoercConst L
  have hc : 0 < c := kinCoercConst_pos L
  let P := groundPoincareConst L
  have hP : 0 ≤ P := (groundPoincareConst_pos L).le
  obtain ⟨K,hK,sob⟩ := fourier_h1_lpNorm_six
  let D := K^2 * (c⁻¹+7*P)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨W^(8/9:ℝ)*D,by positivity,fun {g w} weight hw hz => ?_⟩
  obtain ⟨six,hs⟩ := sob w hw
  have h := weighted_moment hW weight six
  let T := (kinForm L 0 w w).re
  let N := ∫ x, ‖w x‖^2 ∂μcell
  let E := Passage.cellEnergy w
  have co := Uniqueness.kinetic_h1_coercive L (κ:=0) (by simp [BZ,Set.mem_pi]) hw
  change c*E ≤ T+7*c*N at co
  have mp : N ≤ P*T := mean_zero_mass hw hz
  have eb : E ≤ (c⁻¹+7*P)*T := by
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      c*E ≤ T+7*c*N := co
      _ ≤ T+7*c*(P*T) := add_le_add_right (mul_le_mul_of_nonneg_left mp (by positivity)) T
      _ = _ := by field_simp [hc.ne']
  have en : 0 ≤ E := tsum_nonneg fun _ => by positivity
  have ss : (lpNorm w 6 μcell)^2 ≤ D*T := calc
    _ ≤ (K*Real.sqrt E)^2 := pow_le_pow_left₀ lpNorm_nonneg hs 2
    _ = K^2 * E := by rw [mul_pow,Real.sq_sqrt en]
    _ ≤ K^2*((c⁻¹+7*P)*T) := mul_le_mul_of_nonneg_left eb (sq_nonneg _)
    _ = _ := by dsimp only [D]; ring
  exact ⟨h.1,h.2.trans ((mul_le_mul_of_nonneg_left ss (Real.rpow_nonneg hW _)).trans_eq (mul_assoc ..).symm)⟩

end ThermalCrystals.ContinuumTarget
