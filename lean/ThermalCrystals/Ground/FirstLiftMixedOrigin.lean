import ThermalCrystals.Ground.DyadicAssemblyPuncture

/-! # Removing the first-tag puncture using the local kinetic norm -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground
open DyadicAssembly

theorem firstLift_unpuncture {n : ℕ} (hn : 0 < n) (R : ℝ) :
    (volume : Measure (Space n)).restrict (ball 0 R \ {0}) = volume.restrict (ball 0 R) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply Measure.restrict_congr_set
  filter_upwards [(volume : Measure (Space n)).ae_ne (0 : Space n)] with x hx
  change (x ∈ ball (0 : Space n) R ∧ x ≠ 0) ↔ x ∈ ball (0 : Space n) R
  exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩

/-- In all lifted dimensions the unweighted L² mass itself is a shell
bound of exponent zero. The cutoff error then decays with exponent
n/2-1. There is no boundary functional to specify at the origin. -/
theorem firstLift_across_zero {n : ℕ} (hn : 2 < n) {R : ℝ} (hR : 0 < R)
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {i : Fin n} {f g : Space n → H}
    (hf : MemLp f 2 (volume.restrict (ball 0 R)))
    (hg : MemLp g 2 (volume.restrict (ball 0 R))) (punctured : PartialOn R i f g)
    (φ : Space n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball 0 R) :
    (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) = -∫ x, φ x • g x := by
  have hn' : 0 < n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  have eq : (volume : Measure (Space n)).restrict (closedBall 0 R) =
      volume.restrict (ball 0 R) := by
    apply Measure.restrict_congr_set
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere volume (0 : Space n) R)] with x hx
    change dist x 0 ≤ R ↔ dist x 0 < R
    exact ⟨fun h => lt_of_le_of_ne h (fun e => hx (mem_sphere.mpr e)),fun h => h.le⟩
  have mem : MemLp f 2 (volume.restrict (closedBall 0 R)) := by rwa [eq]
  let M := ∫⁻ x in closedBall 0 R, ‖f x‖ₑ^2
  have fin : M < (⊤ : ℝ≥0∞) := (memLp_two_iff_lintegral mem.aestronglyMeasurable).mp mem
  have shell : ShellBound R 0 f := by
    refine ⟨mem.aestronglyMeasurable,M.toReal,ENNReal.toReal_nonneg,?_⟩
    intro m
    rw [Real.rpow_zero,mul_one,ENNReal.ofReal_toReal fin.ne]
    exact lintegral_mono_set (dyadicShell_subset_closedBall n hR m)
  have dim : (2:ℝ) < n := by exact_mod_cast hn
  exact punctured.across_zero hn' hR shell (by linarith only [dim]) hf hg φ hd hc hs

end ThermalCrystals.Ground