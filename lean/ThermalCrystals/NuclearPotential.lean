module

public import ThermalCrystals.PeriodicGreenSymbol
public import ThermalCrystals.SectorKinetic
public import ThermalCrystals.CanonicalGibbsWeights
public import ThermalCrystals.Laplacian
public import ThermalCrystals.Uniqueness.DensityEnergy

/-! # The nuclear potential, and weak `L³` on the primitive cell -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal

namespace ThermalCrystals.Interacting

/-- A function in `L³` is in weak `L³`, by Chebyshev's inequality. -/
theorem weakCellL3_of_memLp (Λ : Lattice) {f : Cell → ℝ} (hf : MemLp f 3 μcell) :
    WeakCellL3 Λ f := by
  let dx := cellMeasure Λ
  have hf' : MemLp f 3 dx := hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hf'.aestronglyMeasurable, (eLpNorm f 3 dx).toReal ^ 3, ?_⟩
  intro t ht
  have H := mul_meas_ge_le_pow_eLpNorm' dx (p := 3) (f := f)
    (by norm_num) (by norm_num) (ENNReal.ofReal t)
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at H
  have H' := ENNReal.toReal_mono (ENNReal.pow_ne_top hf'.eLpNorm_lt_top.ne) H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht.le] at H'
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := dx) ?_) (by positivity)) H'
  intro x hx
  change ENNReal.ofReal t ≤ ‖f x‖ₑ
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hx)

/-- Weak `L³` is closed under subtraction. -/
theorem WeakCellL3.sub {Λ : Lattice} {f g : Cell → ℝ}
    (hf : WeakCellL3 Λ f) (hg : WeakCellL3 Λ g) :
    WeakCellL3 Λ (fun x => f x - g x) := by
  obtain ⟨hmf, A, hA⟩ := hf
  obtain ⟨hmg, B, hB⟩ := hg
  refine ⟨hmf.sub hmg, 8*(A+B), ?_⟩
  intro t ht
  let dx := cellMeasure Λ
  let S := {x | t/2 < |f x|}
  let T := {x | t/2 < |g x|}
  have sub : {x | t < |f x - g x|} ⊆ S ∪ T := by
    intro x hx
    change t < |f x - g x| at hx
    change t/2 < |f x| ∨ t/2 < |g x|
    by_contra! h
    linarith [h.1, h.2, abs_sub (f x) (g x)]
  have hvol := (measureReal_mono (μ := dx) sub).trans (measureReal_union_le S T)
  have h1 := hA (t/2) (by positivity)
  have h2 := hB (t/2) (by positivity)
  change (t/2)^3 * dx.real S ≤ A at h1
  change (t/2)^3 * dx.real T ≤ B at h2
  exact (mul_le_mul_of_nonneg_left hvol (by positivity : 0 ≤ t^3)).trans (by linarith)

end ThermalCrystals.Interacting
