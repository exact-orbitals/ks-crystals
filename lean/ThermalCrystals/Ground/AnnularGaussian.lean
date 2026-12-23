module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Cutoff Gaussians times a power of the radius

The function `ψ(t) e^(-t²/2) t^m`. If a linear combination of finitely many vectors has norm
bounded below, then so has one of the vectors.
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff BigOperators

namespace ThermalCrystals.Ground

/-- The radial function `ψ(t) e^(-t²/2) t^m` of a cutoff Gaussian times a homogeneous function of
degree `m`. -/
def finiteGaussianProfile (m : ℕ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ m * ψ t * Real.exp (- t ^ 2 / 2)

theorem finiteGaussianProfile_smooth (m : ℕ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (finiteGaussianProfile m ψ) := by
  unfold finiteGaussianProfile
  fun_prop

theorem finiteGaussianProfile_support (m : ℕ) (ψ : ℝ → ℝ) :
    tsupport (finiteGaussianProfile m ψ) ⊆ tsupport ψ := by
  change tsupport ((fun t : ℝ => t ^ m) * ψ * (fun t => Real.exp (-t ^ 2 / 2))) ⊆ _
  exact tsupport_mul_subset_left.trans tsupport_mul_subset_right

/-- If a linear combination with coefficient sum below `B` has norm at least `δ`, one of the vectors
has norm at least `δ / B`. -/
theorem exists_annular_coefficient_large {ι H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (I : Finset ι) (c : ι → ℝ) (v : ι → H) {δ B : ℝ}
    (hδ : 0 < δ) (hB : ∑ i ∈ I, |c i| < B) (hs : δ ≤ ‖∑ i ∈ I, c i • v i‖) :
    ∃ i ∈ I, δ / B ≤ ‖v i‖ := by
  classical
  by_contra h
  have hsmall (i : ι) (hi : i ∈ I) : ‖v i‖ ≤ δ / B :=
    (lt_of_not_ge fun hv => h ⟨i, hi, hv⟩).le
  have hB0 : 0 < B := (Finset.sum_nonneg fun i _ => abs_nonneg (c i)).trans_lt hB
  apply (not_lt_of_ge hs)
  calc
    ‖∑ i ∈ I, c i • v i‖ ≤ ∑ i ∈ I, |c i| * ‖v i‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le I (fun i => c i • v i)
    _ ≤ ∑ i ∈ I, |c i| * (δ / B) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsmall i hi) (abs_nonneg _)
    _ = (∑ i ∈ I, |c i|) * (δ / B) := (Finset.sum_mul _ _ _).symm
    _ < B * (δ / B) := mul_lt_mul_of_pos_right hB (div_pos hδ hB0)
    _ = δ := by rw [mul_comm, div_mul_cancel₀ _ hB0.ne']

end ThermalCrystals.Ground
