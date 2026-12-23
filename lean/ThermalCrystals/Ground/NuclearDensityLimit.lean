module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The density at the nuclei without the second cutoff

The states with a second hole of radius `ρ` about a nucleus have a density at that nucleus that
tends to zero along the sequence, for every fixed `ρ`. Without the second hole the density is
larger by at most `ω ρ`, uniformly along the sequence, and `ω ρ → 0` as `ρ → 0⁺`. So the density
without the second hole tends to zero as well, which contradicts a positive lower bound for its
sum over finitely many nuclei (`contact_contradiction_modulus`).
-/

@[expose] public noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

/-- Let `κ j R ≥ 0` be the density at the nucleus `R` in the `j`-th state, for `R` in a finite
set, `τ j R ρ` the density there with a second hole of radius `ρ` about `R`, and `nrm j ≥ a > 0`
the norm of the state. If `τ j R ρ → 0` for every fixed `ρ`, and `κ j R ≤ τ j R ρ + ω ρ` for large
`j` with `ω ρ → 0` as `ρ → 0⁺`, then the weighted sum of the normalized `κ j R` is not bounded
below by a positive number. -/
theorem contact_contradiction_modulus {ι : Type*} (s : Finset ι) (ζ : ι → ℝ)
    (hζ : ∀ R ∈ s, 0 ≤ ζ R) (κ : ℕ → ι → ℝ) (τ : ℕ → ι → ℝ → ℝ) (nrm : ℕ → ℝ) {a : ℝ}
    (ha : 0 < a) (hnrm : ∀ j, a ≤ nrm j) (hκ : ∀ j, ∀ R ∈ s, 0 ≤ κ j R)
    (decay : ∀ R ∈ s, ∀ ρ > (0 : ℝ), Tendsto (fun j => τ j R ρ) atTop (𝓝 0))
    (removal : ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ R ∈ s, ∀ ρ > (0 : ℝ), ∀ᶠ j in atTop, κ j R ≤ τ j R ρ + ω ρ)
    (transport : ∃ cstar > (0 : ℝ), ∀ᶠ j in atTop,
      cstar ≤ ∑ R ∈ s, ζ R * (κ j R / nrm j ^ 2)) : False := by
  obtain ⟨ω, hω, hrem⟩ := removal
  obtain ⟨cstar, hc, htr⟩ := transport
  -- every density tends to zero: `j → ∞` at fixed `ρ`, then `ρ → 0`
  have hzero : ∀ R ∈ s, Tendsto (fun j => κ j R) atTop (𝓝 0) := by
    intro R hR
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ρ, hρ, hsmall⟩ := ((hω.eventually (gt_mem_nhds (half_pos hε))).and
      self_mem_nhdsWithin).exists
    have hτ := (decay R hR ρ hsmall).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hτ.and (hrem R hR ρ hsmall))
    refine ⟨J, fun j hj => ?_⟩
    obtain ⟨h1, h2⟩ := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hκ j R hR)]
    linarith
  -- hence the transport sum tends to zero
  have hbound : ∀ j, ∑ R ∈ s, ζ R * (κ j R / nrm j ^ 2) ≤ ∑ R ∈ s, ζ R * (κ j R / a ^ 2) := by
    intro j
    apply Finset.sum_le_sum
    intro R hR
    apply mul_le_mul_of_nonneg_left _ (hζ R hR)
    apply div_le_div_of_nonneg_left (hκ j R hR) (by positivity)
    exact pow_le_pow_left₀ ha.le (hnrm j) 2
  have hlim : Tendsto (fun j => ∑ R ∈ s, ζ R * (κ j R / a ^ 2)) atTop (𝓝 0) := by
    have := tendsto_finsetSum s fun R hR => ((hzero R hR).div_const (a ^ 2)).const_mul (ζ R)
    simpa using this
  have hev : ∀ᶠ j in atTop, ∑ R ∈ s, ζ R * (κ j R / a ^ 2) < cstar :=
    hlim.eventually (gt_mem_nhds hc)
  obtain ⟨j, hj1, hj2⟩ := (htr.and hev).exists
  linarith [hbound j]

end ThermalCrystals.Ground
