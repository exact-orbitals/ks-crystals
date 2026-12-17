import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Contact closing step with a general removal modulus

`contact_contradiction` (`ContactSkeleton.lean`) asks for a one-hole removal loss of the form
`C * ρ ^ θ`. The hole-tail removal gives only a modulus `ω ρ = ⨅ K, (C K * ρ + t K)`, which tends
to zero as `ρ → 0⁺` but is not a power. The closing bookkeeping uses only `ω ρ → 0`.

* `contact_contradiction_modulus`: the closing step with the loss `ω ρ`, where `ω` is any
  function tending to `0` at `0⁺`.
* `holeTailModulus`, `tendsto_holeTailModulus`, `le_holeTailModulus`: the hole-tail modulus
  tends to zero when the costs `C K` and the tails `t K` are nonnegative and `t K → 0`, and a
  bound that holds for every cutoff `K` holds for the modulus.
-/

noncomputable section

open Filter Topology

namespace ThermalCrystals.Ground

/-- **Closing step of the contact argument, with a general removal modulus.** Let `κ j R ≥ 0` be the
one-hole spectator contact at the ion `R` of a fixed finite transport ball, `τ j R ρ` its
two-hole trace with second-hole radius `ρ`, and `nrm j ≥ a > 0`. If every two-hole trace tends
to zero at fixed `ρ`, the one-hole loss is `ω ρ` uniformly in `j` with `ω ρ → 0` as `ρ → 0⁺`,
and the transport inequality holds for the normalized sequence, the bad sequence cannot
exist. -/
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
  -- every one-hole contact tends to zero: `j → ∞` at fixed `ρ`, then `ρ → 0`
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

/-- Hole-tail modulus: low modes cost `C K * ρ`, the tail `t K` is uniform. -/
def holeTailModulus (C t : ℕ → ℝ) (ρ : ℝ) : ℝ := ⨅ K, (C K * ρ + t K)

/-- For `ρ ≥ 0` and nonnegative costs and tails, the family `K ↦ C K * ρ + t K` is bounded
below by `0`. -/
private theorem holeTail_bddBelow {C t : ℕ → ℝ} (hC : ∀ K, 0 ≤ C K) (ht : ∀ K, 0 ≤ t K)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : BddBelow (Set.range fun K => C K * ρ + t K) :=
  ⟨0, by
    rintro _ ⟨K, rfl⟩
    exact add_nonneg (mul_nonneg (hC K) hρ) (ht K)⟩

/-- The hole-tail modulus tends to zero as `ρ → 0⁺`, when the low-mode costs and the tails are
nonnegative and the tails tend to zero. -/
theorem tendsto_holeTailModulus {C t : ℕ → ℝ} (hC : ∀ K, 0 ≤ C K) (ht : ∀ K, 0 ≤ t K)
    (htail : Tendsto t atTop (𝓝 0)) :
    Tendsto (holeTailModulus C t) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
  have hCK : 0 < C K + 1 := by linarith [hC K]
  refine ⟨ε / (2 * (C K + 1)), by positivity, fun ρ hρ hdist => ?_⟩
  have hρ0 : (0 : ℝ) < ρ := hρ
  rw [Real.dist_eq, sub_zero, abs_of_pos hρ0] at hdist
  have hnn : 0 ≤ holeTailModulus C t ρ :=
    Real.iInf_nonneg fun K' => add_nonneg (mul_nonneg (hC K') hρ0.le) (ht K')
  have hle : holeTailModulus C t ρ ≤ C K * ρ + t K :=
    ciInf_le (holeTail_bddBelow hC ht hρ0.le) K
  have hmul : C K * ρ < ε / 2 := by
    have h1 : C K * ρ ≤ (C K + 1) * ρ := by nlinarith
    have h2 : (C K + 1) * ρ < (C K + 1) * (ε / (2 * (C K + 1))) :=
      mul_lt_mul_of_pos_left hdist hCK
    have h3 : (C K + 1) * (ε / (2 * (C K + 1))) = ε / 2 := by
      field_simp
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

/-- A bound that holds with the loss `C K * ρ + t K` for every cutoff `K` holds with the
hole-tail modulus. -/
theorem le_holeTailModulus {C t : ℕ → ℝ} (hC : ∀ K, 0 ≤ C K) (ht : ∀ K, 0 ≤ t K)
    {x y ρ : ℝ} (hρ : 0 ≤ ρ) (h : ∀ K, x ≤ y + (C K * ρ + t K)) :
    x ≤ y + holeTailModulus C t ρ := by
  have hle : x - y ≤ holeTailModulus C t ρ :=
    (le_ciInf_iff (holeTail_bddBelow hC ht hρ)).mpr fun K => by linarith [h K]
  linarith

end ThermalCrystals.Ground
