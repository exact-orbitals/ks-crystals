module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Comparing a finite harmonic expansion on a positive axial ray

A finite sum of homogeneous polynomials restricts on a ray to a polynomial in the distance `t` from
the origin. If the sum is `O(t ^ l)` or `o(t ^ l)` along the ray, then its lower coefficients vanish
there.
-/

@[expose] public section

open Filter Set
open scoped Asymptotics BigOperators Topology

namespace ThermalCrystals.Ground

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- If a finite expansion on a positive ray is bounded at the next degree,
all its coefficients vanish. Each coefficient can be the value of a
homogeneous polynomial at the chosen direction. -/
theorem axial_coefficients_eq_zero_of_bigO (l : ℕ) (c : ℕ → F)
    (h : (fun t : ℝ => ∑ k ∈ Finset.range l, t ^ k • c k)
      =O[𝓝[>] 0] fun t => t ^ l) :
    ∀ k < l, c k = 0 := by
  induction l generalizing c with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ l ih =>
    let P := fun t : ℝ => ∑ k ∈ Finset.range (l + 1), t ^ k • c k
    have hPow : Tendsto (fun t : ℝ => t ^ (l + 1)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t ^ (l + 1)) 0 := (continuous_pow _).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hP0 : P 0 = c 0 := by
      simp [P, Finset.sum_range_succ']
    have hPContinuous : Continuous P := by
      apply continuous_finsetSum
      intro k _
      exact (continuous_pow k).smul continuous_const
    have hValue : Tendsto P (𝓝[>] 0) (𝓝 (c 0)) := by
      rw [← hP0]
      exact (hPContinuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hHead : c 0 = 0 := tendsto_nhds_unique hValue (h.trans_tendsto hPow)
    have hFactor (t : ℝ) : P t =
        t • (∑ k ∈ Finset.range l, t ^ k • c (k + 1)) := by
      simp only [P, Finset.sum_range_succ', hHead, smul_zero, add_zero,
        pow_succ', mul_smul, Finset.smul_sum]
    obtain ⟨C, hC⟩ := h.isBigOWith
    have hTail : (fun t : ℝ => ∑ k ∈ Finset.range l, t ^ k • c (k + 1))
        =O[𝓝[>] 0] fun t => t ^ l := by
      apply Asymptotics.IsBigO.of_bound C
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      filter_upwards [hC.bound, hpos] with t ht htpos
      change ‖P t‖ ≤ C * ‖t ^ (l + 1)‖ at ht
      rw [hFactor, norm_smul, pow_succ', norm_mul, mul_left_comm C] at ht
      exact le_of_mul_le_mul_left ht (norm_pos_iff.mpr htpos.ne')
    intro k hk
    cases k with
    | zero => exact hHead
    | succ k => exact ih (fun j => c (j + 1)) hTail k (Nat.lt_of_succ_lt_succ hk)

/-- A homogeneous axial trace cannot have a nonzero coefficient at the
degree where a little-o remainder has been established. -/
theorem axial_coefficient_eq_zero_of_littleO (l : ℕ) (c : F)
    (h : (fun t : ℝ => t ^ l • c) =o[𝓝[>] 0] fun t => t ^ l) :
    c = 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hf := h.tendsto_inv_smul_nhds_zero
  have hconst : (fun t : ℝ => (t ^ l)⁻¹ • (t ^ l • c)) =ᶠ[𝓝[>] 0] fun _ => c :=
    hpos.mono fun t ht => inv_smul_smul₀ (pow_ne_zero l ht.ne') c
  exact tendsto_nhds_unique tendsto_const_nhds (hf.congr' hconst)

end ThermalCrystals.Ground
