import ThermalCrystals.Ground.DyadicAssemblyShells
import ThermalCrystals.Ground.G1RungTwoPhysicalRowsStatements

/-! # Open T2 shells covering every positive radius in the original chart -/

noncomputable section
open Set Metric

namespace ThermalCrystals.Ground

/-- Pick one legal T2 scale for the whole projecting sphere. Rooting the
sequence at R/2 includes R/4 < u < R without asking 2B (`twoHole_conormal_tail_2B_statement`) for a shell of
scale R. At dyadic endpoints use the next smaller shell. -/
theorem g2_top_shell_selector {R u : ℝ} (hu : 0 < u) (huR : u < R) :
    ∃ m : ℕ,
      let t := dyadicShellRadius (R/2) m
      0 < t ∧ t ≤ R/2 ∧ t/2 < u ∧ u < 2*t ∧
        ∀ θ : sphere (0 : Phys) 1, u • (θ : Phys) ∈ g1RungTwoAnnulus t := by
  have hR : 0 < R/2 := half_pos (hu.trans huR)
  have hsel : ∃ m, dyadicShellRadius (R/2) m / 2 < u ∧ u < 2 * dyadicShellRadius (R/2) m := by
    by_cases ho : R/4 < u
    · refine ⟨0, ?_⟩
      simp only [dyadicShellRadius, pow_zero, mul_one]
      constructor <;> linarith
    obtain ⟨x,hx⟩ := exists_norm_eq Phys hu.le
    have hx0 := norm_pos_iff.mp (show 0 < ‖x‖ by rw [hx]; exact hu)
    have hxR : ‖x‖ ≤ R/2 := by rw [hx]; linarith
    obtain ⟨m,hm⟩ := mem_iUnion.mp (mem_iUnion_dyadicShell hx0 hxR)
    let t := dyadicShellRadius (R/2) m
    have ht : 0 < t := dyadicShellRadius_pos hR m
    have hlo : t/2 ≤ u := by simpa only [dyadicShellRadius_succ, hx, t] using hm.1
    have hhi : u ≤ t := by simpa only [hx, t] using hm.2
    by_cases h : t/2 < u
    · exact ⟨m, h, show u < 2*t by linarith only [hhi, ht]⟩
    refine ⟨m+1, ?_⟩
    rw [dyadicShellRadius_succ]
    change (t/2)/2 < u ∧ u < 2*(t/2)
    constructor <;> linarith only [hlo, h, ht]
  obtain ⟨m, hlo, hhi⟩ := hsel
  refine ⟨m, dyadicShellRadius_pos hR m, ?_, hlo, hhi, ?_⟩
  · change R/2 * (1/2 : ℝ)^m ≤ R/2
    exact mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  · intro θ
    have hθ : ‖(θ : Phys)‖ = 1 := by simp
    simp only [g1RungTwoAnnulus, mem_setOf_eq, norm_smul, Real.norm_of_nonneg hu.le, hθ, mul_one]
    exact ⟨hlo,hhi⟩

end ThermalCrystals.Ground
