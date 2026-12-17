import ThermalCrystals.Ground.CrossRadiusDerivative
import ThermalCrystals.Ground.SlotChartEquation

/-!
# Existence of the radial derivative of the cross-radius moments

The chart equation `Δ F = 2 · stressColumn` on a chart ball gives, for every member `j` and every
radius `t` with `t * r₂ < ρc` (`ρc` the supercell chart radius), a derivative of
`t ↦ crossRadiusU j a t`.
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary SlotHarmonic

variable {Λ : Lattice}

theorem crossRadiusU_exists_deriv {M : NeutralMotif Λ} (G : GroundSequence M) (c : Phys) {m : ℕ}
    {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hprof : CrossRadiusProfile m η r₁ r₂) :
    ∃ ρc > (0 : ℝ), ∀ (j : ℕ) (a : Fin (2 * m + 1)) (t : ℝ), 0 < t → t * r₂ < ρc →
      ∃ D, HasDerivAt (fun t => G.crossRadiusU c m η j a t) D t := by
  obtain ⟨ρc, hρc, hchart⟩ := supercell_chart_radius Λ
  refine ⟨ρc, hρc, fun j a t ht htr => ?_⟩
  obtain ⟨b, hb⟩ := hchart (G.size j) (G.size_pos j) c
  refine ⟨_, G.crossRadiusU_hasDerivAt_of_local c (R := ρc) j a hprof.smooth hprof.support
    hprof.inner_pos
    (fun x => (2 : ℂ) • (Λ.supercell (G.size j) (G.size_pos j)).lift
      (G.ensemble j).stressColumn (c + x))
    ((G.ensemble j).chartColumn_locallyIntegrable c) ?_ ht htr⟩
  intro Φ hΦ hΦc hΦs
  have hφ : IsTest (fun x => (Φ x : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hΦ, hΦc.comp_left Complex.ofReal_zero⟩
  have hsupp : tsupport (fun x => (Φ x : ℂ)) ⊆ ball 0 ρc := by
    refine (tsupport_comp_subset Complex.ofReal_zero Φ).trans hΦs
  obtain ⟨-, hweak⟩ := chart_weak_equation (G.ensemble j) c ρc b hb (fun x => (Φ x : ℂ)) hφ hsupp
  have hlap : ∀ x, Δ (fun y => (Φ y : ℂ)) x = ((Δ Φ x : ℝ) : ℂ) := fun x => by
    have h2 : ContDiffAt ℝ 2 Φ x := hΦ.contDiffAt.of_le (by simp)
    exact h2.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  have e1 : (∫ x, Δ Φ x • (G.ensemble j).chartColumn c x) =
      ∫ x, Δ (fun y => (Φ y : ℂ)) x • (G.ensemble j).chartColumn c x := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hlap, Complex.coe_smul]
    rfl
  rw [e1, hweak, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.coe_smul]
  exact (smul_comm (2 : ℂ) (Φ x) ((Λ.supercell (G.size j) (G.size_pos j)).lift
    (G.ensemble j).stressColumn (c + x)))

end ThermalCrystals.Ground
