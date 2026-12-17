import ThermalCrystals.Ground.ColdWeightedHessian
import ThermalCrystals.SharedWardPairLocalBridge

/-! # Extensive pair-local Hessian bound for a ground mixture -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard RadialCountGate

/-- The ground-weighted sum of the ordered pair-local tagged H² densities
is extensive at every fixed positive chart radius. -/
def GroundPairLocalHessian {Λ : Lattice} (M : NeutralMotif Λ) : Prop :=
  ∀ ρ > (0:ℝ), ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl),
    ∑' n, ENNReal.ofReal (Γ.weight n) * pairLocalH2 (Λ.supercell l hl) ρ (Γ.cell.ψ n) ≤
      ENNReal.ofReal (K * (l:ℝ)^3)

/-- Each primitive translate pays for its nearby partners using a single
factor of the local count. There are exactly l³ translates. -/
theorem groundPairLocalHessian_of_weighted {Λ : Lattice} {M : NeutralMotif Λ} {m : ℕ}
    (hm : 1 ≤ m) (H : GroundWeightedTaggedHessian M m) : GroundPairLocalHessian M := by
  intro ρ hρ
  obtain ⟨D, D0, hD⟩ := exists_cover_radius Λ
  have ha : 0 < D + 1 := by linarith
  have hR0 : 0 < (D + ρ)/2 + 1 := by linarith
  obtain ⟨Hc, hH⟩ := H (D + 1) ((D + ρ)/2 + 1) ha hR0
  refine ⟨max Hc 0, ?_⟩
  filter_upwards [hH, eventually_fit Λ (show 0 < 2*(D+1) by positivity)] with l hHl hfit hl Γ
  let S := Λ.supercell l hl
  let yk : (Fin 3 → Fin l) → Phys := fun k => fromCoord Λ (fun i => ((k i : ℕ) : ℝ))
  let W : (Fin 3 → Fin l) → ℕ → ℝ := fun k n => weightedTagH2 S
    (physicalCountProfile S (yk k) ha).val (countWindow S (yk k) ((D + ρ)/2 + 1)) m (Γ.cell.ψ n)
  have step (n : ℕ) : pairLocalH2 S ρ (Γ.cell.ψ n) ≤ ∑ k, ENNReal.ofReal (W k n) :=
    pairLocalH2_le_cover S yk ha (by linarith) (by linarith) (hfit hl) (cover_point Λ hD hl) hm (Γ.cell.ψ n)
  have W0 (k : Fin 3 → Fin l) (n : ℕ) : 0 ≤ W k n := by
    have fit := hfit hl
    refine Finset.sum_nonneg fun t _ => integral_nonneg fun q => ?_
    have θ0 := (countProfile_le_window S (yk k) ha fit (q t).1).1.1
    have n0 := taggedCount_nonneg'' (countWindow S (yk k) ((D + ρ)/2 + 1)) q
    exact mul_nonneg (mul_nonneg θ0 (pow_nonneg (by linarith) _))
      (by have := tagH2Density_nonneg S (Γ.cell.ψ n) t q; unfold tagH2Density at this; exact this)
  have g0 (n : ℕ) : 0 ≤ Γ.weight n := Γ.weight_nonneg n
  calc ∑' n, ENNReal.ofReal (Γ.weight n) * pairLocalH2 S ρ (Γ.cell.ψ n)
      ≤ ∑' n, ENNReal.ofReal (Γ.weight n) * ∑ k, ENNReal.ofReal (W k n) :=
        tsum_le_tsum fun n => mul_le_mul_right (step n) _
    _ = ∑ k, ∑' n, ENNReal.ofReal (Γ.weight n * W k n) := by
        simp_rw [Finset.mul_sum, ← ENNReal.ofReal_mul (g0 _)]
        exact Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable
    _ ≤ ∑ _k : Fin 3 → Fin l, ENNReal.ofReal (max Hc 0) :=
        Finset.sum_le_sum fun k _ => ENNReal.tsum_le_of_sum_range_le fun J => by
          rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (g0 n) (W0 k n)]
          exact ENNReal.ofReal_le_ofReal ((hHl hl Γ (yk k) J).trans (le_max_left _ _))
    _ = ENNReal.ofReal (max Hc 0 * (l:ℝ)^3) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (le_max_right _ _)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        norm_num

end ThermalCrystals.Ground
