import ThermalCrystals.Ground.TheoremJBSourceLift
import ThermalCrystals.Ground.TheoremJBSourceSplit
import ThermalCrystals.Ground.TheoremJBSourcePhysPair
import ThermalCrystals.Ground.TheoremJTestedEqPointwise

/-!
# Theorem J (R-inst-B): the symbol data of one volume

For one ground cell, a test `Θ` supported (almost everywhere) on a set of configurations `good`
inside the two-hole support at scale `δ/l`, the one-tag increments `u_q = u_c(·; q)` of (C6-mult)
(`C^{N+1}` on a ball with bounded `(N+1)`-st derivative and Taylor coefficients `C_m γ_{jι}(q)` on
`good`), and the pair parts `P_y = pairTaylorFn L (R − c + y)` with the bounds of
`pairData_of_bounds`:

* `GroundCell.firstTagSymbol_sphere`: on a sphere of the chart the cut first-tag symbols are bounded
  symbols and their multipliers depend continuously on the direction;
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace Nat
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **The cut first-tag symbols on a sphere of the chart.** -/
theorem firstTagSymbol_sphere (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {a : ℝ}
    (hsep : ChartSeparated M c a) {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) (y : Phys)
    (hU : ∀ x ∈ sphere (0 : Phys) r, ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)) ∧
      ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ / 2 / (l : ℝ) ∧
      cellPoint (Λ.supercell l hl) (R - c + y - x) ≠ 0)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1) :
    (∀ ω : sphere (0 : Phys) 1, BddSymbol (E.firstTagSymbol hN g c R δ (r • (ω : Phys)) y)) ∧
    Continuous fun ω : sphere (0 : Phys) 1 =>
      spectatorMul' (Λ.supercell l hl) (M.q * l ^ 3 - 2)
        (E.firstTagSymbol hN g c R δ (r • (ω : Phys)) y) := by
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hδl : 0 < δ / (l : ℝ) := div_pos hδ hl0
  have hx0 : ∀ x ∈ sphere (0 : Phys) r, x ≠ 0 := fun x hx h => by
    rw [h, mem_sphere, dist_self] at hx; exact hr.ne' hx.symm
  have hmem : ∀ ω : sphere (0 : Phys) 1, r • (ω : Phys) ∈ sphere (0 : Phys) r := fun ω => by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    have : ‖(ω : Phys)‖ = 1 := by simp
    rw [this, mul_one]
  have hθ : ∀ x ∈ sphere (0 : Phys) r, ‖greenProjection S x‖ ≤ δ / (l : ℝ) := fun x hx =>
    (hU x hx).2.2.1.trans (by
      have e : δ / 2 / (l : ℝ) = (δ / l) / 2 := by ring
      rw [e]; linarith)
  have hq' : ∀ x ∈ sphere (0 : Phys) r, ∀ i, (q₀ i).1 - cellPoint S (c + x) ≠ 0 := by
    intro x hx i h
    have hd := hq₀ i
    rw [sub_eq_zero, cellPoint_add_phys] at h
    rw [h, dist_eq_norm, sub_add_cancel_left, norm_neg] at hd
    have := hθ x hx
    change 2 * (δ / (l : ℝ)) ≤ ‖greenProjection S x‖ at hd
    linarith
  have hpair : ∀ x ∈ sphere (0 : Phys) r,
      (cellPoint S R + greenProjection S y) - (cellPoint S c + greenProjection S x) ≠ 0 := by
    intro x hx h
    apply (hU x hx).2.2.2
    rw [cellPoint_sub_phys, cellPoint_add_phys, cellPoint_sub_phys]
    rw [← h]
    change cellPoint S R - cellPoint S c + cellPoint S y - cellPoint S x =
      cellPoint S R + cellPoint S y - (cellPoint S c + cellPoint S x)
    abel
  have hUa : ∀ x ∈ sphere (0 : Phys) r, x ≠ 0 ∧ ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius S) := fun x hx =>
    ⟨hx0 x hx, (hU x hx).1, (hU x hx).2.1⟩
  refine ⟨fun ω => E.firstTagSymbol_bdd hN g c R hδ q₀ (hθ _ (hmem ω)) y, ?_⟩
  have hon := E.continuousOn_twoHoleBMultiplier_set hN g c R hδ q₀ hq₀ hθ y
    (continuousOn_oneTagIncrement M l hl g hsep q₀ hUa hq')
    (continuousOn_selectedPair g (cellPoint S c) (cellPoint S R) y hpair)
  exact hon.comp_continuous ((continuous_const_smul r).comp continuous_subtype_val) hmem

end GroundCell

end ThermalCrystals.Ground
