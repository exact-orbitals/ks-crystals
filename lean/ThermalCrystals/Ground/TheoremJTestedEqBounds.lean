import ThermalCrystals.Ground.TwoHoleRegularMultiplier
import ThermalCrystals.Ground.TheoremJInstancePotential
import ThermalCrystals.Ground.EmptyShellGreen

/-! # Bounds on the two-tag potential increments on a small chart ball

On a closed chart ball inside the smooth range of the compact-exterior multiplier, the
regular potential increment is bounded uniformly over the two-hole exterior. So are the
first-tag increment `B(x, y) = A(x, y) - A(0, y)`, the selected pair at `(0, y)` and the
second-tag increment `u_R(y)`. The bounds may depend on the volume and on the Green
representative; the tested equation needs no uniformity in `l`. -/

noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private greenProjection_add greenProjection_zero green_ball_offPole greenProjection_openQuotient
  from ThermalCrystals.GreenLocalRepresentative

/-- **Uniform bound of the increment.** On every closed chart ball inside the smooth range,
the regular potential increment is bounded over the two-hole exterior. -/
theorem exists_twoHole_increment_bound {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c ≠ R) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∃ a : ℝ, 0 < a ∧ ∃ L₀ : ℕ,
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) {ρ : ℝ}, ρ < a →
        ∃ Bd : ℝ, ∀ z ∈ closedBall (0 : Phys × Phys) ρ,
          ∀ q ∈ twoHoleExteriorSet n (greenProjection (Λ.supercell l hl) c)
              (greenProjection (Λ.supercell l hl) R) (δ / (l : ℝ)),
            |E.twoHolePotentialIncrement hN g (greenProjection (Λ.supercell l hl) c)
              (greenProjection (Λ.supercell l hl) R) z q| ≤ Bd := by
  obtain ⟨δ₀, hδ₀, H⟩ := exists_twoHole_compact_multiplier M hne
  refine ⟨δ₀, hδ₀, fun δ hδ hle => ?_⟩
  obtain ⟨a, ha, L₀, H⟩ := H δ hδ hle
  refine ⟨a, ha, L₀, fun l hl hL E n hN g ρ hρ => ?_⟩
  obtain ⟨F, hF, hFeq, -⟩ := H l hl hL E hN g
  have hsub : closedBall (0 : Phys × Phys) ρ ⊆ ball 0 a := closedBall_subset_ball hρ
  have hcont : ContinuousOn F (closedBall 0 ρ) := hF.continuousOn.mono hsub
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : Phys × Phys) ρ).image_of_continuousOn
    hcont).isBounded.exists_norm_le
  refine ⟨K, fun z hz q hq => ?_⟩
  rw [← hFeq z (hsub hz) ⟨q, hq⟩, ← Real.norm_eq_abs]
  exact (ContinuousMap.norm_coe_le_norm (F z) ⟨q, hq⟩).trans (hK _ ⟨z, hz, rfl⟩)

/-- Membership in the hole support is membership of the spectators in the exterior set. -/
theorem mem_twoHoleExteriorSet_of_mem_twoHoleSupport {n : ℕ} {c R : Cell} {δ : ℝ}
    {p : ColumnIndex' n} (hp : p ∈ twoHoleSupport c R δ n) :
    p.2.2.2 ∈ twoHoleExteriorSet n c R δ := hp

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The first-tag increment is the difference of two regular increments. -/
theorem twoHoleFirstTagIncrement_eq (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R x y : Phys)
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleFirstTagIncrement hN g c R x y q =
      E.twoHolePotentialIncrement (by omega) g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (x, y) q -
        E.twoHolePotentialIncrement (by omega) g (cellPoint (Λ.supercell l hl) c)
          (cellPoint (Λ.supercell l hl) R) (0, y) q := rfl

/-- The second-tag increment is the increment at `(0, y)` minus the selected pair. -/
theorem twoHoleOneTagIncrement_eq_increment {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Cell) (y : Phys)
    (q : SectorConfig n) :
    twoHoleOneTagIncrement M l hl g R y q =
      E.twoHolePotentialIncrement hN g c R (0, y) q - twoHoleSelectedPairIncrement g c R 0 y := by
  rw [E.twoHolePotentialIncrement_split hN g c R (0, y) q]
  simp only [twoHoleOneTagIncrement_zero]
  ring

end GroundCell

/-- **The selected pair is bounded on a small chart ball.** For `ρ < ‖R - c‖` and a volume large
enough that `‖R - c‖ + ρ` is below the injectivity radius, the distinguished pair at `(0, y)`
is a continuous function of `y` on the closed ball, hence bounded. -/
theorem exists_selectedPair_bound (Λ : Lattice) {c R : Phys} {ρ : ℝ} (hρ : ρ < ‖R - c‖) :
    ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ {G : Cell → ℝ}
      (g : GreenLocalRepresentative (Λ.supercell l hl) G),
      ∃ Bd : ℝ, ∀ y ∈ closedBall (0 : Phys) ρ,
        |twoHoleSelectedPairIncrement g (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) 0 y| ≤ Bd := by
  obtain ⟨L₀, hL₀⟩ := exists_supercell_injectivity_gt Λ (‖R - c‖ + ρ)
  refine ⟨L₀, fun l hl hL G g => ?_⟩
  let S := Λ.supercell l hl
  have harg (y : Phys) : (greenProjection S R + greenProjection S y) -
      (greenProjection S c + greenProjection S 0) = greenProjection S (R - c + y) := by
    rw [greenProjection_add S (R - c) y, greenProjection_sub S R c, greenProjection_zero]
    abel
  have hne (y : Phys) (hy : y ∈ closedBall (0 : Phys) ρ) : greenProjection S (R - c + y) ≠ 0 := by
    have hy' : ‖y‖ ≤ ρ := by simpa using hy
    have hball : R - c + y ∈ ball (0 : Phys) (greenInjectivityRadius S) := by
      rw [mem_ball_zero_iff]
      exact (norm_add_le _ _).trans_lt (by linarith [hL₀ l hl hL])
    have hz : R - c + y ≠ 0 := by
      intro h0
      have : ‖R - c‖ = ‖y‖ := by
        rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
      linarith
    exact green_ball_offPole S hball hz
  have hcont : ContinuousOn (fun y => g.value (greenProjection S (R - c + y)))
      (closedBall (0 : Phys) ρ) :=
    g.continuous.comp ((greenProjection_openQuotient S).continuous.comp
      (continuous_const.add continuous_id)).continuousOn fun y hy => hne y hy
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : Phys) ρ).image_of_continuousOn
    hcont).isBounded.exists_norm_le
  refine ⟨K + |g.value (greenProjection S (R - c + 0))|, fun y hy => ?_⟩
  have e (y : Phys) : twoHoleSelectedPairIncrement g (greenProjection S c) (greenProjection S R) 0 y =
      g.value (greenProjection S (R - c + y)) - g.value (greenProjection S (R - c + 0)) := by
    unfold twoHoleSelectedPairIncrement
    rw [harg y, add_zero, greenProjection_sub]
  rw [e]
  have h1 := hK _ ⟨y, hy, rfl⟩
  rw [Real.norm_eq_abs] at h1
  exact (abs_sub _ _).trans (by linarith)

end ThermalCrystals.Ground
