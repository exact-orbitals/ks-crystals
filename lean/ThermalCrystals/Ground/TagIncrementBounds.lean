module

public import ThermalCrystals.Ground.TagIncrementNuclear
public import ThermalCrystals.Ground.TagIncrementSpectator
public import ThermalCrystals.Ground.TagIncrementMeanValue
public import ThermalCrystals.Ground.GreenDerivativeBound

/-! # Derivative bounds of the one-tag increment on a fixed ball

The one-tag increment at centre `c` is its spectator part minus its nuclear part, up to a
constant (`twoHoleOneTagIncrement_eq_parts`). On a fixed ball around the centre:

* the nuclear part is smooth with all derivatives bounded uniformly in the cell size
  (`oneTagNuclearPart_bounds`: the supercell nuclear potential is the primitive one);
* the spectator part is smooth and its derivative of order `K ≥ 5` is bounded by the count kernels at
  the centre (`oneTagSpectatorPart_bounds`), by the bounds of the Green function
  (`greenDeriv_bounded`).

With bounds `b` on the lower derivatives at the centre, the mean value induction
(`norm_iteratedFDeriv_le_of_top`) bounds every derivative of order at most `K` on the ball. -/

@[expose] public noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open Interacting

/-- **Derivative bounds of the one-tag increment.** There is a radius `a > 0`
(the nuclear clearance of `c`) such that for `K ≥ 5`, `0 < ε`, and `r < a` with `r ≤ ε`, `r ≤ 1`
and `‖toCoordCLM Λ‖ r ≤ 1/4`, there are constants `C, B` with the following property. For every
cell, Green representative and spectator configuration whose spectators keep torus distance `2ε`
from the centre, and every bound `b` on the derivatives of order `< K` at the centre, the
increment is smooth on `ball 0 r` and all its derivatives of order `≤ K` are at most
`K b + C ∑ᵢ countKernel + B` there. -/
theorem oneTag_iteratedFDeriv_bounds {Λ : Lattice}
    (M : NeutralMotif Λ) (c : Phys) :
    ∃ a > (0:ℝ), ∀ {K : ℕ}, 5 ≤ K → ∀ {ε r : ℝ}, 0 < ε → r < a → r ≤ ε → r ≤ 1 →
      ‖toCoordCLM Λ‖ * r ≤ 1 / 4 →
      ∃ C ≥ (0:ℝ), ∃ B ≥ (0:ℝ), ∀ (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ},
        IsPeriodicGreen (Λ.supercell l hl) G →
        ∀ (g : GreenLocalRepresentative (Λ.supercell l hl) G) {n : ℕ} (q : SectorConfig n),
        (∀ i, TorusDistGe (Λ.supercell l hl) (2 * ε)
          ((q i).1 - greenProjection (Λ.supercell l hl) c)) →
        ∀ {b : ℝ}, 0 ≤ b →
        (∀ k < K, ‖iteratedFDeriv ℝ k
          (fun x => twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q) 0‖
            ≤ b) →
        ContDiffOn ℝ ∞
          (fun x => twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q)
          (ball 0 r) ∧
        ∀ k ≤ K, ∀ x ∈ ball (0:Phys) r, ‖iteratedFDeriv ℝ k
          (fun x => twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q) x‖
            ≤ K * b + (C * ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1
              + B) := by
  obtain ⟨a, ha, smoothN, boundN⟩ := oneTagNuclearPart_bounds M c
  refine ⟨a, ha, ?_⟩
  intro K hK ε r hε hra hrε hr1 hrT
  obtain ⟨C, hC, spec⟩ := oneTagSpectatorPart_bounds Λ hK hε
  obtain ⟨B, hB, bN⟩ := boundN K hra
  refine ⟨C, hC, B, hB, ?_⟩
  intro l hl G hG g n q far b hb0 hb
  obtain ⟨sA, dA⟩ := spec l hl hG g c q hrε hrT far
  have sN : ContDiffOn ℝ ∞ (oneTagNuclearPart M l hl g c) (ball 0 r) :=
    (smoothN l hl hG g).mono (ball_subset_ball hra.le)
  set κ := (∑ i, g.value ((q i).1 - greenProjection (Λ.supercell l hl) c)) -
    oneTagNuclearPart M l hl g c 0 with hκ
  have eq : (fun x => twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q) =
      fun x => oneTagSpectatorPart g c q x - oneTagNuclearPart M l hl g c x - κ := by
    funext x
    rw [twoHoleOneTagIncrement_eq_parts]
    rfl
  have smooth : ContDiffOn ℝ ∞
      (fun x => twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q)
      (ball 0 r) := by
    rw [eq]
    exact (sA.sub sN).sub contDiffOn_const
  refine ⟨smooth, ?_⟩
  have top : ∀ x ∈ ball (0:Phys) r, ‖iteratedFDeriv ℝ K
      (fun x => twoHoleOneTagIncrement M l hl g (greenProjection (Λ.supercell l hl) c) x q) x‖ ≤
        C * ∑ i, twoHoleCountKernel l (greenProjection (Λ.supercell l hl) c) (q i).1 + B := by
    intro x hx
    have nx : ball (0:Phys) r ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    have hA : ContDiffAt ℝ K (oneTagSpectatorPart g c q) x :=
      (sA.contDiffAt nx).of_le (by exact_mod_cast le_top)
    have hN : ContDiffAt ℝ K (oneTagNuclearPart M l hl g c) x :=
      (sN.contDiffAt nx).of_le (by exact_mod_cast le_top)
    have hK0 : K ≠ 0 := by omega
    rw [eq]
    rw [fun_iteratedFDeriv_sub_apply (hA.sub hN) contDiffAt_const,
      fun_iteratedFDeriv_sub_apply hA hN, iteratedFDeriv_const_of_ne hK0, Pi.zero_apply, sub_zero]
    calc _ ≤ ‖iteratedFDeriv ℝ K (oneTagSpectatorPart g c q) x‖ +
          ‖iteratedFDeriv ℝ K (oneTagNuclearPart M l hl g c) x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (dA x hx) (bN l hl hG g x hx)
  exact norm_iteratedFDeriv_le_of_top hr1 (smooth.of_le (by exact_mod_cast le_top)) hb0 hb top

end ThermalCrystals.Ground
