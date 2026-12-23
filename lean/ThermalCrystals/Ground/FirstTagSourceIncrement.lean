module

public import ThermalCrystals.Ground.FirstTagSourceMultiplier
public import ThermalCrystals.Ground.TwoHolePotentialIncrement
public import ThermalCrystals.Ground.TwoHoleOrbitalGeometry
public import ThermalCrystals.Ground.TwoHoleLiftForms

/-!
# The increment of the potential when the first tag moves

When the first tag moves from `X` to `X + θ` its potential changes by `u(x; q) = ∑ᵢ (G(qᵢ − X − θ)
− G(qᵢ − X))` from the spectators, by the terms of the nuclei, which do not depend on the
spectators, and by the interaction with the second tag. If the spectators are at reduced distance
at least `2δ'` from `X`, the first term is bounded and uniformly continuous for displacements of
reduced size at most `δ'`. With a cutoff to such configurations the increment is therefore a
bounded function of the spectators.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open Interacting Transport

/-- The change of the potential of the spectators when the first tag moves from `X` to `X + θ`. -/
def tagSpectatorPotential (G : Cell → ℝ) (X θ : Cell) {n : ℕ} (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, (G ((q i).1 - (X + θ)) - G ((q i).1 - X))

/-- Two configurations of the spectators change the increment by the difference of their
potentials. -/
theorem twoHoleOneTagIncrement_sub {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (X : Cell) (x : Phys)
    {n : ℕ} (q q₀ : Fin n → Cell × Fin 2) :
    twoHoleOneTagIncrement M l hl g X x q - twoHoleOneTagIncrement M l hl g X x q₀ =
      tagSpectatorPotential g.value X (greenProjection (Λ.supercell l hl) x) q -
        tagSpectatorPotential g.value X (greenProjection (Λ.supercell l hl) x) q₀ := by
  simp only [twoHoleOneTagIncrement, twoHoleTaggedPotential, tagSpectatorPotential, Finset.sum_sub_distrib]
  ring

theorem measurable_tagSpectatorPotential {G : Cell → ℝ} (hG : Measurable G) (X θ : Cell) (n : ℕ) :
    Measurable fun p : TwoColumnIndex n => tagSpectatorPotential G X θ p.2.2.2 := by
  unfold tagSpectatorPotential
  refine Finset.measurable_sum _ fun i _ => ?_
  have hq : Measurable fun p : TwoColumnIndex n => (p.2.2.2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (hG.comp (hq.sub measurable_const)).sub (hG.comp (hq.sub measurable_const))

section Bounds

variable {G : Cell → ℝ} {δ' : ℝ}

private theorem mem_far {X θ : Cell} {q : Cell} (hq : 2 * δ' ≤ dist X q) (hθ : ‖θ‖ ≤ δ') :
    δ' ≤ ‖q - (X + θ)‖ := by
  have h1 : ‖q - X‖ = dist X q := by rw [dist_comm, dist_eq_norm]
  have h2 : ‖q - X‖ ≤ ‖q - (X + θ)‖ + ‖θ‖ := by
    have := norm_add_le (q - (X + θ)) θ
    rwa [show q - (X + θ) + θ = q - X by abel] at this
  linarith

/-- Bound and uniform continuity of the Green function away from the pole. -/
theorem green_far_bound (hc : ContinuousOn G ({0}ᶜ : Set Cell)) (hδ : 0 < δ') :
    ∃ Mg : ℝ, 0 ≤ Mg ∧ (∀ θ : Cell, δ' ≤ ‖θ‖ → |G θ| ≤ Mg) ∧
      ∀ ε > 0, ∃ η > 0, ∀ a b : Cell, δ' ≤ ‖a‖ → δ' ≤ ‖b‖ → dist a b < η → |G a - G b| < ε := by
  let K : Set Cell := {θ | δ' ≤ ‖θ‖}
  have hK : IsCompact K := (isClosed_le continuous_const continuous_norm).isCompact
  have hsub : K ⊆ ({0}ᶜ : Set Cell) := fun θ hθ h0 => by
    have : δ' ≤ ‖θ‖ := hθ
    rw [show θ = 0 from h0, norm_zero] at this
    linarith
  have hcK := hc.mono hsub
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hcK
  have hu := hK.uniformContinuousOn_of_continuous hcK
  rw [Metric.uniformContinuousOn_iff] at hu
  refine ⟨max Mg 0, le_max_right _ _, fun θ hθ => ?_, fun ε hε => ?_⟩
  · have := hMg θ hθ
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · obtain ⟨η, hη, h⟩ := hu ε hε
    exact ⟨η, hη, fun a b ha hb hab => by
      have := h a ha b hb hab
      rwa [Real.dist_eq] at this⟩

/-- The potential of the spectators changes by at most a constant times their number. -/
theorem tagSpectatorPotential_bound {Mg : ℝ} (hMg : ∀ θ : Cell, δ' ≤ ‖θ‖ → |G θ| ≤ Mg) {X θ : Cell} {n : ℕ}
    {q : Fin n → Cell × Fin 2} (hq : ∀ i, 2 * δ' ≤ dist X (q i).1) (hθ : ‖θ‖ ≤ δ') :
    |tagSpectatorPotential G X θ q| ≤ n * (2 * Mg) := by
  have hδ : 0 ≤ δ' := (norm_nonneg θ).trans hθ
  unfold tagSpectatorPotential
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h0 : ‖(0 : Cell)‖ ≤ δ' := by rw [norm_zero]; exact hδ
  calc ∑ i, |G ((q i).1 - (X + θ)) - G ((q i).1 - X)|
      ≤ ∑ _i : Fin n, 2 * Mg := Finset.sum_le_sum fun i _ => by
        have h1 := hMg _ (mem_far (hq i) hθ)
        have h2 := hMg _ (by simpa using mem_far (hq i) h0)
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = n * (2 * Mg) := by simp

/-- The change of the potential of the spectators is uniformly continuous in the displacement. -/
theorem tagSpectatorPotential_uniform {ε η : ℝ}
    (hu : ∀ a b : Cell, δ' ≤ ‖a‖ → δ' ≤ ‖b‖ → dist a b < η → |G a - G b| < ε)
    {X θ θ' : Cell} {n : ℕ} {q : Fin n → Cell × Fin 2} (hq : ∀ i, 2 * δ' ≤ dist X (q i).1)
    (hθ : ‖θ‖ ≤ δ') (hθ' : ‖θ'‖ ≤ δ') (hd : dist θ θ' < η) :
    |tagSpectatorPotential G X θ q - tagSpectatorPotential G X θ' q| ≤ n * ε := by
  unfold tagSpectatorPotential
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |G ((q i).1 - (X + θ)) - G ((q i).1 - X) - (G ((q i).1 - (X + θ')) - G ((q i).1 - X))|
      ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ => by
        have e : G ((q i).1 - (X + θ)) - G ((q i).1 - X) - (G ((q i).1 - (X + θ')) - G ((q i).1 - X))
            = G ((q i).1 - (X + θ)) - G ((q i).1 - (X + θ')) := by ring
        rw [e]
        refine (hu _ _ (mem_far (hq i) hθ) (mem_far (hq i) hθ') ?_).le
        rw [dist_eq_norm, show (q i).1 - (X + θ) - ((q i).1 - (X + θ')) = θ' - θ by abel,
          ← dist_eq_norm, dist_comm]
        exact hd
    _ = n * ε := by simp

end Bounds

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- The increment when the first tag moves is `B(x, y; q) = u(x; q) + P(x, y) − P(0, y)`, with `P`
the interaction of the two tags. -/
theorem twoHoleFirstTagIncrement_eq_bSource (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R x y : Phys)
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleFirstTagIncrement hN g c R x y q =
      twoHoleOneTagIncrement M l hl g (reducePosition (Λ.supercell l hl) c) x q +
        (twoHoleSelectedPairIncrement g (reducePosition (Λ.supercell l hl) c)
            (reducePosition (Λ.supercell l hl) R) x y -
          twoHoleSelectedPairIncrement g (reducePosition (Λ.supercell l hl) c)
            (reducePosition (Λ.supercell l hl) R) 0 y) := by
  unfold twoHoleFirstTagIncrement
  simp only
  rw [twoHolePotentialIncrement_split, twoHolePotentialIncrement_split,
    twoHoleOneTagIncrement_zero]
  ring

/-- The increment when the first tag moves, cut off near the centres. -/
def firstTagSymbol (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ_ext : ℝ)
    (x y : Phys) : TwoColumnIndex (M.q * l ^ 3 - 2) → ℝ :=
  (twoHoleSupport (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
    (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)).indicator
      fun idx => E.twoHoleFirstTagIncrement hN g c R x y idx.2.2.2

/-- The part of the increment that does not depend on the spectators, relative to the
configuration `q₀`. -/
def firstTagConst (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2)) (x y : Phys) : ℝ :=
  let S := Λ.supercell l hl
  twoHoleOneTagIncrement M l hl g (reducePosition S c) x q₀ -
    tagSpectatorPotential g.value (reducePosition S c) (greenProjection S x) q₀ +
    (twoHoleSelectedPairIncrement g (reducePosition S c) (reducePosition S R) x y -
      twoHoleSelectedPairIncrement g (reducePosition S c) (reducePosition S R) 0 y)

theorem twoHoleFirstTagIncrement_eq_const (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R x y : Phys)
    (q₀ q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleFirstTagIncrement hN g c R x y q = E.firstTagConst g c R q₀ x y +
      tagSpectatorPotential g.value (reducePosition (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) x) q := by
  rw [twoHoleFirstTagIncrement_eq_bSource, firstTagConst]
  have := twoHoleOneTagIncrement_sub M l hl g (reducePosition (Λ.supercell l hl) c) x q q₀
  linarith

theorem firstTagSymbol_eq_const (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ_ext : ℝ)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2)) (x y : Phys) :
    E.firstTagSymbol hN g c R δ_ext x y =
      (twoHoleSupport (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
        (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)).indicator fun idx =>
          E.firstTagConst g c R q₀ x y + tagSpectatorPotential g.value
            (reducePosition (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) x) idx.2.2.2 := by
  unfold firstTagSymbol
  congr 1
  funext idx
  exact E.twoHoleFirstTagIncrement_eq_const hN g c R x y q₀ idx.2.2.2

/-- The cut increment is a bounded measurable function. -/
theorem firstTagSymbol_bdd (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {δ_ext : ℝ}
    (hδ : 0 < δ_ext) (q₀ : SectorConfig (M.q * l ^ 3 - 2)) {x : Phys}
    (hx : ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ_ext / (l : ℝ)) (y : Phys) :
    BddSymbol (E.firstTagSymbol hN g c R δ_ext x y) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hδ' : 0 < δ_ext / (l : ℝ) := div_pos hδ hl0
  obtain ⟨Mg, hMg0, hMg, -⟩ := green_far_bound g.continuous hδ'
  have hgm : Measurable g.value := measurable_of_continuousOn_compl_singleton 0 g.continuous
  rw [E.firstTagSymbol_eq_const hN g c R δ_ext q₀ x y]
  refine ⟨(measurable_const.add (measurable_tagSpectatorPotential hgm _ _ _)).indicator
    (measurableSet_twoHoleSupport _ _ _ _), |E.firstTagConst g c R q₀ x y| +
      (M.q * l ^ 3 - 2 : ℕ) * (2 * Mg), fun p => ?_⟩
  by_cases hp : p ∈ twoHoleSupport (reducePosition (Λ.supercell l hl) c)
      (reducePosition (Λ.supercell l hl) R) (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)
  · rw [indicator_of_mem hp]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (tagSpectatorPotential_bound hMg (fun i => (hp i).1) hx))
  · rw [indicator_of_notMem hp, abs_zero]
    positivity

end GroundCell

end ThermalCrystals.Ground
