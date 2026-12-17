import ThermalCrystals.Ground.TheoremJBSourceMultiplier
import ThermalCrystals.Ground.TwoHolePotentialIncrement
import ThermalCrystals.Ground.TwoHolePacketGeometry
import ThermalCrystals.Ground.TwoHoleLiftStatements

/-!
# Theorem J (R-inst-B): structure of the first-tag increment

* `tagSpec G X θ q = Σᵢ (G(qᵢ − X − θ) − G(qᵢ − X))`: the spectator part of moving the first tag
  from `X` to `X + θ`.
* `twoHoleOneTagIncrement_sub`: two one-tag increments at the same displacement differ by their
  spectator parts (the nuclear and pole terms do not depend on the spectators).
* `GroundCell.twoHoleFirstTagIncrement_eq_bSource`: `B(x, y; q) = u_c(x; q) + P(x, y) − P(0, y)`.
* On spectators at reduced distance `≥ 2δ'` from `X` and displacements of reduced size `≤ δ'`,
  `tagSpec` is bounded and uniformly continuous in the displacement (`tagSpec_bound`,
  `tagSpec_uniform`).
* `GroundCell.firstTagSymbol_bdd`, `GroundCell.continuousOn_twoHoleBMultiplier_bSource`: the cut first-tag
  symbol is a bounded measurable symbol and the multiplier `M[1_S B(x, y)]` is continuous in `x` in
  operator norm on a small ball, given one reference configuration `q₀` on the support at which
  `u_c(·; q₀)` is continuous.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport
open private greenProjection_zero greenProjection_add from ThermalCrystals.GreenLocalRepresentative

/-- The spectator part of moving the first tag from `X` to `X + θ`. -/
def tagSpec (G : Cell → ℝ) (X θ : Cell) {n : ℕ} (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, (G ((q i).1 - (X + θ)) - G ((q i).1 - X))

theorem twoHoleOneTagIncrement_sub {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (X : Cell) (x : Phys)
    {n : ℕ} (q q₀ : Fin n → Cell × Fin 2) :
    twoHoleOneTagIncrement M l hl g X x q - twoHoleOneTagIncrement M l hl g X x q₀ =
      tagSpec g.value X (greenProjection (Λ.supercell l hl) x) q -
        tagSpec g.value X (greenProjection (Λ.supercell l hl) x) q₀ := by
  simp only [twoHoleOneTagIncrement, twoHoleTaggedPotential, tagSpec, Finset.sum_sub_distrib]
  ring

theorem twoHoleOneTagIncrement_zero' {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (X : Cell)
    {n : ℕ} (q : Fin n → Cell × Fin 2) : twoHoleOneTagIncrement M l hl g X 0 q = 0 := by
  simp only [twoHoleOneTagIncrement, greenProjection_zero, add_zero, sub_self, mul_zero]

theorem measurable_tagSpec {G : Cell → ℝ} (hG : Measurable G) (X θ : Cell) (n : ℕ) :
    Measurable fun p : ColumnIndex' n => tagSpec G X θ p.2.2.2 := by
  unfold tagSpec
  refine Finset.measurable_sum _ fun i _ => ?_
  have hq : Measurable fun p : ColumnIndex' n => (p.2.2.2 i).1 :=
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

theorem tagSpec_bound {Mg : ℝ} (hMg : ∀ θ : Cell, δ' ≤ ‖θ‖ → |G θ| ≤ Mg) {X θ : Cell} {n : ℕ}
    {q : Fin n → Cell × Fin 2} (hq : ∀ i, 2 * δ' ≤ dist X (q i).1) (hθ : ‖θ‖ ≤ δ') :
    |tagSpec G X θ q| ≤ n * (2 * Mg) := by
  have hδ : 0 ≤ δ' := (norm_nonneg θ).trans hθ
  unfold tagSpec
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h0 : ‖(0 : Cell)‖ ≤ δ' := by rw [norm_zero]; exact hδ
  calc ∑ i, |G ((q i).1 - (X + θ)) - G ((q i).1 - X)|
      ≤ ∑ _i : Fin n, 2 * Mg := Finset.sum_le_sum fun i _ => by
        have h1 := hMg _ (mem_far (hq i) hθ)
        have h2 := hMg _ (by simpa using mem_far (hq i) h0)
        rw [two_mul]
        exact (abs_sub _ _).trans (add_le_add h1 h2)
    _ = n * (2 * Mg) := by simp

theorem tagSpec_uniform {ε η : ℝ}
    (hu : ∀ a b : Cell, δ' ≤ ‖a‖ → δ' ≤ ‖b‖ → dist a b < η → |G a - G b| < ε)
    {X θ θ' : Cell} {n : ℕ} {q : Fin n → Cell × Fin 2} (hq : ∀ i, 2 * δ' ≤ dist X (q i).1)
    (hθ : ‖θ‖ ≤ δ') (hθ' : ‖θ'‖ ≤ δ') (hd : dist θ θ' < η) :
    |tagSpec G X θ q - tagSpec G X θ' q| ≤ n * ε := by
  unfold tagSpec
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

/-- **First-tag increment** `B(x, y; q) = u_c(x; q) + P(x, y) − P(0, y)`. -/
theorem twoHoleFirstTagIncrement_eq_bSource (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R x y : Phys)
    (q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleFirstTagIncrement hN g c R x y q =
      twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) c) x q +
        (twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) x y -
          twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
            (cellPoint (Λ.supercell l hl) R) 0 y) := by
  unfold twoHoleFirstTagIncrement
  simp only
  rw [twoHolePotentialIncrement_split, twoHolePotentialIncrement_split,
    twoHoleOneTagIncrement_zero']
  ring

/-- The cut first-tag symbol of `twoHoleBMultiplier`. -/
def firstTagSymbol (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ_ext : ℝ)
    (x y : Phys) : ColumnIndex' (M.q * l ^ 3 - 2) → ℝ :=
  (twoHoleSupport (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
    (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)).indicator
      fun idx => E.twoHoleFirstTagIncrement hN g c R x y idx.2.2.2

theorem twoHoleBMultiplier_eq (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ_ext : ℝ)
    (x y : Phys) : E.twoHoleBMultiplier hN g c R δ_ext x y =
      spectatorMul' (Λ.supercell l hl) (M.q * l ^ 3 - 2) (E.firstTagSymbol hN g c R δ_ext x y) :=
  rfl

/-- The constant (spectator-independent) part of the first-tag increment relative to `q₀`. -/
def firstTagConst (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2)) (x y : Phys) : ℝ :=
  let S := Λ.supercell l hl
  twoHoleOneTagIncrement M l hl g (cellPoint S c) x q₀ -
    tagSpec g.value (cellPoint S c) (greenProjection S x) q₀ +
    (twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) x y -
      twoHoleSelectedPairIncrement g (cellPoint S c) (cellPoint S R) 0 y)

theorem twoHoleFirstTagIncrement_eq_const (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R x y : Phys)
    (q₀ q : SectorConfig (M.q * l ^ 3 - 2)) :
    E.twoHoleFirstTagIncrement hN g c R x y q = E.firstTagConst g c R q₀ x y +
      tagSpec g.value (cellPoint (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) x) q := by
  rw [twoHoleFirstTagIncrement_eq_bSource, firstTagConst]
  have := twoHoleOneTagIncrement_sub M l hl g (cellPoint (Λ.supercell l hl) c) x q q₀
  linarith

theorem firstTagSymbol_eq_const (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ_ext : ℝ)
    (q₀ : SectorConfig (M.q * l ^ 3 - 2)) (x y : Phys) :
    E.firstTagSymbol hN g c R δ_ext x y =
      (twoHoleSupport (cellPoint (Λ.supercell l hl) c) (cellPoint (Λ.supercell l hl) R)
        (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)).indicator fun idx =>
          E.firstTagConst g c R q₀ x y + tagSpec g.value
            (cellPoint (Λ.supercell l hl) c) (greenProjection (Λ.supercell l hl) x) idx.2.2.2 := by
  unfold firstTagSymbol
  congr 1
  funext idx
  exact E.twoHoleFirstTagIncrement_eq_const hN g c R x y q₀ idx.2.2.2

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
  refine ⟨(measurable_const.add (measurable_tagSpec hgm _ _ _)).indicator
    (measurableSet_twoHoleSupport _ _ _ _), |E.firstTagConst g c R q₀ x y| +
      (M.q * l ^ 3 - 2 : ℕ) * (2 * Mg), fun p => ?_⟩
  by_cases hp : p ∈ twoHoleSupport (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) (δ_ext / (l : ℝ)) (M.q * l ^ 3 - 2)
  · rw [indicator_of_mem hp]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (tagSpec_bound hMg (fun i => (hp i).1) hx))
  · rw [indicator_of_notMem hp, abs_zero]
    positivity

/-- **Operator-norm continuity of the first-tag multiplier** in the first tag. -/
theorem continuousOn_twoHoleBMultiplier_bSource (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {δ_ext : ℝ}
    (hδ : 0 < δ_ext) (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ_ext / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1)
    {ρ : ℝ} (hρ : ∀ x ∈ ball (0 : Phys) ρ, ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ_ext / (l : ℝ))
    (y : Phys)
    (hu : ContinuousOn (fun x => twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) c) x q₀)
      (ball 0 ρ))
    (hP : ContinuousOn (fun x => twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) x y) (ball 0 ρ)) :
    ContinuousOn (fun x => E.twoHoleBMultiplier hN g c R δ_ext x y) (ball 0 ρ) := by
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  let X := cellPoint S c
  let θ := greenProjection S
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  have hδ' : 0 < δ_ext / (l : ℝ) := div_pos hδ hl0
  obtain ⟨Mg, -, -, hunif⟩ := green_far_bound g.continuous hδ'
  have hgm : Measurable g.value := measurable_of_continuousOn_compl_singleton 0 g.continuous
  let Kc := ‖toCoordCLM S‖
  have hθ : ∀ a b, dist (θ a) (θ b) ≤ Kc * dist a b := dist_twoHoleProjection_le S
  -- uniform continuity of the spectator part, uniformly in the configuration
  have hspec : ∀ ε > 0, ∃ η > 0, ∀ a ∈ ball (0 : Phys) ρ, ∀ b ∈ ball (0 : Phys) ρ, dist a b < η →
      ∀ q : SectorConfig n, (∀ i, 2 * (δ_ext / (l : ℝ)) ≤ dist X (q i).1) →
        |tagSpec g.value X (θ a) q - tagSpec g.value X (θ b) q| < ε := by
    intro ε hε
    obtain ⟨η, hη, h⟩ := hunif (ε / (n + 1)) (by positivity)
    refine ⟨η / (Kc + 1), by positivity, fun a ha b hb hab q hq => ?_⟩
    have hd : dist (θ a) (θ b) < η := by
      refine (hθ a b).trans_lt ?_
      calc Kc * dist a b ≤ (Kc + 1) * dist a b :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (Kc + 1) * (η / (Kc + 1)) := mul_lt_mul_of_pos_left hab (by positivity)
        _ = η := mul_div_cancel₀ _ (by positivity)
    refine (tagSpec_uniform h hq (hρ a ha) (hρ b hb) hd).trans_lt ?_
    rw [mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hc₀ : ContinuousOn (fun x => E.firstTagConst g c R q₀ x y) (ball 0 ρ) := by
    have hs : ContinuousOn (fun x => tagSpec g.value X (θ x) q₀) (ball 0 ρ) := by
      rw [Metric.continuousOn_iff]
      intro b hb ε hε
      obtain ⟨η, hη, h⟩ := hspec ε hε
      exact ⟨η, hη, fun a ha hab => by
        rw [Real.dist_eq]; exact h a ha b hb hab q₀ hq₀⟩
    exact ((hu.sub hs).add (hP.sub continuousOn_const))
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨η₁, hη₁, h₁⟩ := hspec (ε / 4) (by positivity)
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.continuousOn_iff.1 hc₀ x hx (ε / 4) (by positivity)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun x' hx' hd => ?_⟩
  have hb := E.firstTagSymbol_bdd hN g c R hδ q₀ (hρ x hx) y
  have hb' := E.firstTagSymbol_bdd hN g c R hδ q₀ (hρ x' hx') y
  let f := E.firstTagSymbol hN g c R δ_ext x y
  let f' := E.firstTagSymbol hN g c R δ_ext x' y
  have hdiff : BddSymbol (f' + fun p => -f p) := hb'.add (by
    simpa using hb.const_mul (-1))
  have hsplit : spectatorMul' S n f' = spectatorMul' S n f + spectatorMul' S n (f' + fun p => -f p) := by
    rw [← spectatorMul'_add hb hdiff]
    congr 1; funext p; simp only [Pi.add_apply]; ring
  rw [dist_eq_norm]
  change ‖spectatorMul' S n f' - spectatorMul' S n f‖ < ε
  rw [hsplit, add_sub_cancel_left]
  have hcd : |E.firstTagConst g c R q₀ x' y - E.firstTagConst g c R q₀ x y| < ε / 4 := by
    have := h₂ x' hx' (hd.trans_le (min_le_right _ _))
    rwa [Real.dist_eq] at this
  refine (norm_spectatorMul'_le hdiff.meas (B := ε / 4 + ε / 4) (by positivity) fun p => ?_).trans_lt
    (by linarith)
  simp only [f, f', Pi.add_apply, E.firstTagSymbol_eq_const hN g c R δ_ext q₀]
  by_cases hp : p ∈ twoHoleSupport (cellPoint S c) (cellPoint S R) (δ_ext / (l : ℝ)) n
  · rw [indicator_of_mem hp, indicator_of_mem hp]
    have hs := h₁ x' hx' x hx (hd.trans_le (min_le_left _ _)) p.2.2.2 (fun i => (hp i).1)
    have e : E.firstTagConst g c R q₀ x' y + tagSpec g.value X (θ x') p.2.2.2 +
        -(E.firstTagConst g c R q₀ x y + tagSpec g.value X (θ x) p.2.2.2) =
        (E.firstTagConst g c R q₀ x' y - E.firstTagConst g c R q₀ x y) +
          (tagSpec g.value X (θ x') p.2.2.2 - tagSpec g.value X (θ x) p.2.2.2) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add hcd.le hs.le)
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    simp only [neg_zero, add_zero, abs_zero]
    positivity

end GroundCell

end ThermalCrystals.Ground
