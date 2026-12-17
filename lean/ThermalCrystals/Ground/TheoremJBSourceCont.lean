import ThermalCrystals.Ground.TheoremJBSourceRep

/-!
# Theorem J (R-inst-B): continuity of the first-tag multiplier off the centre

* `continuousOn_oneTagIncrement`: about a separated chart centre `c`, the one-tag increment
  `u_c(x; q)` is continuous on any set of nonzero displacements of size below the separation and
  inside the Green injectivity ball, along which the moved tag avoids the spectators of `q`.
* `continuousOn_selectedPair`: the selected-pair increment is continuous in `x` where the pair
  separation does not vanish.
* `GroundCell.continuousOn_twoHoleBMultiplier_set`: the operator-norm continuity of
  `M[1_S B(x, y)]` on an arbitrary set of small displacements (the ball version is
  `GroundCell.continuousOn_twoHoleBMultiplier_bSource`).
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

section
variable {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)

/-- **The one-tag increment is continuous off a separated centre.** -/
theorem continuousOn_oneTagIncrement {G : Cell → ℝ}
    (g : GreenLocalRepresentative (Λ.supercell l hl) G) {c : Phys} {a : ℝ}
    (hsep : ChartSeparated M c a) {n : ℕ} (q : SectorConfig n) {U : Set Phys}
    (hU : ∀ x ∈ U, x ≠ 0 ∧ ‖x‖ < a ∧
      x ∈ ball (0 : Phys) (greenInjectivityRadius (Λ.supercell l hl)))
    (hq : ∀ x ∈ U, ∀ i, (q i).1 - cellPoint (Λ.supercell l hl) (c + x) ≠ 0) :
    ContinuousOn (fun x => twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) c) x q)
      U := by
  let S := Λ.supercell l hl
  have hz : ∀ x, cellPoint S c + greenProjection S x = cellPoint S (c + x) := fun x =>
    (cellPoint_add_phys S c x).symm
  have hcont : Continuous fun x : Phys => cellPoint S (c + x) :=
    (continuous_cellPoint_phys S).comp (continuous_const.add continuous_id)
  have hpole : ContinuousOn (fun x => twoHolePoleCorrection g x) U := by
    refine (continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (hU x hx).1).congr
      fun x hx => ?_
    exact twoHolePoleCorrection_offSite g (hU x hx).2.2 (hU x hx).1
  have hspec : ContinuousOn (fun x => ∑ i, g.value ((q i).1 - cellPoint S (c + x))) U := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact g.continuous.comp (continuous_const.sub hcont).continuousOn fun x hx => hq x hx i
  have hnuc : ContinuousOn (fun x => letI := M.fintypeSite;
      ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
        M.charge s * g.value (cellPoint S (c + x) - nucleusCell M l hl j s)) U := by
    let _ := M.fintypeSite
    refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun s _ => ?_
    refine continuousOn_const.mul ?_
    refine g.continuous.comp (hcont.sub continuous_const).continuousOn fun x hx => ?_
    exact greenProjection_sub_nucleusCell_ne_zero M l hl
      (hsep.crystalNucleus_ne (hU x hx).1 (hU x hx).2.1) j s
  have e : (fun x => twoHoleOneTagIncrement M l hl g (cellPoint S c) x q) = fun x =>
      ((∑ i, g.value ((q i).1 - cellPoint S (c + x))) -
        (letI := M.fintypeSite; ∑ j : Fin 3 → Fin l, ∑ s : M.Site,
          M.charge s * g.value (cellPoint S (c + x) - nucleusCell M l hl j s))) -
        twoHoleTaggedPotential M l hl g.value q (cellPoint S c) +
        twoHoleSiteCharge M l hl (cellPoint S c) *
          (twoHolePoleCorrection g x - twoHolePoleCorrection g 0) := by
    funext x
    unfold twoHoleOneTagIncrement
    rw [hz x]
    rfl
  change ContinuousOn (fun x => twoHoleOneTagIncrement M l hl g (cellPoint S c) x q) U
  rw [e]
  exact ((hspec.sub hnuc).sub continuousOn_const).add
    (continuousOn_const.mul (hpole.sub continuousOn_const))

/-- **The selected-pair increment is continuous where the pair separation does not vanish.** -/
theorem continuousOn_selectedPair {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G)
    (X Y : Cell) (y : Phys) {U : Set Phys}
    (hU : ∀ x ∈ U, (Y + greenProjection S y) - (X + greenProjection S x) ≠ 0) :
    ContinuousOn (fun x => twoHoleSelectedPairIncrement g X Y x y) U := by
  unfold twoHoleSelectedPairIncrement
  refine ContinuousOn.sub ?_ continuousOn_const
  have hcont : Continuous fun x : Phys => (Y + greenProjection S y) - (X + greenProjection S x) :=
    continuous_const.sub (continuous_const.add (continuous_cellPoint_phys S))
  exact g.continuous.comp hcont.continuousOn fun x hx => hU x hx

end

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Operator-norm continuity of the first-tag multiplier on a set of small displacements.** -/
theorem continuousOn_twoHoleBMultiplier_set (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) {δ_ext : ℝ}
    (hδ : 0 < δ_ext) (q₀ : SectorConfig (M.q * l ^ 3 - 2))
    (hq₀ : ∀ i, 2 * (δ_ext / (l : ℝ)) ≤ dist (cellPoint (Λ.supercell l hl) c) (q₀ i).1)
    {U : Set Phys} (hρ : ∀ x ∈ U, ‖greenProjection (Λ.supercell l hl) x‖ ≤ δ_ext / (l : ℝ))
    (y : Phys)
    (hu : ContinuousOn (fun x => twoHoleOneTagIncrement M l hl g (cellPoint (Λ.supercell l hl) c) x q₀)
      U)
    (hP : ContinuousOn (fun x => twoHoleSelectedPairIncrement g (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) x y) U) :
    ContinuousOn (fun x => E.twoHoleBMultiplier hN g c R δ_ext x y) U := by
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
  have hspec : ∀ ε > 0, ∃ η > 0, ∀ a ∈ U, ∀ b ∈ U, dist a b < η →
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
  have hc₀ : ContinuousOn (fun x => E.firstTagConst g c R q₀ x y) U := by
    have hs : ContinuousOn (fun x => tagSpec g.value X (θ x) q₀) U := by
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
