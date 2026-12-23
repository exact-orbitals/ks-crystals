module

public import ThermalCrystals.Ground.LowerAxis
public import ThermalCrystals.Ground.NormingPair
public import ThermalCrystals.Ground.SupportAntitone
public import ThermalCrystals.Ground.TwoTagLifted

/-! # The count weight and the field amplitude as a pair of symbols

`WeightPair Γ η c R r_obs P` has the count weight `𝔖` and the field amplitude `𝔐` of a cell as
spectator symbols with a joint bound of their gradients, as the norming test and the average along
the axis need them. The weighted masks `J_i 𝔖` and `J_i 𝔐` are the products of the masks with these
symbols. The two equations of the lifted modes hold in every smaller chart. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier SpectatorSymbol

theorem twoHoleSymbol_eq_one_iff {X Y : Cell} {δ : ℝ} {n : ℕ} {p : TwoColumnIndex n} :
    twoHoleSymbol X Y δ n p = 1 ↔ p ∈ twoHoleSupport X Y δ n := by
  by_cases h : p ∈ twoHoleSupport X Y δ n <;> simp [twoHoleSymbol, h]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)

/-- The equation on the axis holds in a smaller chart, and with a larger constant. -/
theorem AxisEquation.mono {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    {Q : Γ.TagForm hn g c R w C'}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {d : ℕ} {r r' C C' : ℝ}
    {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    (h : Γ.AxisEquation hn g c R Q T d r C mode source) (hr : r' ≤ r) (hC : 0 ≤ C) (le : C ≤ C') :
    Γ.AxisEquation hn g c R Q T d r' C' mode source := by
  have sub {n : ℕ} : ball (0 : EuclideanSpace ℝ (Fin n)) r' ⊆ ball 0 r := ball_subset_ball hr
  obtain ⟨⟨J, jet, value, bound⟩, eq⟩ := h
  exact ⟨⟨J, jet.restrict sub, fun y hy => value y (sub hy),
    (jet.localJetNormSq_le sub).trans (bound.trans (pow_le_pow_left₀ hC le 2))⟩,
    fun Θ hΘ X hX φ hφ cφ supp => eq Θ hΘ X (sub hX) φ hφ cφ (supp.trans sub)⟩

/-- The equation in the chart holds in a smaller chart. -/
theorem ChartEquation.mono {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    {Q : Γ.TagForm hn g c R w C'}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {d : ℕ} {a : Fin (2 * d + 1)} {r r' : ℝ}
    (h : Γ.ChartEquation hn g c R Q T d a r) (hr : r' ≤ r) :
    Γ.ChartEquation hn g c R Q T d a r' := fun Θ hΘ φ hφ cφ supp =>
  h Θ hΘ φ hφ cφ (supp.trans (prod_mono (ball_subset_ball hr) (ball_subset_ball hr)))

/-- The count weight and the field amplitude as spectator symbols, with a joint gradient bound. -/
structure WeightPair (η : NeutralSmear) (c R : Phys) (r_obs P : ℝ) where
  count : Rep (M.q * l ^ 3 - 2)
  field : Rep (M.q * l ^ 3 - 2)
  countD : FirstDerivatives (Λ.supercell l hl) count
  fieldD : FirstDerivatives (Λ.supercell l hl) field
  count_eq : ∀ q, count q = twoHoleCountFn (hl := hl) c R fun i => (q i).1
  field_eq : ∀ q, field q = Γ.twoHoleFieldFn η c R (centreCharge M c) (centreCharge M R) r_obs
    fun i => (q i).1
  symm : ∀ (π : Equiv.Perm (Fin (M.q * l ^ 3 - 2))) k q,
    normingPair count field k (q ∘ π) = normingPair count field k q
  cost : ∀ q, (∑ p : Fin (M.q * l ^ 3 - 2) × Fin 3,
    ∑ k, ((normingPairDerivatives countD fieldD k).d p.1 p.2 q) ^ 2) ≤
      P * normingPair count field 0 q

theorem exists_weightPair (M : NeutralMotif Λ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs : ℝ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl),
      Nonempty (Γ.WeightPair η c R r_obs P) := by
  obtain ⟨P, hP, L, cost⟩ := norming_pair_cost Λ η hη r_obs r_obs
  refine ⟨P, hP, L, fun l hL hl Γ => ?_⟩
  have hI := ((twoHoleRestoredIonic_smooth M hl Γ.cell.green_eq η hη c (centreCharge M c)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall c r_obs)
  have hJ := ((twoHoleRestoredIonic_smooth M hl Γ.cell.green_eq η hη R (centreCharge M R)).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn (s := closedBall R r_obs)
  have hS := countSmooth (Λ.supercell l hl) l (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) (M.q * l ^ 3 - 2)
  have hM := patchAmplitude_smooth (n := M.q * l ^ 3 - 2) Γ.cell.green_eq η hI hJ
    (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  refine ⟨⟨rep _ _ hS, rep _ _ hM, first hS, first hM, fun _ => rfl, fun _ => rfl, ?_, fun q =>
    cost l hL hl Γ.cell.green_eq c R (isCompact_closedBall _ _) (isCompact_closedBall _ _)
      Subset.rfl Subset.rfl hI hJ q⟩⟩
  intro π k q
  fin_cases k
  · exact twoHoleCountMajorant_perm l _ _ (fun i => (q i).1) π
  · exact patchAmplitude_perm Γ.cell.green_eq η hI hJ (isCompact_closedBall _ _)
      (isCompact_closedBall _ _) π q

namespace WeightPair

variable {Γ} {η : NeutralSmear} {ρ : ℝ} (hη : GreenSmear ρ η.profile) {c R : Phys} {r_obs P : ℝ}
  (W : Γ.WeightPair η c R r_obs P)

theorem one_le_count (q) : 1 ≤ W.count q := by
  rw [W.count_eq]
  exact one_le_twoHoleCountMajorant l _ _ _

theorem one_le_field (q) : 1 ≤ W.field q := by
  rw [W.field_eq]
  exact Γ.one_le_twoHoleFieldFn η c R _ _ r_obs _

theorem joint_eq (q) : normingJointSquare (normingPair W.count W.field) q =
    W.count q ^ 2 + W.field q ^ 2 := by
  change ∑ j, (normingPair W.count W.field j q) ^ 2 = _
  rw [Fin.sum_univ_two]
  rfl

theorem tagWeight_eq (q) : Γ.tagWeight η c R r_obs q = W.field q * W.count q := by
  rw [W.count_eq, W.field_eq, tagWeight, twoHoleSiteCharge_reducePosition, twoHoleSiteCharge_reducePosition]

theorem tagWeight_le_joint (q) : Γ.tagWeight η c R r_obs q ≤
    normingJointSquare (normingPair W.count W.field) q := by
  rw [W.tagWeight_eq, W.joint_eq]
  nlinarith [sq_nonneg (W.count q - W.field q), sq_nonneg (W.count q), sq_nonneg (W.field q)]

theorem cutoff_eq (δ p q : ℝ) (i : ℕ) (x) : Γ.tagWeightedMask η hη c R r_obs δ p q i x =
    twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2 : ℝ) ^ i) x *
      (W.field x ^ p * W.count x ^ q) := by
  rw [W.count_eq, W.field_eq, tagWeightedMask, weightedMask_apply, twoHoleSiteCharge_reducePosition,
    twoHoleSiteCharge_reducePosition]
  rfl

/-- The two weights of a masked vector. -/
theorem count_add_field (δ : ℝ) (i : ℕ) (v : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) :
    twoHoleColumnMult (Λ.supercell l hl) (W.count + W.field)
        (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i) v) =
      symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 1 i) v +
        symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 1 0 i) v := by
  apply Lp.ext
  filter_upwards [twoHoleColumnMult_ae (W.count + W.field)
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i) v),
    symbolMult_ae (Γ.tagWeightedMask η hη c R r_obs δ 0 0 i) v,
    symbolMult_ae (Γ.tagWeightedMask η hη c R r_obs δ 0 1 i) v,
    symbolMult_ae (Γ.tagWeightedMask η hη c R r_obs δ 1 0 i) v,
    Lp.coeFn_add (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 0 1 i) v)
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ 1 0 i) v)] with p h h₀ h₁ h₂ h₃
  rw [h, h₀, h₃, Pi.add_apply, h₁, h₂, W.cutoff_eq hη, W.cutoff_eq hη, W.cutoff_eq hη,
    ContinuousMap.add_apply]
  simp only [Real.rpow_zero, Real.rpow_one]
  push_cast
  ring

end WeightPair

end GroundCell

end ThermalCrystals.Ground
