module

public import ThermalCrystals.Ground.CellWeights
public import ThermalCrystals.Ground.TwoTagSecondTrace
public import ThermalCrystals.Ground.NormingLowerPairing
public import ThermalCrystals.Ground.TwoHoleMultiplierIMS
public import ThermalCrystals.Ground.SobolevTraceMixedTrace
public import ThermalCrystals.Ground.TwoHoleRadialHarnack
public import ThermalCrystals.Ground.TwoTagRegularity
public import ThermalCrystals.Ground.TagMultipliers

/-! At a fixed physical scale the form, lifted modes, masked equations and weights have uniform
bounds over all large supercells. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier

/-- One cell at the scale `s`, with the modes of degree at most `d₀`. -/
structure TagCell {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
    (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
    (c R : Phys) (d₀ : ℕ) (s : ℝ) (last : ℕ) (shift : ℝ) (η : NeutralSmear) {ρ : ℝ}
    (hη : GreenSmear ρ η.profile) (r_obs r C P : ℝ) where
  space : Γ.TagForm hn g c R ((8 * (4 * s)) / (2 : ℝ) ^ last) shift
  matrix : GroundCell.JointPotentialMatrix space r
  increment : Phys × Phys → C(HoleExterior M l hl c R ((8 * (4 * s)) / (2 : ℝ) ^ last), ℝ)
  increment_jets : IncrementJets Γ (Nat.sub_add_cancel hn).symm g η c R r_obs
    ((8 * (4 * s)) / (2 : ℝ) ^ last) r C 1 increment
  high_degree : ∀ i ≤ 5, Γ.HighDegreeBound hn c R
    (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 i)) (d₀ + 1) r C
  modes : ∀ i ≤ 5, ∀ p q : ℝ, |p| ≤ 5 → |q| ≤ 5 → ∀ d ≤ d₀, ∀ a : Fin (2 * d + 1),
    ∃ mode source form, Γ.LiftedModeJets hn g c R space
      (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) p q i)) d a r C mode source
        form ∧
      (p = 0 → q = 0 → Γ.AxisEquation hn g c R space
        (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) p q i)) d r C mode source)
  chart_equation : ∀ i ≤ 5, ∀ d ≤ d₀, ∀ a : Fin (2 * d + 1), Γ.ChartEquation hn g c R space
    (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs (4 * s) 0 0 i)) d a r
  weights : Γ.WeightPair η c R r_obs P

/-- The bounded Taylor multipliers for one cell, the potentials of both tags on the configurations
outside the holes of width `8 s` whose weights are at most `K`. -/
def GroundCell.TagMultipliers {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (Γ : GroundCell M l hl) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
    (c R : Phys) (J : ℕ) (s : ℝ) (η : NeutralSmear) (r_obs a K C : ℝ) : Prop :=
  let good : TwoColumnIndex (M.q * l ^ 3 - 2) → Prop := fun p =>
    twoHoleSymbol (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
      (8 * s / (l : ℝ)) (M.q * l ^ 3 - 2) p = 1 ∧ Γ.twoHoleCountSymbol c R p ≤ K ∧
      Γ.twoHoleFieldSymbol η c R (centreCharge M c) (centreCharge M R) r_obs p ≤ K
  ∀ e : Phys, e = c ∨ e = R →
    let u : TwoColumnIndex (M.q * l ^ 3 - 2) → Phys → ℝ := fun p x =>
      twoHoleOneTagIncrement M l hl g (reducePosition (Λ.supercell l hl) e) x p.2.2.2
    (∀ p, good p → ContDiffOn ℝ (J + 1) (u p) (ball 0 a) ∧
      ∀ j ≤ J + 1, ∀ x ∈ ball (0 : Phys) a, ‖iteratedFDeriv ℝ j (u p) x‖ ≤ C) ∧
    ∀ j, 1 ≤ j → j ≤ J → ∀ ι : Fin j → Fin 3,
      ∃ (γ : Rep (M.q * l ^ 3 - 2)) (G : FirstDerivatives (Λ.supercell l hl) γ),
        (∀ q, |γ q| ≤ 1) ∧ (∀ (π : Equiv.Perm (Fin (M.q * l ^ 3 - 2))) q, γ (q ∘ π) = γ q) ∧
        (∀ q, ∑ i, ∑ b, (G.d i b q) ^ 2 ≤ C) ∧
        ∀ p, good p →
          iteratedFDeriv ℝ j (u p) 0 (fun t => EuclideanSpace.single (ι t) 1) = C * γ p.2.2.2

/-- **All large cells at a small scale.** -/
theorem exists_tag_cells
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) (ne : c ≠ crystalNucleus M p_R)
    (d₀ J : ℕ) :
    ∃ s₁ > (0 : ℝ), ∀ s, 0 < s → s ≤ s₁ → ∀ r₂ > (0 : ℝ), ∃ last ≥ 5, ∃ shift : ℝ,
      ∃ (η : NeutralSmear) (ρ : ℝ) (hη : GreenSmear ρ η.profile) (r_obs : ℝ), ∃ r > (0 : ℝ), r ≤ r₂ ∧
      ∃ C ≥ (0 : ℝ), ∃ P ≥ (0 : ℝ),
      (∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q * l ^ 3)
        (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
        Nonempty (TagCell Γ hn g c (crystalNucleus M p_R) d₀ s last shift η hη r_obs r C P)) ∧
      ∀ K : ℝ, ∃ L : ℕ, ∃ B ≥ (0 : ℝ), ∀ l ≥ L, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
        Γ.TagMultipliers g c (crystalNucleus M p_R) J s η r_obs r K B := by
  obtain ⟨δ₀, hδ₀, mult⟩ := tag_multiplier M c p_R J
  refine ⟨2 * δ₀, by positivity, fun s hs hsδ r₂ hr₂ => ?_⟩
  obtain ⟨a₀, ha₀, mult⟩ := mult (s / 2) (by positivity) (by linarith)
  obtain ⟨n₀, regular⟩ := two_tag_lifted_regularity M ne (δ := 4 * s) (by positivity) d₀ 5
  obtain ⟨δ₁, h₁, jets⟩ := exists_increment_jets M ne
  obtain ⟨δ₂, h₂, forms⟩ := exists_jointPotentialMatrix M ne
  obtain ⟨last, deep, w₁, w₂⟩  := GroundCell.exists_fine_rung (8 * (4 * s)) h₁ h₂ (max 5 n₀)
  have hw : 0 < (8 * (4 * s)) / (2 : ℝ) ^ last := by positivity
  obtain ⟨a₁, ha₁, ρ₁, hρ₁, jets⟩ := jets _ hw w₁
  obtain ⟨b, hb, shift, hshift, l₁, forms⟩ := forms _ hw w₂
  obtain ⟨a₂, ha₂, regular⟩ := regular last ((le_max_right _ _).trans deep) shift hshift b hb
  obtain ⟨t, ht, ht₀, ht₁, ht₂⟩ : ∃ t > (0 : ℝ), t ≤ a₀ ∧ t ≤ ρ₁ ∧ t ≤ a₂ :=
    ⟨min a₀ (min ρ₁ a₂), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨η, hη⟩ := small_green_smear ht
  have half : t / 2 < a₂ := by linarith
  obtain ⟨C₁, hC₁, l₂, jets⟩ := jets η hη ht₁ (t / 2) (by positivity) 1
  obtain ⟨r', hr', C₂, hC₂, l₃, regular⟩ := regular η hη ht₂ (t / 2) (by positivity) half
  obtain ⟨P, hP, l₄, weights⟩ := GroundCell.exists_weightPair M η hη c (crystalNucleus M p_R) (t / 2)
  obtain ⟨r, hr, le, hr₀, hr₁, hrb, hrr⟩ :
      ∃ r > (0 : ℝ), r ≤ r₂ ∧ r ≤ a₀ ∧ r ≤ a₁ ∧ r ≤ b ∧ r ≤ r' := by
    refine ⟨min r₂ (min (min a₀ a₁) (min b r')), by positivity, min_le_left _ _, ?_, ?_, ?_, ?_⟩ <;>
    simp only [min_le_iff, le_refl, true_or, or_true]
  refine ⟨last, (le_max_left _ _).trans deep, shift, η, t, hη, t / 2, r, hr, le, max C₁ C₂,
    hC₁.trans (le_max_left _ _), P, hP, ⟨max (max l₁ l₂) (max l₃ l₄), ?_⟩, fun K => ?_⟩
  · intro l hL hl Γ hn g
    simp only [ge_iff_le, max_le_iff] at hL
    obtain ⟨W⟩ := weights l hL.2.2 hl Γ
    obtain ⟨F, inc⟩ := jets l hL.1.2 hl Γ (Nat.sub_add_cancel hn).symm g
    refine (forms l hl hL.1.1 Γ (Nat.sub_add_cancel hn).symm g).elim fun Q form => ?_
    obtain ⟨modes, chart⟩ := regular l hL.2.1 hl Γ hn g Q form
    refine ⟨⟨Q, ⟨fun d t z hz => form.jets d t z (hz.trans hrb)⟩, F, ?_, ?_, ?_,
      fun i hi d hd a => (chart i hi d hd a).mono Γ hrr, W⟩⟩
    · refine ⟨inc.smooth.mono (ball_subset_ball hr₁), fun z hz => inc.value z
        (ball_subset_ball hr₁ hz), fun k hk z hz q v => (inc.bound k hk z (ball_subset_ball hr₁ hz)
          q v).trans ?_⟩
      have weight : 0 ≤ Γ.tagWeight η c (crystalNucleus M p_R) (t / 2) q.val :=
        mul_nonneg (zero_le_one.trans (Γ.one_le_twoHoleFieldFn η c _ _ _ (t / 2) _))
          (zero_le_one.trans (one_le_twoHoleCountMajorant l _ _ _))
      have size : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) weight) size
    · exact fun i hi => ((modes i hi 0 0 (by simp) (by simp)).1).mono hrr hC₂ (le_max_right _ _)
    · intro i hi p q hp hq d hd a
      obtain ⟨mode, source, form, h, eq⟩ := (modes i hi p q hp hq).2 d hd a
      exact ⟨mode, source, form, h.mono hrr hC₂ (le_max_right _ _),
        fun h₁ h₂ => (eq h₁ h₂).mono Γ hrr hC₂ (le_max_right _ _)⟩
  · obtain ⟨L, B, hB, h⟩ := mult η hη ht₀ (t / 2) (by positivity) (by linarith) K
    refine ⟨L, B, hB, fun l hL hl Γ g e he => ?_⟩
    have h := h l hL hl Γ g e he
    rw [show 16 * (s / 2) = 8 * s by ring,
      ← centreCharge_eq_charge M (rfl : crystalNucleus M ⟨p_R.1, p_R.2⟩ = _)] at h
    exact ⟨fun p hp => ⟨(h.1 p hp).1.mono (ball_subset_ball hr₀), fun j hj x hx =>
      (h.1 p hp).2 j hj x (ball_subset_ball hr₀ hx)⟩, h.2⟩

end ThermalCrystals.Ground
