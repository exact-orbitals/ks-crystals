module

public import ThermalCrystals.Ground.LiftedTraceBounds
public import ThermalCrystals.Ground.ColumnLift

/-! # Uniform bounds for the lifted modes and their traces

`exists_lifted_modes` gives one radius and one bound for the lifted
modes of every degree `d ≤ d₀`, under every weighted mask of bounded depth, in every large cell and
every ground ensemble. The jets come with the equation of the lifts against the form vectors that
the mask fixes. `exists_liftedMode_trace` gives the corresponding trace bounds. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground

/-- Finitely many statements that survive a smaller radius and larger bounds hold together. -/
private theorem exists_common {ι : Type*} [Finite ι] {P : ι → ℝ → ℝ → ℕ → Prop}
    (mono : ∀ i {r r' C C' : ℝ} {L L' : ℕ}, r' ≤ r → 0 ≤ C → C ≤ C' → L ≤ L' → P i r C L →
      P i r' C' L')
    (h : ∀ i, ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, P i r C L) :
    ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∀ i, P i r C L := by
  let near : Filter (ℝ × ℝ × ℕ) := 𝓝[>] (0:ℝ) ×ˢ atTop ×ˢ atTop
  have all : ∀ᶠ x in near, ∀ i, P i x.1 x.2.1 x.2.2 := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨r, hr, C, hC, L, hP⟩ := h i
    filter_upwards [prod_mem_prod (Ioc_mem_nhdsGT hr) (prod_mem_prod (Ici_mem_atTop C)
      (Ici_mem_atTop L))] with x hx
    exact mono i hx.1.2 hC hx.2.1 hx.2.2 hP
  have pos : ∀ᶠ x in near, 0 < x.1 ∧ 0 ≤ x.2.1 := by
    filter_upwards [prod_mem_prod self_mem_nhdsWithin (prod_mem_prod (Ici_mem_atTop 0) univ_mem)]
      with x hx using ⟨hx.1, hx.2.1⟩
  obtain ⟨x, hx, hP⟩ := (pos.and all).exists
  exact ⟨x.1, hx.1, x.2.1, hx.2, x.2.2, hP⟩

namespace GroundCell
open Interacting Transport LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}

attribute [local instance] InnerProductSpace.complexToReal

/-- The jets of a lifted mode on a smaller ball, with a larger bound. -/
theorem LiftedModeJets.mono {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    {Q : Γ.TagForm hn g c R w C'}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {d : ℕ} {a : Fin (2 * d + 1)}
    {r r' B B' : ℝ}
    {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
    {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier}
    (h : Γ.LiftedModeJets hn g c R Q T d a r B mode source form) (hr : r' ≤ r) (hB : 0 ≤ B)
    (le : B ≤ B') : Γ.LiftedModeJets hn g c R Q T d a r' B' mode source form :=
  have square : B ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ hB le 2
  { h with
    mode_bound := h.mode_bound.trans square
    mode_bound_three := h.mode_bound_three.trans square
    form_bound := h.form_bound.trans square
    source_bound := h.source_bound.trans square
    mode_eq := h.mode_eq.mono fun _ h hX hy => h (ball_subset_ball hr hX) (ball_subset_ball hr hy)
    source_eq := h.source_eq.mono fun _ h hX hy =>
      h (ball_subset_ball hr hX) (ball_subset_ball hr hy) }

/-- The jets of one lifted mode, the potential on the axis of the first tag, and the equation of the
lifts against every form vector that the mask fixes. -/
def LiftedModeData (Γ : GroundCell M l hl) (hn : 2 ≤ M.q * l ^ 3)
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} (c R : Phys) {w C' : ℝ}
    (Q : Γ.TagForm hn g c R w C')
    (T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (d : ℕ) (a : Fin (2 * d + 1))
    (r B : ℝ) : Prop :=
  ∃ mode source form A, Γ.LiftedModeJets hn g c R Q T d a r B mode source form ∧
    Γ.AxisPotential Q T r A ∧ ∀ Θ : Q.Carrier, LocalTest (realEvaluation Q) T T Θ →
      ∀ᵐ z ∂(volume : Measure (MixedSobolev.PartialWaveSpace d × Phys)), z.1 ∈ ball 0 r → z.2 ∈ ball 0 r →
        LiftedLaw (realEvaluation Q) A (C' + centreCharge M R ^ 2 / 2) (centreCharge M R)
          (centreCharge M c / (d + 1)) Θ mode source form z

theorem LiftedModeData.mono {hn : 2 ≤ M.q * l ^ 3}
    {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {c R : Phys} {w C' : ℝ}
    {Q : Γ.TagForm hn g c R w C'}
    {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
      ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {d : ℕ} {a : Fin (2 * d + 1)}
    {r r' B B' : ℝ} (h : Γ.LiftedModeData hn c R Q T d a r B) (hr : r' ≤ r) (hB : 0 ≤ B)
    (le : B ≤ B') : Γ.LiftedModeData hn c R Q T d a r' B' := by
  obtain ⟨mode, source, form, A, jets, axis, law⟩ := h
  exact ⟨mode, source, form, A, jets.mono hr hB le, axis.mono hr, fun Θ t => (law Θ t).mono
    fun _ h hX hy => h (ball_subset_ball hr hX) (ball_subset_ball hr hy)⟩

/-- The lifted modes `U_d`, `d ≤ d₀`, of the column of every
ground ensemble in every large cell, under every weighted mask of depth at most `I₀`, with one
radius and one bound. The form space may have the width `8δ / 2 ^ n` of any deep enough mask, any
shift, and any radius `b` on which its potential is represented. -/
theorem exists_lifted_modes (M : NeutralMotif Λ) {c R : Phys} (ne : c ≠ R) {δ : ℝ} (hδ : 0 < δ)
    (d₀ I₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ C' : ℝ, ∀ b : ℝ, 0 < b →
    ∃ a > (0:ℝ), ∀ (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile), ρ ≤ a →
    ∀ r_obs : ℝ, 0 < r_obs → r_obs < a →
    ∃ r > (0:ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (Q : Γ.TagForm hn g c R ((8 * δ) / (2:ℝ) ^ n) C'), JointPotentialMatrix Q b →
      ∀ i ≤ I₀, ∀ p q : ℝ, |p| ≤ I₀ → |q| ≤ I₀ → ∀ d ≤ d₀, ∀ e : Fin (2 * d + 1),
        Γ.LiftedModeData hn c R Q (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i))
          d e r C := by
  obtain ⟨n₀, bounds⟩ := exists_mode_bounds M ne hδ d₀ I₀
  refine ⟨n₀, fun n hn₀ C' b hb => ?_⟩
  obtain ⟨a, ha, bounds⟩ := bounds n hn₀ C' b hb
  refine ⟨a, ha, fun η ρ hη hρ r_obs hro hroa => ?_⟩
  have common := exists_common (ι := Σ d : Fin (d₀ + 1), Fin (2 * (d:ℕ) + 1))
    (P := fun k r C L₀ => ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      (hn : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green)
      (Q : Γ.TagForm hn g c R ((8 * δ) / (2:ℝ) ^ n) C'), JointPotentialMatrix Q b →
      ∀ i ≤ I₀, ∀ p q : ℝ, |p| ≤ I₀ → |q| ≤ I₀ → Γ.LiftedModeData hn c R Q
        (symbolMult (Λ.supercell l hl) (Γ.tagWeightedMask η hη c R r_obs δ p q i)) k.1 k.2 r C)
    (fun k r r' C C' L L' hr hC le hL h l hl' hl Γ hn g Q mat i hi p q hp hq =>
      (h l (hL.trans hl') hl Γ hn g Q mat i hi p q hp hq).mono hr hC le) ?_
  · obtain ⟨r, hr, C, hC, L₀, h⟩ := common
    exact ⟨r, hr, C, hC, L₀, fun l hL hl Γ hn g Q mat i hi p q hp hq d hd e =>
      h ⟨⟨d, Nat.lt_succ_of_le hd⟩, e⟩ l hL hl Γ hn g Q mat i hi p q hp hq⟩
  rintro ⟨⟨d, hd⟩, e⟩
  obtain ⟨r, hr, B, hB, L₀, bounds⟩ :=
    bounds η hη hρ r_obs hro hroa d (Nat.le_of_lt_succ hd)
  obtain ⟨χ, one, Cl, h₀, lift⟩ := exists_ball_lift.{0} d e (half_pos hr) (half_lt_self hr)
  have sum : 0 ≤ Cl (d + 4) 2 ∧ 0 ≤ Cl (d + 3) 3 ∧ 0 ≤ Cl (d + 3) 2 ∧ 0 ≤ Cl (d + 2) 2 :=
    ⟨h₀ _ _, h₀ _ _, h₀ _ _, h₀ _ _⟩
  refine ⟨r / 2, half_pos hr, (Cl (d + 4) 2 + Cl (d + 3) 3 + Cl (d + 3) 2 + Cl (d + 2) 2) * B,
    mul_nonneg (by linarith) hB, L₀, ?_⟩
  intro l hL hl Γ hn g Q mat i hi p q hp hq
  obtain ⟨column, h⟩ := bounds l hL hl Γ hn g Q mat
  exact (h i hi p q hp hq).lifted lift one (half_le_self hr.le) hB column h₀ (by linarith)
    (by linarith) (by linarith) (by linarith)

/-- The traces of a lifted mode, of its
form-valued lift and of its source, bounded by their mixed Sobolev norms. -/
theorem exists_liftedMode_trace (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} {Γ : GroundCell M l hl}
      {hn : 2 ≤ M.q * l ^ 3} {g : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
      {c R : Phys} {w C' : ℝ} {Q : Γ.TagForm hn g c R w C'}
      {T : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) →L[ℝ]
        ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)} {a : Fin (2 * d + 1)} {r B : ℝ}
      {mode source : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys →
        ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)}
      {form : List (Fin (2 * d + 3)) → List (Fin 3) → MixedSobolev.PartialWaveSpace d × Phys → Q.Carrier},
      0 ≤ B → Γ.LiftedModeJets hn g c R Q T d a r B mode source form →
      ∀ v : List (Fin 3), v.length ≤ 2 →
        LiftedTraceBounds (realEvaluation Q) mode source form v (K * B) := by
  obtain ⟨K, hK, trace⟩ := exists_lifted_trace d
  refine ⟨K, hK, fun {Λ M l hl Γ hn g c R w C' Q T a r B mode source form} hB h => ?_⟩
  have inj : Function.Injective (realEvaluation Q) := Q.evaluation_injective
  exact trace inj hB h.mode_jet h.mode_bound h.form_jet h.form_bound
    (fun v hv => h.evaluation [] v (Nat.zero_le _) hv) h.source_jet h.source_bound h.mode_radial

end GroundCell

end ThermalCrystals.Ground
