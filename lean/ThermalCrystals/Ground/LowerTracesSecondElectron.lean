module

public import ThermalCrystals.Ground.SecondTraceModulus
public import ThermalCrystals.Ground.SecondNucleusMaskWidth
public import ThermalCrystals.Ground.UniformFromModulus

/-! # The traces of lower degree about the second electron -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open Interacting Transport

/-- If the traces of degree below `m` about `c` tend to zero in the column space along a ground
sequence, then so do, uniformly in a ball about a second nucleus, their values as functions of the
position of the second electron, with hole cutoffs of two sizes. -/
theorem lower_traces_tendsto_zero
    {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    (two : ∀ j, 2 ≤ M.q * G.size j ^ 3)
    (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ_c : ℝ} (hc : OneHoleCentre M c ρ_c (centreCharge M c))
    (ne : crystalNucleus M p_R ≠ c)
    (m : ℕ)
    (hlow : ∀ σ > (0 : ℝ), ∀ d < m, ∀ a : Fin (2 * d + 1),
      Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) σ d a‖)
        atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    ∃ s₁ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ (d : Fin m) (a : Fin (2 * d.val + 1)) (y : Phys), ‖y‖ < s₁ →
        ‖(G.ensemble j).twoHoleSmoothMask c (crystalNucleus M p_R) (2 * s)
          ((G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p_R)
            (centreCharge M c) (M.charge p_R.1) s d.val a y)‖ ≤ ε ∧
        ‖(G.ensemble j).twoHoleSmoothMask c (crystalNucleus M p_R) (8 * s)
          ((G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p_R)
            (centreCharge M c) (M.charge p_R.1) s d.val a y)‖ ≤ ε := by
  obtain ⟨σ, hσ, _, hσδ, r, hr, hρc, hcut, b, hb, hbr, chart⟩ :=
    exists_mask_width G c _ ne.symm hc.radius_pos hs hs
  refine ⟨b/2, half_pos hb, ?_⟩
  intro ε hε
  refine eventually_all.mpr fun d => eventually_all.mpr fun i => ?_
  let R := crystalNucleus M p_R
  let P := fun (w : ℝ) (j : ℕ) (y : Phys) =>
    ‖(G.ensemble j).twoHoleSmoothMask c R w
      ((G.ensemble j).twoHoleSecondTrace (two j) c R (centreCharge M c)
        (M.charge p_R.1) s d.val i y)‖
  have vanish : Tendsto (fun j =>
      ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) σ d.val i‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hlow σ hσ d.val d.isLt i).pow 2
  have row (w : ℝ) : ∀ᶠ j in atTop, ∀ y : Phys, ‖y‖ < b/2 → P w j y ≤ ε :=
    ThinTrace.uniform_of_small_mass hb (P w) vanish
      (nuclearTrace_mass M c p_R hc hσ (M.charge_pos _).le hs
        hσδ hr hρc hcut d.val G two hbr chart i w)
      (nuclearTrace_modulus M c p_R hc hσ (M.charge_pos _).le hs
        hσδ hr hρc hcut d.val G two hbr chart i w) ε hε
  filter_upwards [row (2*s), row (8*s)] with j h₂ h₈
  intro y hy
  exact ⟨h₂ y hy, h₈ y hy⟩

end ThermalCrystals.Ground
