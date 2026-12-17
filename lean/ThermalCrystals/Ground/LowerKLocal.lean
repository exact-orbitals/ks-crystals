import ThermalCrystals.Ground.NuclearModulusLocal
import ThermalCrystals.Ground.ThinKSelectionLocal
import ThermalCrystals.Ground.UniformK

/-! Pointwise smallness of both lower K fields on one physical ball. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

theorem cfinalGD_joint_lowerK_of_nuclearJet
    (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    {Λ : Lattice} {M : NeutralMotif Λ} (G : GroundSequence M)
    (two : ∀ j, 2 ≤ M.q * G.size j ^ 3)
    (c : Phys) (p_R : (_ : M.Site) × (Fin 3 → ℤ))
    {ρ_c r₀ s₀ : ℝ} (hc : OneHoleCentre M c ρ_c (centreCharge M c))
    (hpair : TwoHoleCentreData M c p_R r₀ s₀)
    (m : ℕ)
    (hlow : ∀ σ > (0 : ℝ), ∀ d < m, ∀ a : Fin (2 * d + 1),
      Tendsto (fun j => ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) σ d a‖)
        atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    ∃ s₁ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ j in atTop,
      ∀ (d : Fin m) (a : Fin (2 * d.val + 1)) (y : Phys), ‖y‖ < s₁ →
        ‖(G.ensemble j).twoHolePhysicalSmoothMask c (crystalNucleus M p_R) (2 * s)
          ((G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p_R)
            (centreCharge M c) (M.charge p_R.1) s d.val a y)‖ ≤ ε ∧
        ‖(G.ensemble j).twoHolePhysicalSmoothMask c (crystalNucleus M p_R) (8 * s)
          ((G.ensemble j).twoHoleSecondTrace (two j) c (crystalNucleus M p_R)
            (centreCharge M c) (M.charge p_R.1) s d.val a y)‖ ≤ ε := by
  obtain ⟨σ, hσ, _, hσδ, r, hr, hρc, hcut, b, hb, hbr, chart⟩ :=
    nuclearTrace_cap G c _ hpair.ne_centre.symm hc.radius_pos hs hs
  refine ⟨b/2, half_pos hb, ?_⟩
  intro ε hε
  refine eventually_all.mpr fun d => eventually_all.mpr fun i => ?_
  let R := crystalNucleus M p_R
  let P := fun (w : ℝ) (j : ℕ) (y : Phys) =>
    ‖(G.ensemble j).twoHolePhysicalSmoothMask c R w
      ((G.ensemble j).twoHoleSecondTrace (two j) c R (centreCharge M c)
        (M.charge p_R.1) s d.val i y)‖
  have vanish : Tendsto (fun j =>
      ‖oneHoleMaskedTrace (G.ensemble j) c (centreCharge M c) σ d.val i‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hlow σ hσ d.val d.isLt i).pow 2
  have row (w : ℝ) : ∀ᶠ j in atTop, ∀ y : Phys, ‖y‖ < b/2 → P w j y ≤ ε :=
    ThinTrace.uniform_of_small_mass hb (P w) vanish
      (nuclearTrace_mass jet h4 M c p_R hc hσ hpair.secondCharge_pos.le hs
        hσδ hr hρc hcut d.val G two hbr chart i w)
      (nuclearTrace_modulus jet h4 M c p_R hc hσ hpair.secondCharge_pos.le hs
        hσδ hr hρc hcut d.val G two hbr chart i w) ε hε
  filter_upwards [row (2*s), row (8*s)] with j h₂ h₈
  intro y hy
  exact ⟨h₂ y hy, h₈ y hy⟩

end ThermalCrystals.Ground
