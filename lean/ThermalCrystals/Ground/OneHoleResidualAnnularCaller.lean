import ThermalCrystals.Ground.OneHoleResidualAnnularReadout
import ThermalCrystals.Ground.OneHoleResidualAnnularTrace
import ThermalCrystals.Ground.OneHoleJetTopHolds

/-! # One-hole residual caller and the remaining fixed-cell comparison

The choice of scales is local to each cell and component. The bound on the
trace commutator is uniform and is chosen before making those choices.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

namespace AnnularResidual

private theorem select_scales (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] (F : PartialWaveSpace k → H) (w : H)
    {R A : ℝ} (hr : 0 < R) (hw : ‖w‖ ≤ A)
    (near : ∀ r : ℝ, 0 < r → ∃ s ∈ Ioo 0 r,
      let f := fun X => oneHoleResidualAnnularTest k s X • F X
      Integrable f volume ∧ ‖(∫ X, f X) - w‖ ≤ 1) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ j, ε j ∈ Ioo 0 R ∧
      let f := fun X => oneHoleResidualAnnularTest k (ε j) X • F X
      Integrable f volume ∧ ‖∫ X, f X‖ ≤ 1 + A := by
  let t := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ε hε using fun j : ℕ => near (min R (t j)) (lt_min hr (by dsimp [t]; positivity))
  have hs (j : ℕ) : ε j ∈ Ioo 0 (min R (t j)) := (hε j).1
  refine ⟨ε, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun j => (hs j).1.le)
    (Eventually.of_forall fun j => (hs j).2.le.trans (min_le_right _ _)), ?_⟩
  intro j
  refine ⟨⟨(hs j).1, (hs j).2.trans_le (min_le_left _ _)⟩, (hε j).2.1, ?_⟩
  let v := ∫ X, oneHoleResidualAnnularTest k (ε j) X • F X
  have h : ‖v - w‖ ≤ 1 := (hε j).2.2
  calc
    ‖v‖ = ‖v - w + w‖ := by rw [sub_add_cancel]
    _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ 1 + A := add_le_add h hw

/-- It suffices to approach the actual trace commutator within one unit
on arbitrarily small annuli for each fixed cell. Both the comparison
and the local kinetic budget are explicit hypotheses. -/
theorem commutator_seq_of_trace_comparison
    (hJet : oneHole_trace_jet_statement)
    (hLocal : oneHole_uniform_residual_local_kinetic_statement)
    (hNear : ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
      OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
        ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
        let S := Λ.supercell l hl
        let v := oneHoleMaskedTrace E c Z (δ/4) k a
        let F := oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ)
        ∀ w : ColumnSpace S (spectators M l),
          (∀ j σ, columnSlice w j σ = commutatorSlice (cellPoint S c) (δ/(l : ℝ)) v j σ) →
          ∀ r : ℝ, 0 < r → ∃ s ∈ Ioo 0 r,
            let f := fun X => oneHoleResidualAnnularTest k s X • F X
            Integrable f volume ∧ ‖(∫ X, f X) - w‖ ≤ 1) :
    oneHole_uniform_residual_commutator_seq_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨A, LA, hA, trace⟩ := trace_commutator hJet hLocal M c ρ_c Z δ hc hδ k
  obtain ⟨LR, near⟩ := hNear M c ρ_c Z δ hc hδ k
  refine ⟨ρ_c, 1 + A, max LA LR, hc.radius_pos, le_rfl, by positivity, ?_⟩
  intro l hl hL E a
  obtain ⟨w, eq, hw⟩ := trace l hl (le_of_max_le_left hL) E a
  exact select_scales k (oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ))
    w hc.radius_pos hw (near l hl (le_of_max_le_right hL) E a w eq)

end AnnularResidual

end ThermalCrystals.Ground
