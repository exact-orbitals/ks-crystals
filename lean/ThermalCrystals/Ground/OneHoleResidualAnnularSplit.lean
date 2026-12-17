import ThermalCrystals.Ground.OneHoleResidualAnnularTranslated

/-! # Uniform forcing after separating the actual commutator -/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology

namespace ThermalCrystals.Ground.AnnularResidual

open PhysicalBoundary Transport GibbsNonvacuity

/-- The bounded part of the source uses the original jet and increment.
The remaining column is the fixed-cell trace correction at the same width. -/
theorem split_forcing (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement)
    {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ)
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (k : ℕ) :
    ∃ (C : ℝ) (L : ℕ), 0 ≤ C ∧ ∀ l (hl : 1 ≤ l), L ≤ l →
      ∀ (E : GroundCell M l hl) (a : Fin (2*k+1)),
        let S := Λ.supercell l hl
        let n := spectators M l
        let u := oneHoleMaskedTrace E c Z δ k a
        let v := oneHoleMaskedTrace E c Z (δ/4) k a
        ∃ F w : ColumnSpace S n, ‖F‖ ≤ C ∧
          IsOneHoleSpectatorResidual E c u (F - w) ∧
          ∀ j σ, columnSlice w j σ = commutatorSlice (cellPoint S c) (δ/(l:ℝ)) v j σ := by
  obtain ⟨r, CK, CQ, CH, LJ, hr, -, hCK, -, -, hJ⟩ := hJet M c ρ_c Z δ hc hδ k
  obtain ⟨rI, CI, LI, hrI, -, hCI, hI⟩ := hIncrement M c ρ_c Z δ hc hδ k
  obtain ⟨LM, hM⟩ := exists_commutator_limit hJet M c ρ_c Z δ hc hδ k
  obtain ⟨N, hN, LN, hNuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨D, hD, hBase⟩ := oneHoleResidualJetBase_average_bound k
  obtain ⟨LG, hG⟩ := annular_graph M c ρ_c Z δ hc hδ k
  let κ := oneHoleCuspRate Z k
  let A := ((2 * (k : ℝ) + 3) * (1 / 2 + |κ|) + (κ ^ 2 / 2 + N)) * Real.sqrt (D * CK)
  refine ⟨A + CI + 1, max (max LJ LI) (max LM (max LN LG)), by dsimp [A]; positivity, ?_⟩
  intro l hl hL E a S n u v
  have hLL : max LJ LI ≤ l := le_of_max_le_left hL
  have hLR : max LM (max LN LG) ≤ l := le_of_max_le_right hL
  have hLNG : max LN LG ≤ l := le_of_max_le_right hLR
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  obtain ⟨-, hDom, -, J, hJetJ, -, hProfile, hZero, hNorm, -⟩ :=
    hJ l hl (le_of_max_le_left hLL) E a
  obtain ⟨w, hw, lim⟩ := hM l hl (le_of_max_le_left hLR) E a
  obtain ⟨K⟩ := oneHoleFrozenPotential_kato E (cellPoint S c)
  let G := oneHoleSpectatorColumnGraph K E.groundEnergy
  have hClosed : IsClosed (G : Set (ColumnSpace S n × ColumnSpace S n)) :=
    isClosed_oneHoleSpectatorColumnGraph K E.groundEnergy
  have hConv : Convex ℝ (G : Set (ColumnSpace S n × ColumnSpace S n)) :=
    (G.restrictScalars ℝ).convex
  have hRow := hG l hl (le_of_max_le_right hLNG) E g a K
  let b := κ ^ 2 / 2 + oneHoleNuclearPart M l hl g (cellPoint S c) 0
  have hb : |b| ≤ κ ^ 2 / 2 + N := by
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (by positivity : 0 ≤ κ ^ 2 / 2)]
      exact add_le_add le_rfl (hNuc l hl (le_of_max_le_left hLNG) E.cell.green_eq g))
  have hB : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖∫ X, oneHoleResidualAnnularTest k s X • oneHoleResidualJetBase κ b J X‖ ≤ A := by
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    refine (hBase (ColumnSpace S n) J hJetJ CK hNorm κ b s hs.1).2.trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) (Real.sqrt_nonneg _)
  have hI' : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖∫ X, oneHoleResidualAnnularTest k s X •
        oneHoleResidualGaugedSource Z k a (oneHoleResidualIncrementColumn E g c δ) X‖ ≤ CI := by
    filter_upwards [Ioo_mem_nhdsGT hrI] with s hs
    exact (hI l hl (le_of_max_le_right hLL) E g a s hs).2
  obtain ⟨F, hit, cap⟩ := translated_limit hClosed hConv
    (base := fun s => ∫ X, oneHoleResidualAnnularTest k s X • oneHoleResidualJetBase κ b J X)
    (inc := fun s => ∫ X, oneHoleResidualAnnularTest k s X •
      oneHoleResidualGaugedSource Z k a (oneHoleResidualIncrementColumn E g c δ) X)
    (oneHoleMaskedLiftedProfile_annular_tendsto E c Z δ k a hr J hJetJ hProfile hZero)
    lim (hRow J r hJetJ hr hProfile) hB hI'
  exact ⟨F, w, cap, isOneHoleSpectatorResidual_of_columnGraph E c K hDom hit, hw⟩

end ThermalCrystals.Ground.AnnularResidual
