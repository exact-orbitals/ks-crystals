import ThermalCrystals.Ground.OneHoleResidualCommutatorSeqStatements
import ThermalCrystals.Ground.OneHoleResidualJetBase
import ThermalCrystals.Ground.GreenRepSmear
import ThermalCrystals.Ground.OneHoleResidualKato
import ThermalCrystals.Ground.OneHoleResidualSpectatorGraph

/-! # Annular closed-graph readout on a cell-dependent sequence -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GibbsNonvacuity

/-- The commutator bound along one positive sequence suffices for the closed-graph
limit. The other two estimates and graph membership hold at all small scales. -/
theorem exists_closed_graph_residual_of_annular_sequence (k : ℕ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : Set (H × H)} (hClosed : IsClosed G) (hConv : Convex ℝ G)
    {u base increment commutator : PartialWaveSpace k → H} {z : H} {A B C : ℝ}
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hεpos : ∀ j, 0 < ε j)
    (hU : Tendsto (fun s => ∫ X, oneHoleResidualAnnularTest k s X • u X)
      (𝓝[>] (0 : ℝ)) (𝓝 z))
    (hRow : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ((∫ X, oneHoleResidualAnnularTest k s X • u X),
       (∫ X, oneHoleResidualAnnularTest k s X • base X) -
        (∫ X, oneHoleResidualAnnularTest k s X • increment X) -
        (∫ X, oneHoleResidualAnnularTest k s X • commutator X)) ∈ G)
    (hBase : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖∫ X, oneHoleResidualAnnularTest k s X • base X‖ ≤ A)
    (hInc : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖∫ X, oneHoleResidualAnnularTest k s X • increment X‖ ≤ B)
    (hCom : ∀ j, ‖∫ X, oneHoleResidualAnnularTest k (ε j) X • commutator X‖ ≤ C) :
    ∃ w, (z, w) ∈ G ∧ ‖w‖ ≤ A + B + C := by
  have hε' : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε, Eventually.of_forall hεpos⟩
  apply exists_closed_graph_residual_of_tendsto hConv hClosed (hε'.eventually hRow) (hU.comp hε')
  filter_upwards [hε'.eventually hBase, hε'.eventually hInc] with j hA hB
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hA hB)) (hCom j))

/-- The frozen source estimates give the exact trace residual once the physical
annular tests are identified in a fixed-cell closed graph. -/
theorem oneHole_uniform_trace_residual_of_annular_graph
    (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement)
    (hCommutator : oneHole_uniform_residual_commutator_seq_statement)
    (hAnnularGraph :
      ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
        OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
        ∃ L₀ : ℕ, ∀ l (hl : 1 ≤ l), L₀ ≤ l →
          ∀ (E : GroundCell M l hl)
            (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (a : Fin (2 * k + 1)),
            let S := Λ.supercell l hl
            let n := spectators M l
            let u := oneHoleMaskedLiftedProfile E c Z δ k a
            let i := oneHoleResidualGaugedSource Z k a (oneHoleResidualIncrementColumn E g c δ)
            let m := oneHoleResidualGaugedSource Z k a (oneHoleResidualCommutatorColumn E c δ)
            let κ := oneHoleCuspRate Z k
            let b := κ ^ 2 / 2 + oneHoleNuclearPart M l hl g (cellPoint S c) 0
            ∀ (K : KatoQuarter S n (holeCoulomb M l hl E.cell.green (cellPoint S c)))
              (J : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n) (r : ℝ),
                IsHilbertSobolevJet (k + 4) J → 0 < r →
                (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r → J [] X = u X) →
                ∀ᶠ s in 𝓝[>] (0 : ℝ),
                  ((∫ X, oneHoleResidualAnnularTest k s X • u X),
                   (∫ X, oneHoleResidualAnnularTest k s X • oneHoleResidualJetBase κ b J X) -
                   (∫ X, oneHoleResidualAnnularTest k s X • i X) -
                   (∫ X, oneHoleResidualAnnularTest k s X • m X)) ∈
                    oneHoleSpectatorColumnGraph K E.groundEnergy) :
    oneHole_uniform_trace_residual_statement := by
  intro Λ M c ρ_c Z δ hc hδ k
  obtain ⟨r, CK, CQ, CH, LJ, hr, -, hCK, -, -, hJ⟩ := hJet M c ρ_c Z δ hc hδ k
  obtain ⟨rI, CI, LI, hrI, -, hCI, hI⟩ := hIncrement M c ρ_c Z δ hc hδ k
  obtain ⟨rM, CM, LM, -, -, hCM, hM⟩ := hCommutator M c ρ_c Z δ hc hδ k
  obtain ⟨N, hN, LN, hNuc⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨D, hD, hBase⟩ := oneHoleResidualJetBase_average_bound k
  obtain ⟨LG, hG⟩ := hAnnularGraph M c ρ_c Z δ hc hδ k
  let κ := oneHoleCuspRate Z k
  let A := ((2 * (k : ℝ) + 3) * (1 / 2 + |κ|) + (κ ^ 2 / 2 + N)) * Real.sqrt (D * CK)
  refine ⟨A + CI + CM, max (max LJ LI) (max LM (max LN LG)), by dsimp [A]; positivity, ?_⟩
  intro l hl hL E a
  have hLL : max LJ LI ≤ l := le_of_max_le_left hL
  have hLR : max LM (max LN LG) ≤ l := le_of_max_le_right hL
  have hLNG : max LN LG ≤ l := le_of_max_le_right hLR
  let S := Λ.supercell l hl
  let n := spectators M l
  obtain ⟨g, -⟩ := E.exists_greenLocalRepresentative
  obtain ⟨-, hDom, -, J, hJetJ, -, hProfile, hZero, hNorm, -⟩ :=
    hJ l hl (le_of_max_le_left hLL) E a
  obtain ⟨ε, hε, hεbd⟩ := hM l hl (le_of_max_le_left hLR) E a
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
  obtain ⟨w, hw, hwNorm⟩ := exists_closed_graph_residual_of_annular_sequence k hClosed hConv
    hε (fun j => (hεbd j).1.1)
    (oneHoleMaskedLiftedProfile_annular_tendsto E c Z δ k a hr J hJetJ hProfile hZero)
    (hRow J r hJetJ hr hProfile) hB hI' (fun j => (hεbd j).2.2)
  exact ⟨w, isOneHoleSpectatorResidual_of_columnGraph E c K hDom hw, hwNorm⟩

end ThermalCrystals.Ground
