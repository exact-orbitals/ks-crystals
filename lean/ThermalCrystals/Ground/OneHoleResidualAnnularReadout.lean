import ThermalCrystals.Ground.OneHoleResidualAnnularSources
import ThermalCrystals.Ground.OneHoleResidualAnnularTested
import ThermalCrystals.Ground.OneHoleResidualSequenceReadout

/-! # The physical annular graph in the sequence readout

The four angular integrals use a single real test and a single volume
factor. Both subtractions take place in the original spectator graph.
-/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport GibbsNonvacuity

namespace AnnularResidual

private theorem scaled_graph {L : Lattice} {m : ℕ} {V : ConfigPot m}
    (K : KatoQuarter L m V) (e A : ℝ) (φ : Phys → ℝ)
    (u F I C : Phys → ColumnSpace L m)
    (hu : Integrable (fun x => φ x • u x) volume)
    (hf : Integrable (fun x => φ x • F x) volume)
    (hi : Integrable (fun x => φ x • I x) volume)
    (hc : Integrable (fun x => φ x • C x) volume)
    (hg : ∀ᵐ x, φ x ≠ 0 → (u x, F x - I x - C x) ∈ oneHoleSpectatorColumnGraph K e) :
    (A • (∫ x, φ x • u x), A • (∫ x, φ x • F x) -
      A • (∫ x, φ x • I x) - A • (∫ x, φ x • C x)) ∈ oneHoleSpectatorColumnGraph K e := by
  let G := (oneHoleSpectatorColumnGraph K e).restrictScalars ℝ
  have h : ∀ᵐ x, (φ x • u x, φ x • F x - φ x • I x - φ x • C x) ∈
      oneHoleSpectatorColumnGraph K e := by
    filter_upwards [hg] with x hx
    by_cases hz : φ x = 0
    · rw [hz, zero_smul, zero_smul, zero_smul, zero_smul, sub_zero, sub_zero]
      exact G.zero_mem
    rw [← smul_sub, ← smul_sub]
    exact G.smul_mem (φ x) (hx hz)
  have row := oneHoleSpectatorColumnGraph_integral_mem K e hu ((hf.sub hi).sub hc) h
  have split : (∫ x, φ x • F x - φ x • I x - φ x • C x) =
      (∫ x, φ x • F x) - (∫ x, φ x • I x) - (∫ x, φ x • C x) :=
    (integral_sub (hf.sub hi) hc).trans
      (congrArg (· - ∫ x, φ x • C x) (integral_sub hf hi))
  have paid := G.smul_mem A row
  change (A • (∫ x, φ x • u x), A • (∫ x, φ x • F x - φ x • I x - φ x • C x)) ∈
    oneHoleSpectatorColumnGraph K e at paid
  rw [split, smul_sub, smul_sub] at paid
  exact paid

theorem annular_graph :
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
                  oneHoleSpectatorColumnGraph K E.groundEnergy := by
  intro Λ M c ρ_c Z δ hc _ k
  obtain ⟨ρ₀, hρ₀, hchart⟩ := supercell_chart_radius Λ
  have hρ : 0 < ρ₀ / 4 := by positivity
  obtain ⟨L₀, hL₀⟩ := exists_supercell_injectivity_gt Λ (ρ₀ / 4)
  refine ⟨L₀, ?_⟩
  intro l hl hL E g a S n u i m κ b K J r hj hr hu
  obtain ⟨bc, hbc⟩ := hchart l hl c
  have hinj : ρ₀ / 4 < greenInjectivityRadius S := hL₀ l hl hL
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr hρ)] with s hs
  have hsr : s ≤ r := (lt_min_iff.mp hs.2).1.le
  have hsmall : s < ρ₀ / 4 := (lt_min_iff.mp hs.2).2
  have chart : ball c s ⊆ hardyChartRegion S bc :=
    (ball_subset_ball (show s ≤ ρ₀ by linarith)).trans hbc
  let N := oneHoleNuclearPart M l hl g (cellPoint S c) 0
  let B := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
  let U := fun x => B (E.chartColumn c x)
  let F := forcing E c Z δ N
  let I := oneHoleResidualIncrementColumn E g c δ
  let C := oneHoleResidualCommutatorColumn E c δ
  obtain ⟨f, hf, eqf, hF, eF⟩ := tested_kinetic E c Z δ N k a J hj hs.1 hsr hu chart
  obtain ⟨hsmooth, hcp, hsupp, hzero⟩ := test_good k a Z hf
  have inside : tsupport (test k a Z f) ⊆ ball 0 (greenInjectivityRadius S) :=
    hsupp.trans (ball_subset_ball (hsmall.trans hinj).le)
  obtain ⟨hI, hC, hG⟩ := tested_sources E g c hc δ K hsmooth.continuous hcp inside hzero hF
  obtain ⟨hU, eU⟩ := polar_chart E c Z δ k a hs.1 hf
  have eI := polar k a Z f I hI
  have eC := polar k a Z f C hC
  simp_rw [eqf] at eU eI eC
  have eu : (∫ X, oneHoleResidualAnnularTest k s X • u X) =
      (partialWaveArea k).toReal • ∫ x, test k a Z f x • U x := eU
  have eb : (∫ X, oneHoleResidualAnnularTest k s X • oneHoleResidualJetBase κ b J X) =
      (partialWaveArea k).toReal • ∫ x, test k a Z f x • F x := eF
  have ei : (∫ X, oneHoleResidualAnnularTest k s X • i X) =
      (partialWaveArea k).toReal • ∫ x, test k a Z f x • I x := eI
  have em : (∫ X, oneHoleResidualAnnularTest k s X • m X) =
      (partialWaveArea k).toReal • ∫ x, test k a Z f x • C x := eC
  rw [eu, eb, ei, em]
  exact scaled_graph K E.groundEnergy (partialWaveArea k).toReal (test k a Z f)
    U F I C hU hF hI hC hG

end AnnularResidual

/-- The three original estimates suffice. The physical graph is now supplied
by the fixed-cell equation for each explicit jet. -/
theorem oneHole_uniform_trace_residual_of_physical_sources
    (hJet : oneHole_trace_jet_statement)
    (hIncrement : oneHole_uniform_residual_increment_statement)
    (hCommutator : oneHole_uniform_residual_commutator_seq_statement) :
    oneHole_uniform_trace_residual_statement :=
  oneHole_uniform_trace_residual_of_annular_graph hJet hIncrement hCommutator
    AnnularResidual.annular_graph

end ThermalCrystals.Ground
