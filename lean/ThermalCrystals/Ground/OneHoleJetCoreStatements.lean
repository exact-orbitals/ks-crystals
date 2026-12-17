import ThermalCrystals.Ground.OneHoleTraceFormStatements

/-! # Lifted regularity of the inner one-hole profile

`oneHole_lifted_regularity_statement` is the analytic core of the one-hole trace jet
(`oneHole_trace_jet_statement`). It asks for an `H^{k+4}` jet of the inner lifted profile
`oneHoleInnerLiftedProfile` on `PartialWaveSpace k = ℝ^{2k+3}` with a radial base, and for the
smooth-masked levels of order at most `k + 3` to lie in the one-hole form domain with integrable
hole form bounded above. The constants are uniform in the supercell, the state and the angular
component.

`OneHoleJetTop` derives `oneHole_trace_jet_statement` from this statement, the form realization
`oneHole_shifted_form_realization_statement` and the jet lift
`oneHole_ambient_jet_lift_statement`.
-/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

/-- `H^{k+4}` regularity of the inner lifted profile with form-domain control of the
smooth-masked levels through order `k + 3`. -/
def oneHole_lifted_regularity_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (r_lift C_K C_F : ℝ) (L₀ : ℕ),
        0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C_K ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          let S := Λ.supercell l hl
          let n := spectators M l
          let receiver := Transport.cellPoint S c
          let b := oneHoleSmoothMask S n receiver (δ / (l : ℝ))
          ∃ J : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n,
            IsHilbertSobolevJet (k + 4) J ∧
            (∃ V : ℝ → ColumnSpace S n,
              J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖) ∧
            (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
              J [] X = oneHoleInnerLiftedProfile E c Z δ k a X) ∧
            hilbertJetNormSq J (k + 4) ≤ C_K ∧
            ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
              (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
                OneHoleFormDomain receiver (δ / (l : ℝ)) (b (J w X))) ∧
              Integrable (fun X => Transport.holeForm E receiver (b (J w X)))
                (volume : Measure (PartialWaveSpace k)) ∧
              (∫ X : PartialWaveSpace k, Transport.holeForm E receiver (b (J w X))) ≤ C_F

end ThermalCrystals.Ground
