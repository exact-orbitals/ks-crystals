import ThermalCrystals.Ground.OneHoleFrozenForm
import ThermalCrystals.Ground.NormingExteriorFormHilbert

/-! # Form-domain inputs to the one-hole harmonic trace reduction -/

noncomputable section

open MeasureTheory Metric Set

namespace ThermalCrystals.Ground

/-- Hilbert realization of the frozen exterior form with the same diagonal shift as the harmonic trace asymptotics statement.
The nuclear constant restores the difference in
`GroundCell.oneHoleRegularForm_zero_eq_holeForm`. -/
abbrev GroundCell.OneHoleShiftedExteriorForm {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (receiver : Cell) (width shift : ℝ) :=
  NormingFormRealization.{0, 0} (ColumnSpace (Λ.supercell l hl) (spectators M l))
    {v | OneHoleFormDomain receiver width v}
    (E.oneHoleShiftedFormPair g receiver
      (shift + oneHoleNuclearPart M l hl g receiver 0) 0)

/-- Realize the one-hole form uniformly in the shift and the supercell threshold.
The equivalence with the exterior graph norm may depend on the fixed cell. -/
def oneHole_shifted_form_realization_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (δ : ℝ), 0 < δ →
    ∃ (shift₀ : ℝ) (L₀ : ℕ), 0 ≤ shift₀ ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (shift : ℝ), shift₀ ≤ shift →
          Nonempty (E.OneHoleShiftedExteriorForm g
            (Transport.cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) shift)

/-- Lift an ambient jet through a measurable injective inclusion when the inverse images
of each level belong to the form space almost everywhere and have integrable squared norms. -/
def oneHole_ambient_jet_lift_statement : Prop :=
  ∀ (n p : ℕ) (Q K : Type)
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [MeasurableSpace K] [BorelSpace K]
    (I : Q →L[ℝ] K) (hI : MeasurableEmbedding I),
    ∀ (J : List (Fin n) → EuclideanSpace ℝ (Fin n) → K),
      IsHilbertSobolevJet p J →
      (∀ w : List (Fin n), w.length ≤ p →
        ∀ᵐ X ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), J w X ∈ range I) →
      (∀ w : List (Fin n), w.length ≤ p →
        Integrable (fun X => ‖hI.invFun (J w X)‖ ^ 2)
          (volume : Measure (EuclideanSpace ℝ (Fin n)))) →
      let JQ := fun w X => hI.invFun (J w X)
      IsHilbertSobolevJet p JQ ∧
        ∀ w : List (Fin n), w.length ≤ p →
          (fun X => I (JQ w X)) =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))] J w

/-- Jet input for the harmonic trace asymptotics statement. The shift and energy bound are uniform in the
supercell, state and angular component. Exterior support and integrability are
required for the jet of the radially localized masked profile. -/
def oneHole_trace_jet_statement : Prop :=
  ∀ {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (ρ_c Z δ : ℝ),
    OneHoleCentre M c ρ_c Z → 0 < δ → ∀ k : ℕ,
      ∃ (r_lift C_K C_Q C_H : ℝ) (L₀ : ℕ),
        0 < r_lift ∧ r_lift ≤ ρ_c ∧ 0 ≤ C_K ∧ 0 ≤ C_Q ∧ 0 ≤ C_H ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
          let S := Λ.supercell l hl
          let n := spectators M l
          let receiver := Transport.cellPoint S c
          let z := oneHoleMaskedTrace E c Z δ k a
          ‖z‖ ^ 2 ≤ C_K ∧ SpectatorFormDomain E receiver z ∧
          |Transport.holeForm E receiver z| ≤ C_Q ∧
          ∃ J : List (Fin (2 * k + 3)) → PartialWaveSpace k → ColumnSpace S n,
            IsHilbertSobolevJet (k + 4) J ∧
            (∃ V : ℝ → ColumnSpace S n,
              J [] =ᵐ[(volume : Measure (PartialWaveSpace k))] fun X => V ‖X‖) ∧
            (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)), X ∈ ball 0 r_lift →
              J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X) ∧
            hilbertRep (J []) 0 = z ∧ hilbertJetNormSq J (k + 4) ≤ C_K ∧
            ∀ w : List (Fin (2 * k + 3)), w.length ≤ k + 3 →
              let energy (X : PartialWaveSpace k) :=
                Transport.holeForm E receiver (J w X) + C_H * ‖J w X‖ ^ 2
              (∀ᵐ X ∂(volume : Measure (PartialWaveSpace k)),
                OneHoleFormDomain receiver (δ / (l : ℝ)) (J w X)) ∧
              Integrable energy (volume : Measure (PartialWaveSpace k)) ∧
              (∫ X : PartialWaveSpace k, energy X) ≤ C_Q

end ThermalCrystals.Ground
