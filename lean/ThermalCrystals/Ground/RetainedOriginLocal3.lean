import ThermalCrystals.Ground.SelectedOriginLocal3
import ThermalCrystals.Ground.RetainedExtractionLocal

/-! One Green family, one leading subsequence and arbitrarily small observation balls. -/
noncomputable section
set_option autoImplicit false
open Filter
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "Z" => centreCharge M c

/-- The leading contrast, both lower K rows, the retained graph tests and
the obstruction at the origin hold along the same strictly increasing map. -/
theorem retained_origin (jet : oneHole_trace_jet_statement)
    (h4 : oneHole_nuclear_chart_regularity_statement)
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    (base : GroundCell.SmearBaseCap Λ) (moving : GroundCell.SmearMovingMass Λ)
    (late : LateTestInput M) :
    ∃ sMax > (0 : ℝ), ∀ s : ℝ, 0 < s → s ≤ sMax → ∃ a > (0 : ℝ),
    ∀ green : T.TestGreen,
      ∃ ρ > (0 : ℝ), ∃ b : Fin (2*T.q+1), ∃ i : Fin 3, ∃ ε > (0 : ℝ),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ n, ε ≤ ‖(T.seq.ensemble (φ n)).twoHolePhysicalSmoothMask c R (32*s)
          ((T.seq.ensemble (φ n)).twoHoleNormingVector (T.two (φ n)) (green (φ n)) c R Z
            (M.charge T.p.1) s T.q b i)‖) ∧
        (∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ T.q, ∀ (a : Fin (2*d+1)) (y : Phys), ‖y‖ < ρ →
          let E := T.seq.ensemble (φ n)
          let V := E.twoHoleSecondTrace (T.two (φ n)) c R Z (M.charge T.p.1) s d a y
          ‖E.twoHolePhysicalSmoothMask c R (2*s) V‖ ≤ η ∧
          ‖E.twoHolePhysicalSmoothMask c R (8*s) V‖ ≤ η) ∧
            ∀ (η : NeutralSmear) {t : ℝ} (hη : GreenSmear t η.profile), t ≤ a →
            ∀ r : ℝ, r < a →
            ∃ β > (0 : ℝ), β ≤ s/2 ∧ ∃ C ≥ (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ τ > (0 : ℝ),
            ∃ U ≥ (0 : ℝ), ∃ Ξ : ∀ n, T.TestColumn (φ n),
              (∀ᶠ n in atTop, T.testAt green η hη r s ε β C K τ U b i (φ n) (Ξ n)) ∧
              T.testRead green s ε U b i φ Ξ ∧
              ∀ cap > (0 : ℝ), ∃ u h : ℝ, 0 < u ∧ 0 < h ∧ u ≤ h ∧ h ≤ cap ∧
                ∀ {L : ℝ} (D : TheoremJLimitData T.q Z (M.charge T.p.1) L),
                  (∃ᶠ n in atTop, T.smearedOrigin green s b i φ Ξ u h n ≤ (D.u i).re + ε^2/16) → False := by
  obtain ⟨s₁,h₁,pick⟩ := T.retained_extraction jet h4
  obtain ⟨s₂,h₂,select⟩ := T.selected_origin jet h4 hW hI base moving late
  refine ⟨min s₁ s₂,lt_min h₁ h₂,?_⟩
  intro s hs small
  obtain ⟨a,ha,probe⟩ := select s hs (small.trans (min_le_right _ _))
  refine ⟨a,ha,?_⟩
  intro green
  obtain ⟨ρ,hρ,b,i,ε,hε,φ,mono,lead,low⟩ := pick s hs (small.trans (min_le_left _ _)) green
  refine ⟨ρ,hρ,b,i,ε,hε,φ,mono,lead,low,?_⟩
  intro η t hη ht r hr
  exact probe η hη ht r hr green b i hε mono lead

end ThermalCrystals.Ground.CFinalGDRetained
