import ThermalCrystals.Ground.TwoHoleTailPhysicalFactorBounds
import ThermalCrystals.Ground.TwoHoleTailPhysicalShiftDom
import ThermalCrystals.Ground.TwoHoleTailPhysicalDriftPad

/-! One shifted graph bound for all cells and small shifts. The radial
derivative constant is the one used by the normalized drift payment. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell

open PhysicalBoundary GateKinetic ColumnEngine TransverseDomain

private theorem radial_unit (h₀ : ℝ) (j : ℕ) (h y : Phys) :
    |driftRadialPadCut h₀ j (y-h)| ≤ 1 :=
  by
    unfold driftRadialPadCut ConormalInteriorStep.variableRadialCut
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _

/-- The two full operators act in the same supported graph norm. -/
abbrev PhysicalRadialGateDom {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {X Y : Cell} {width C α : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g g' : Rep n} (d : FirstDerivatives (Λ.supercell l hl) g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives (Λ.supercell l hl) g')
    (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys) (χ ψ : ℝ → ℝ) (Bd : ℝ) : Prop :=
  ScaledMaskDom (F := ↥(graph (embed (conormalEvaluation Q α) mY)))
    (conormalDriftRadialGateShift Q ha mY d sg hh₀ j h).full
    (conormalDriftRadialGate Q ha mY d' sg' hh₀ (j+1)).full χ ψ Bd

private theorem radial_scaled_dom {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l}
    {Γ : GroundCell M l hl} {hN : M.q*l^3 = n+2}
    {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {X Y : Cell} {width C α : ℝ}
    (Q : Γ.NormingExteriorForm hN gr X Y width C) (ha : 0 < α) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
    {g g' m : Rep n} (d : FirstDerivatives (Λ.supercell l hl) g)
    (sg : ∀ (π : Equiv.Perm (Fin n)) q, g (q ∘ π) = g q)
    (d' : FirstDerivatives (Λ.supercell l hl) g')
    (sg' : ∀ (π : Equiv.Perm (Fin n)) q, g' (q ∘ π) = g' q)
    (dm : FirstDerivatives (Λ.supercell l hl) m)
    (sm : ∀ (π : Equiv.Perm (Fin n)) q, m (q ∘ π) = m q)
    (fac : ∀ z, m z * g' z = g z) (unit : ∀ z, |m z| ≤ 1)
    {Lm : ℝ} (hLm : 0 ≤ Lm) (bound : ∀ z, (∑ a, ∑ i, (dm.d a i z)^2) ≤ Lm)
    {h₀ A : ℝ} (hh₀ : 0 < h₀) (j : ℕ) (h : Phys) (small : ‖h‖ < h₀)
    (derBound : ∀ y i, |cutoffPartial (fun z => driftRadialPadCut h₀ j (z-h)) i y| ≤ A)
    (χ ψ : ℝ → ℝ) (nest : ∀ r, |χ r| ≤ ψ r) :
    PhysicalRadialGateDom Q ha mY d sg d' sg' hh₀ j h χ ψ
      (1 ^ 2 * (4 + Lm) + 6 * (A ^ 2 * α) + 2 * 1 ^ 2) :=
  physical_shift_full_dom Q ha mY d sg d' sg' dm sm fac unit hLm bound
    (fun z => driftRadialPadCut h₀ j (z-h)) (driftRadialPadCut h₀ (j+1))
    (contDiff_shift (radial_pad_smooth hh₀ j).1 h)
    (hasCompactSupport_shift (radial_pad_smooth hh₀ j).2 h)
    (radial_pad_smooth hh₀ (j+1)).1 (radial_pad_smooth hh₀ (j+1)).2
    (radial_pad_shift_margin hh₀ j h small).1 (A := 1) (A' := A) (radial_unit h₀ j h) derBound χ ψ nest

/-- Both the cell threshold and Bd precede the chart, the cutoffs, the
word and the step. There is no cell-dependent choice of a dominating pad. -/
theorem physical_uniform_radial_dom {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (r_obs δg : ℝ) (hδg : 0 < δg)
    (top : ℕ) {α h₀ A : ℝ} (ha : 0 < α) (hh₀ : 0 < h₀)
    (bound : ∀ j ≤ top, ∀ (h y : Phys) (i : Fin 3),
      |cutoffPartial (fun z => driftRadialPadCut h₀ j (z - h)) i y| ≤ A) :
    ∃ Bd ≥ (0:ℝ), ∃ L₀ : ℕ, ∀ l ≥ L₀, ∀ (hl : 1 ≤ l) (Γ : GroundCell M l hl)
      {hN : M.q*l^3 = (M.q*l^3-2)+2}
      {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green} {X Y : Cell} {width C : ℝ}
      (Q : Γ.NormingExteriorForm hN gr X Y width C) {Y₀ : Set Phys} (mY : MeasurableSet Y₀)
      (c R : Phys) (Z ζ p q : ℝ) (χ : ℕ → ℝ → ℝ), (∀ j r, |χ j r| ≤ χ (j+1) r) →
      ∀ (h : Phys), ‖h‖ < h₀ → ∀ j ≤ top,
        let d := fun k : ℕ => Γ.twoHoleGateFirst η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
        let sg := fun k : ℕ => Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs p (q+(k:ℝ)/2) δg k
        PhysicalRadialGateDom Q ha mY (d j) (sg j) (d (j+1)) (sg (j+1)) hh₀ j h
          (χ j) (χ (j+1)) Bd := by
  refine (physical_uniform_rung_factor M η hη r_obs δg hδg top).elim fun Lm src => ?_
  have hLm := src.1
  refine src.2.elim fun L₀ data => ?_
  have pos : 0 ≤ 1 ^ 2 * (4 + Lm) + 6 * (A ^ 2 * α) + 2 * 1 ^ 2 := by positivity
  refine ⟨1 ^ 2 * (4 + Lm) + 6 * (A ^ 2 * α) + 2 * 1 ^ 2, pos, L₀, ?_⟩
  intro l hL hl Γ hN gr X Y width C Q Y₀ mY c R Z ζ p q χ nest h small j hj d sg
  have factor := data l hL hl Γ c R Z ζ p q j hj
  exact radial_scaled_dom Q ha mY (d j) (sg j) (d (j+1)) (sg (j+1))
    (Γ.twoHoleGateFirst η hη c R Z ζ r_obs 0 (-1/2) δg j)
    (Γ.twoHoleGateRep_perm η hη c R Z ζ r_obs 0 (-1/2) δg j)
    factor.1 factor.2.1 hLm factor.2.2 hh₀ j h small (bound j hj h)
    (χ j) (χ (j+1)) (nest j)

end ThermalCrystals.Ground.GroundCell
