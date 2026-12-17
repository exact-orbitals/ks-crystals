import ThermalCrystals.Ground.OneHoleJetRowJets
import ThermalCrystals.Ground.OneHoleJetIncrementSplitRep
import ThermalCrystals.Ground.OneHoleJetIncrementSplitAngular

/-! # The regular part of the one-hole lifted forcing

The shift is the shift of the exterior realization plus the nuclear
constant at the receiver. The difference of regular forms contains both
the spectator increment and the negative nuclear increment.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport GateKinetic SpectatorSymbol
open private greenProjection_add greenProjection_zero from ThermalCrystals.GreenLocalRepresentative
open private GroundCell.measurable_regularPotential from ThermalCrystals.Ground.OneHoleJetRowJets
open private integrable_oneHole_potential_pair from ThermalCrystals.Ground.OneHoleExteriorForm

section Cell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

private theorem oneHole_lift_potential_sub (g : GreenLocalRepresentative S E.cell.green)
    (c x : Phys) (q : SectorConfig n) :
    let z := cellPoint S c
    let Z := twoHoleSiteCharge M l hl z
    E.oneHoleRegularPotential g z Z x q - E.oneHoleRegularPotential g z Z 0 q =
      oneHoleResidualIncrement E g c x q := by
  intro z Z
  have hx : cellPoint S (c + x) = cellPoint S c + greenProjection S x := cellPoint_add S c x
  rw [E.oneHoleRegularPotential_eq_nuclearPart, E.oneHoleRegularPotential_eq_nuclearPart]
  simp only [oneHoleResidualIncrement, holeCoulomb, hx, greenProjection_zero, add_zero, z]
  ring

/-- Evaluate the frozen form against an exterior test. Only the test needs
the target support. The cut column may use the wider padded chart. -/
theorem oneHole_lift_form_pair (g : GreenLocalRepresentative S E.cell.green)
    (c x : Phys) (width shift : ℝ)
    (Q : E.OneHoleShiftedExteriorForm g (cellPoint S c) width shift)
    (a f : Q.Carrier) (rep : Rep n)
    (target : ℝ) (support : OneHoleFormDomain (cellPoint S c) target (Q.evaluation a))
    (clear : ∀ p : ColumnIndex n, p ∈ oneHoleSupport (cellPoint S c) target n →
      oneHoleResidualIncrement E g c x p.2.2 = rep p.2.2) :
    let z := cellPoint S c
    let Z := twoHoleSiteCharge M l hl z
    let κ := shift + oneHoleNuclearPart M l hl g z 0
    E.oneHoleRegularFormPair g z Z x (Q.evaluation a) (Q.evaluation f) =
      inner ℂ a f - inner ℂ (Q.evaluation a)
        ((κ : ℂ) • Q.evaluation f - columnMult S rep (Q.evaluation f)) := by
  intro z Z κ
  let w := Q.evaluation a
  let v := Q.evaluation f
  let V := fun (y : Phys) (p : ColumnIndex n) => E.oneHoleRegularPotential g z Z y p.2.2
  let pair := fun (y : Phys) (p : ColumnIndex n) => (V y p : ℂ) * (conj (w p) * v p)
  have hi (y : Phys) : Integrable (pair y) (columnMeasure S n) :=
    integrable_oneHole_potential_pair (V y) (GroundCell.measurable_regularPotential E g z Z y) w v
      (E.integrable_oneHoleRegularPotential g z width Z y (Q.evaluation_mem a))
      (E.integrable_oneHoleRegularPotential g z width Z y (Q.evaluation_mem f))
  have inc : (∫ p, pair x p ∂columnMeasure S n) - (∫ p, pair 0 p ∂columnMeasure S n) =
      inner ℂ w (columnMult S rep v) := by
    rw [← integral_sub (hi x) (hi 0), L2.inner_def]
    apply integral_congr_ae
    filter_upwards [support.exterior, columnMult_ae rep v] with p hp ht
    rw [ht, RCLike.inner_apply]
    dsimp only [pair]
    by_cases h : p ∈ oneHoleSupport z target n
    · have sub : V x p - V 0 p = rep p.2.2 :=
        (oneHole_lift_potential_sub E g c x p.2.2).trans (clear p h)
      rw [← sub, Complex.ofReal_sub]
      ring
    · have hw : w p = 0 := hp h
      simp [hw]
  have frozen : inner ℂ a f = oneHoleKineticPair w v + (∫ p, pair 0 p ∂columnMeasure S n) +
      (κ : ℂ) * inner ℂ w v := Q.represents a f
  change oneHoleKineticPair w v + (∫ p, pair x p ∂columnMeasure S n) =
    inner ℂ a f - inner ℂ w ((κ : ℂ) • v - columnMult S rep v)
  rw [frozen, inner_sub_right, inner_smul_right, ← inc]
  ring

end Cell

/-- The support excludes spectators up to twice the mask width. Keep the
factor of two to cover the half-width mask on the original observation ball. -/
theorem oneHole_lift_clear_increment_of_fit {Λ : Lattice} (M : NeutralMotif Λ)
    (c : Phys) {ρ_c Z δ : ℝ} (hc : OneHoleCentre M c ρ_c Z)
    (η : NeutralSmear) {ρ r_obs : ℝ} (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (hfit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < 2 * δ) (hclear : r_obs + 2 * ρ ≤ 4 * ρ_c) :
    ∃ L₀ : ℕ, ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl)
      (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (x : Phys),
      ‖x‖ < r_obs + ρ → ∀ p : ColumnIndex (spectators M l),
      p ∈ oneHoleSupport (cellPoint (Λ.supercell l hl) c) (δ / (l : ℝ)) (spectators M l) →
      oneHoleResidualIncrement E g c x p.2.2 = E.oneHoleIncrementRep η hη c x p.2.2 := by
  have hρ := hη.radius_pos
  obtain ⟨L, inj⟩ := exists_supercell_injectivity_gt Λ (r_obs + ρ)
  refine ⟨L, fun l hl hL E g x hx p hp => ?_⟩
  have hinj := inj l hl hL
  have hi : ρ < greenInjectivityRadius (Λ.supercell l hl) := by linarith
  rw [oneHoleResidualIncrement_eq_oneTag]
  refine oneHoleJet_increment_eq_regularTag M l hl E.cell.green_eq g η hη hi
    (greenProjection (Λ.supercell l hl) c) p.2.2 hinj.le (by linarith) ?_ ?_ x hx
  · intro y hy i
    have ex : dist (c + y) c ≤ r_obs + ρ := by simpa [dist_eq_norm] using hy.le
    have fit : ‖toCoordCLM Λ‖ * ((r_obs + ρ) + ρ) < 2 * δ := by
      rw [show (r_obs + ρ) + ρ = r_obs + 2 * ρ by ring]
      exact hfit
    have h := oneHoleSupport_excludes_packet hl ex fit hp i
    rwa [greenProjection_add] at h
  · intro y hy j t hne
    have h := twoHole_nuclear_clearance M l hl (c := c) (x := y) (r := ρ) hc.separated
      (by linarith) j t hne
    rwa [greenProjection_add] at h

end ThermalCrystals.Ground
