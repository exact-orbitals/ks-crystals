import ThermalCrystals.Ground.TaggedGraph
import ThermalCrystals.Ground.TwoHoleMultiplierIMS
import ThermalCrystals.SharedCountCalibratedForm

/-! # Occupied IMS before the tag–spectator split

The ground equation is tested against the square of the actual configuration
gate, using its physical (H^1) eigen-form pairing. The gate need not
be symmetric across the selected tag and all spectators. The localization
loss sums over every particle variable.
-/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Ground

open PhysicalBoundary GateKinetic

/-- The original occupied level, localized by any real configuration gate with
continuous first derivatives, pays exactly the full configuration IMS loss. -/
theorem GroundCell.occupied_configuration_ims {Λ : Lattice} {M : NeutralMotif Λ}
    {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) {k : ℕ} (hk : E.weight k ≠ 0)
    {g : Rep (M.q*l^3)} (D : FirstDerivatives (Λ.supercell l hl) g) :
    let S := Λ.supercell l hl
    let V := coulomb M l hl E.cell.green
    let u := E.cell.ψ k
    let w := mult S g u
    Integrable (fun x => conj (w x) * ((V x : ℂ) * w x)) (fermionConfigMeasure S (M.q*l^3)) ∧
      (formPair S V w w).re - E.groundEnergy * ‖w‖ ^ 2 =
        (1/2 : ℝ) * ∑ i, ∑ j, ‖mult S (D.d i j) u‖ ^ 2 := by
  intro S V u w
  let t := mult S g w
  have hu : sectorMemH1 S u := (E.cell.graph k).memH1
  have hw : sectorMemH1 S w := (D.mult_H1 u hu).1
  have ht : sectorMemH1 S t := (D.mult_H1 w hw).1
  obtain ⟨hi, he⟩ := E.cell.eigen_form t ht k
  have hpot : (fun x => conj (t x) * ((V x : ℂ) * u x)) =ᵐ[fermionConfigMeasure S (M.q*l^3)]
      fun x => conj (w x) * ((V x : ℂ) * w x) := by
    filter_upwards [mult_ae S g w, mult_ae S g u] with x hx hy
    change t x = _ at hx
    rw [hx, hy, map_mul, map_mul, Complex.conj_ofReal]
    ring
  refine ⟨hi.congr hpot, ?_⟩
  have hinner : inner ℂ t u = (‖w‖ ^ 2 : ℝ) := by
    rw [show t = mult S g w from rfl, mult_symm]
    change inner ℂ w w = _
    exact (inner_self_eq_norm_sq_to_K w).trans (Complex.ofReal_pow _ _).symm
  have hreal : (formPair S V t u).re = E.groundEnergy * ‖w‖ ^ 2 := by
    rw [he, E.energy_eq_groundEnergy hk, hinner, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hkin : (sectorKin S w w).re = (sectorKin S t u).re +
      (1/2 : ℝ) * ∑ i, ∑ j, ‖mult S (D.d i j) u‖ ^ 2 := by
    have H := D.ims u hu
    change _ = (sectorKin S u t).re + _ at H
    rwa [← sectorKin_conj S u t, Complex.conj_re]
  unfold formPair at hreal ⊢
  rw [integral_congr_ae hpot, Complex.add_re] at hreal
  rw [Complex.add_re, hkin, ← hreal]
  ring

end ThermalCrystals.Ground
