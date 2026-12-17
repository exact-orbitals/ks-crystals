import ThermalCrystals.ClampedChargePeriodicity
import ThermalCrystals.GibbsPoissonEnergy

/-! # Extensive smooth Coulomb energy of the actual clamped nuclear motif -/
noncomputable section
open MeasureTheory
open scoped Laplacian ENNReal
namespace ThermalCrystals.PhysicalBoundary

private theorem mean_zero (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    (∫ θ, smearedPotential S G η X θ ∂μcell) = 0 := by
  have h := smearedPotential_mean_zero S hG η X
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ S.vol from abs_nonneg _),
    smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (abs_ne_zero.mpr S.det_ne_zero)

/-- The mean-zero Coulomb potential of the smeared clamped nuclei is the
primitive potential pulled back to the supercell. Both kernels may be
any representatives satisfying the physical periodic Green law. -/
theorem clamped_potential_fold {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    (l : ℕ) (hl : 1 ≤ l) {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (h₁ : IsPeriodicGreen Λ G₁) :
    let S := Λ.supercell l hl
    smearedPotential S G η (clampedCharges M l hl) =
      fun θ => smearedPotential Λ G₁ η (motifCharges M) (l • θ) := by
  intro S
  let X := clampedCharges M l hl
  let x := motifCharges M
  let ρ := smearedCharge Λ η x
  let p := smearedPotential Λ G₁ η x
  have hr : smearedCharge S η X = fun θ => ρ (l • θ) := clamped_charge_fold M η l hl
  have hc : Continuous ρ := continuous_of_isSmoothCell (smearedCharge_smooth Λ η x)
  have hp : IsSmoothCell p := smearedPotential_contDiff Λ h₁ η x
  apply smooth_poisson_unique S (smearedPotential_contDiff S hG η X) (smooth_fold l hp)
  · rw [integral_fold l hl (continuous_of_isSmoothCell hp), mean_zero S hG, mean_zero Λ h₁]
  · intro v
    rw [primitive_lift_fold Λ l hl p, smearedPoisson_centered hG η X, smearedPoisson_centered h₁ η x,
      hr, primitive_lift_fold Λ l hl ρ, integral_fold l hl hc]

/-- The smooth clamped pairing, including its nuclear self terms, is
exactly the number of primitive cells times the primitive pairing. -/
theorem clamped_coulomb_extensive {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    (l : ℕ) (hl : 1 ≤ l) {G G₁ : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (h₁ : IsPeriodicGreen Λ G₁) :
    let S := Λ.supercell l hl
    let X := clampedCharges M l hl
    let x := motifCharges M
    (∫ θ, smearedCharge S η X θ * smearedPotential S G η X θ ∂cellMeasure S) =
      (l : ℝ)^3 * ∫ θ, smearedCharge Λ η x θ * smearedPotential Λ G₁ η x θ ∂cellMeasure Λ := by
  intro S X x
  let f := fun θ => smearedCharge Λ η x θ * smearedPotential Λ G₁ η x θ
  have hc : Continuous f := (continuous_of_isSmoothCell (smearedCharge_smooth Λ η x)).mul
    (continuous_of_isSmoothCell (smearedPotential_contDiff Λ h₁ η x))
  have hr : smearedCharge S η X = fun θ => smearedCharge Λ η x (l • θ) := clamped_charge_fold M η l hl
  have hp : smearedPotential S G η X = fun θ => smearedPotential Λ G₁ η x (l • θ) :=
    clamped_potential_fold M η l hl hG h₁
  rw [hr, hp]
  change (∫ θ, f (l • θ) ∂cellMeasure S) = (l : ℝ)^3 * ∫ θ, f θ ∂cellMeasure Λ
  simp only [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ S.vol from abs_nonneg _),
    ENNReal.toReal_ofReal (show 0 ≤ Λ.vol from abs_nonneg _), smul_eq_mul, integral_fold l hl hc]
  rw [supercell_volume]
  ring

/-- The three smooth terms that contain at least one electronic source. The
electronic diagonal is still present. -/
def electronicPairing (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (n e : List (ℝ × Cell)) : ℝ :=
  ∫ θ, smearedCharge S η e θ * smearedPotential S G η n θ +
    smearedCharge S η n θ * smearedPotential S G η e θ +
    smearedCharge S η e θ * smearedPotential S G η e θ ∂cellMeasure S

/-- Configuration by configuration, removing the same extensive clamped term
from the actual Gibbs field leaves exactly the electronic pairing. -/
theorem GibbsCell.field_energy_split {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ}
    {hl : 1 ≤ l} (B : GibbsCell M β l hl) (η : NeutralSmear) {G₁ : Cell → ℝ}
    (h₁ : IsPeriodicGreen Λ G₁) (x : SectorConfig (M.q * l^3)) :
    let S := Λ.supercell l hl
    let n := clampedCharges M l hl
    let e := List.ofFn (fun i => ((-1 : ℝ), (x i).1))
    let u := motifCharges M
    (∫ θ, ‖neutralField S B.green η (chargeList M hl x) θ‖^2 ∂cellMeasure S) =
      4 * Real.pi * ((l : ℝ)^3 * (∫ θ, smearedCharge Λ η u θ * smearedPotential Λ G₁ η u θ ∂cellMeasure Λ) +
        electronicPairing S B.green η n e) := by
  intro S n e u
  let ρ := smearedCharge S η
  let p := smearedPotential S B.green η
  have hi (a b : List (ℝ × Cell)) : Integrable (fun θ => ρ a θ * p b θ) (cellMeasure S) :=
    ((continuous_of_isSmoothCell (smearedCharge_smooth S η a)).mul
      (continuous_of_isSmoothCell (smearedPotential_contDiff S B.green_eq η b))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [B.dirichletFieldEnergy η x, ← clamped_coulomb_extensive M η l hl B.green_eq h₁]
  congr 1
  have hx : chargeList M hl x = n ++ e := rfl
  rw [hx, smearedCharge_append, smearedPotential_append _ B.green_eq, electronicPairing]
  refine Eq.trans ?_ (integral_add (hi n n) (((hi e n).add (hi n e)).add (hi e e)))
  apply integral_congr_ae
  filter_upwards with θ
  change (ρ n θ + ρ e θ) * (p n θ + p e θ) =
    ρ n θ * p n θ + (ρ e θ * p n θ + ρ n θ * p e θ + ρ e θ * p e θ)
  ring

end ThermalCrystals.PhysicalBoundary
