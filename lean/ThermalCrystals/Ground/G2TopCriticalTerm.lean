import ThermalCrystals.Ground.G2TopFieldProfile
import ThermalCrystals.Ground.G1PhysicalCartesianTaylor
import ThermalCrystals.Ground.LiftedSourceCoupling

/-! # Critical monomial of the once-gated physical source -/

noncomputable section
open MeasureTheory Metric
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

open private g1_physical_cartesian_coeff_bdd from ThermalCrystals.Ground.G1PhysicalCartesianTaylor

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S ncol

/-- One critical Taylor monomial in (6), expressed using the lower modes
at the same radius. The coefficient includes its factorial and sharp
support. The choice of observation radius on the right is arbitrary. -/
theorem g2_top_critical_term (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ o : ℝ) {δ t D : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : t + ρ ≤ D) (inj : max t ρ < greenInjectivityRadius S)
    (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ) (he : e < d) (ι : Fin (d-e) → Fin 3)
    (z : PartialWaveSpace e × Phys) (hz : 0 < ‖z.1‖)
    (hPair : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) (R - c + z.2)) :
    let q := g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x z.2) (d-e) ι
    let J₀ := E.twoHolePhysicalSmoothMask c R (8 * δ)
    let J₁ := E.twoHolePhysicalSmoothMask c R (2 * δ)
    let W := E.twoHoleWeightW1Mul η c R Z ζ o .field
    let T := E.g2TopFactor η c R Z ζ o δ q
    let C (β : Fin (2 * e + 1)) : ℝ :=
      (∫ θ : sphere (0 : Phys) 1, Yk ⟨d,a⟩ θ * peval (monoPoly ι) θ * Yk ⟨e,β⟩ θ ∂sphMeasure);
    -(Real.exp (twoHoleKappa Z d * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) •
      angCoeff ⟨d,a⟩ (fun x => peval (monoPoly ι) x •
        J₀ (spectatorMul' S ncol q (E.g1GaugedBand hN c R ζ e (x,z.2)))) ‖z.1‖ =
    Real.exp ((twoHoleKappa Z d - twoHoleKappa Z e) * ‖z.1‖) •
      (-(∑ β, C β • T (J₁ (W (E.twoHoleLiftedMode hN c R Z ζ e β z))))) := by
  intro q J₀ J₁ W T C
  have hq : BddSymbol q :=
    g1_physical_cartesian_coeff_bdd E hN g η hη c R z.2 ht fit sep clear inj hPair (d-e) ι
  let F := fun x => E.twoHoleChartColumn hN c R (x,z.2)
  let B := J₀.comp (spectatorMul' S ncol q)
  let A : K →L[ℂ] K := Real.exp (ζ * ‖z.2‖) • B
  let r := ‖z.1‖
  let H (β : Fin (2 * e + 1)) := A (r⁻¹ ^ e • angCoeff ⟨e,β⟩ F r)
  have hband (x : Phys) :
      J₀ (spectatorMul' S ncol q (E.g1GaugedBand hN c R ζ e (x,z.2))) =
        A (partialWave e F x) := by
    change B (Real.exp (ζ * ‖z.2‖) • partialWave e F x) = _
    exact B.map_smul_of_tower _ _
  have hcrit : r⁻¹ ^ d • angCoeff ⟨d,a⟩
      (fun x => peval (monoPoly ι) x • A (partialWave e F x)) r =
      ∑ β, C β • H β := by
    have hd : d - e + e = d := Nat.sub_add_cancel he.le
    calc
      _ = r ^ (d-e+e-d) • ∑ β, C β • H β :=
        @liftedSource_polynomial_coupling_holds K _ _ K _ _ _ (d-e) e (monoPoly ι)
          (monoPoly_isHomogeneous ι) A F ⟨d,a⟩ hd.ge r hz
      _ = _ := by rw [hd, Nat.sub_self, pow_zero, one_smul]
  have hmode (β : Fin (2 * e + 1)) :
      T (J₁ (W (E.twoHoleLiftedMode hN c R Z ζ e β z))) =
        Real.exp (twoHoleKappa Z e * r) • H β := by
    calc
      _ = B (E.twoHoleLiftedMode hN c R Z ζ e β z) :=
        E.g2_top_factor_cancel η hη c R Z ζ o hδ q hq _
      _ = _ := by
        change B (Real.exp (twoHoleKappa Z e * r + ζ * ‖z.2‖) •
          (r⁻¹ ^ e • angCoeff ⟨e,β⟩ F r)) =
          Real.exp (twoHoleKappa Z e * r) •
            (Real.exp (ζ * ‖z.2‖) • B (r⁻¹ ^ e • angCoeff ⟨e,β⟩ F r))
        rw [B.map_smul_of_tower, Real.exp_add, mul_smul]
  have hsum : (∑ β, C β • T (J₁ (W (E.twoHoleLiftedMode hN c R Z ζ e β z)))) =
      Real.exp (twoHoleKappa Z e * r) • ∑ β, C β • H β := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hmode, smul_comm]
  simp_rw [hband]
  rw [neg_smul, mul_smul, hcrit, hsum, smul_neg, smul_smul, ← Real.exp_add]
  rw [show (twoHoleKappa Z d - twoHoleKappa Z e) * ‖z.1‖ + twoHoleKappa Z e * r =
    twoHoleKappa Z d * ‖z.1‖ by dsimp only [r]; ring]

end ThermalCrystals.Ground.GroundCell
