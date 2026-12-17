import ThermalCrystals.Ground.TheoremJTestedEqLiftPolar
import ThermalCrystals.Ground.G1PhysicalT2Band

/-! # Read the padded W1 base on the lift chart from 2B (`twoHole_conormal_tail_2B_statement`) -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary ColumnEngine Transport

open private g1_local_y_jet_sub from ThermalCrystals.Ground.G1PhysicalT2Band

private theorem g1_coeff_of_sphere_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (d : ℕ) (a : Fin (2*d+1))
    (u : Phys → H) (r : ℝ) (A : Fin (2*d+1) → H)
    (h : ∀ θ : sphere (0 : Phys) 1, u (r • (θ : Phys)) = ∑ j, Yk ⟨d,j⟩ θ • A j) :
    angCoeff ⟨d,a⟩ u r = A a := by
  have extract := integral_Yk_smul_sum ⟨d,a⟩ d A
  refine Eq.trans ?_ (extract.trans ?_)
  · unfold angCoeff
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
      congrArg (fun b : H => Yk ⟨d,a⟩ θ • b) (h θ))
  · simp

private theorem g1_lift_scalars {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : H →L[ℝ] H) (p q b : ℝ) (v : H) :
    Real.exp p • (b • T (Real.exp q • v)) = T (Real.exp (p+q) • (b • v)) := by
  simp only [map_smul, Real.exp_add, mul_smul]
  exact congrArg (fun w : H => Real.exp p • w) (smul_comm b (Real.exp q) (T v))

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S (M.q * l ^ 3 - 2)

/-- The degree lift of the actual gauged band commutes with a fixed bounded
spectator map. The sphere slice is a finite spherical-harmonic sum, so the
identity does not require an integrability premise about a representative. -/
theorem g1_gaugedBand_degreeLift_eq_mode (hN : 2 ≤ M.q * l ^ 3)
    (c R : Phys) (Z ζ : ℝ) (d : ℕ) (a : Fin (2 * d + 1)) (T : K →L[ℂ] K)
    (z : PartialWaveSpace d × Phys) (hz : 0 < ‖z.1‖) :
    Real.exp (twoHoleKappa Z d * ‖z.1‖) •
      AxisBootstrap.degreeLift d a (fun p => T (E.g1GaugedBand hN c R ζ d p)) z =
    T (E.twoHoleLiftedMode hN c R Z ζ d a z) := by
  let F : Phys → K := fun x => E.twoHoleChartColumn hN c R (x,z.2)
  let G := Real.exp (ζ * ‖z.2‖)
  let A (j : Fin (2 * d + 1)) := T (G • angCoeff ⟨d,j⟩ F ‖z.1‖)
  have hθ (θ : sphere (0 : Phys) 1) :
      T (E.g1GaugedBand hN c R ζ d (‖z.1‖ • (θ : Phys),z.2)) =
        ∑ j, Yk ⟨d,j⟩ θ • A j := by
    change T (G • partialWave d F (‖z.1‖ • (θ : Phys))) = _
    rw [partialWave_smul_sphere d F hz]
    simp only [Finset.smul_sum, map_sum, A, T.map_smul_of_tower, smul_comm G]
  have hA := g1_coeff_of_sphere_sum d a (fun x => T (E.g1GaugedBand hN c R ζ d (x,z.2)))
    ‖z.1‖ A hθ
  let p := twoHoleKappa Z d * ‖z.1‖
  let b := ‖z.1‖⁻¹ ^ d
  exact (congrArg (fun v : K => Real.exp p • (b • v)) hA).trans
    (g1_lift_scalars (T.restrictScalars ℝ) p (ζ * ‖z.2‖) b (angCoeff ⟨d,a⟩ F ‖z.1‖))

end ThermalCrystals.Ground.GroundCell
