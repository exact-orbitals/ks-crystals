import ThermalCrystals.Ground.G2TopProjection
import ThermalCrystals.Ground.G2TopCriticalTerm

/-! # The signed physical source as a remainder and lower radial profiles -/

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

/-- One signed term of the lower profile at positive radius. Write the
physical mode radially so that its ambient dimension is immaterial. -/
def g2TopLowerSlot (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ oL δ : ℝ)
    (d : ℕ) (a : Fin (2 * d + 1)) (e : ℕ) (ι : Fin (d-e) → Fin 3) (r : ℝ) (y : Phys) : K :=
  let q := g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) (d-e) ι
  let T := E.g2TopFactor η c R Z ζ oL δ q
  let J₁ := E.twoHolePhysicalSmoothMask c R (2 * δ)
  let W := E.twoHoleWeightW1Mul η c R Z ζ oL .field
  let C (β : Fin (2 * e + 1)) : ℝ :=
    (∫ θ : sphere (0 : Phys) 1, Yk ⟨d,a⟩ θ * peval (monoPoly ι) θ * Yk ⟨e,β⟩ θ ∂sphMeasure);
  -(∑ β, C β • T (J₁ (W (Real.exp (twoHoleKappa Z e * r + ζ * ‖y‖) •
    E.twoHoleHarmonicCoeff hN c R e β r y))))

/-- Equation (6) on every cleared sphere with integrable raw source.
The conormal field radius oB and the first-lift field radius oL are
independent. This identity includes the degree-zero empty sum. -/
theorem g2_top_source_split (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ oB oL : ℝ) {δ t D : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * (δ / 2))
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖)
    (clear : t + ρ ≤ D) (inj : max t ρ < greenInjectivityRadius S)
    (d : ℕ) (a : Fin (2 * d + 1)) (z : PartialWaveSpace d × Phys) (hz : 0 < ‖z.1‖)
    (hPair : ContDiffAt ℝ ∞ ((Λ.supercell l hl).lift g.value) (R - c + z.2))
    (hx : ∀ θ : sphere (0 : Phys) 1,
      ‖greenProjection S (‖z.1‖ • (θ : Phys))‖ ≤ (δ/2) / (l : ℝ))
    (hf : Integrable (fun θ : sphere (0 : Phys) 1 =>
      E.twoHoleBMultiplier hN g c R (δ/2) (‖z.1‖ • (θ : Phys)) z.2
        (E.twoHoleGaugedColumn hN c R ζ (‖z.1‖ • (θ : Phys),z.2))) sphMeasure) :
    let rem := fun x => E.g2TopRemainder hN g η c R Z ζ oB δ d (x,z.2)
    let slot := E.g2TopLowerSlot hN g η c R Z ζ oL δ d a
    Integrable (fun θ : sphere (0 : Phys) 1 => rem (‖z.1‖ • (θ : Phys))) sphMeasure ∧
    E.twoHolePhysicalSmoothMask c R (8 * δ) (E.twoHoleLiftedSource hN g c R Z ζ (δ/2) d a z) =
      -(Real.exp (twoHoleKappa Z d * ‖z.1‖) * (‖z.1‖⁻¹ ^ d)) • angCoeff ⟨d,a⟩ rem ‖z.1‖ +
      ∑ e ∈ Finset.range d, Real.exp ((twoHoleKappa Z d - twoHoleKappa Z e) * ‖z.1‖) •
        ∑ ι : Fin (d-e) → Fin 3, slot e ι ‖z.1‖ z.2 := by
  intro rem slot
  let P := E.g2TopMonomial hN g c R ζ δ z.2
  let scale := -(Real.exp (twoHoleKappa Z d * ‖z.1‖) * (‖z.1‖⁻¹ ^ d))
  obtain ⟨hi,hproj⟩ := E.g2_top_project_split hN g η hη c R Z ζ oB hδ d a z.2 hz hx
    (fun j _ ι => g1_physical_cartesian_coeff_bdd E hN g η hη c R z.2 ht fit sep clear inj hPair j ι) hf
  have hcrit (e : ℕ) (he : e < d) (ι : Fin (d-e) → Fin 3) :
      scale • angCoeff ⟨d,a⟩ (P e (d-e) ι) ‖z.1‖ =
        Real.exp ((twoHoleKappa Z d - twoHoleKappa Z e) * ‖z.1‖) • slot e ι ‖z.1‖ z.2 := by
    obtain ⟨X,hX⟩ := exists_norm_eq (PartialWaveSpace e) hz.le
    have hp : 0 < ‖X‖ := by rw [hX]; exact hz
    have h := E.g2_top_critical_term hN g η hη c R Z ζ oL hδ ht fit sep clear inj
      d a e he ι (X,z.2) hp hPair
    simp only [twoHoleLiftedMode, hX, scale, slot, g2TopLowerSlot] at h
    exact h
  refine ⟨hi, ?_⟩
  unfold twoHoleLiftedSource
  rw [ContinuousLinearMap.map_smul_of_tower, hproj, smul_add, Finset.smul_sum]
  refine congrArg (scale • angCoeff ⟨d,a⟩ rem ‖z.1‖ + ·) (Finset.sum_congr rfl fun e he => ?_)
  rw [Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ι _ => hcrit e (Finset.mem_range.mp he) ι

end ThermalCrystals.Ground.GroundCell
