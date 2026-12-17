import ThermalCrystals.Ground.G1PhysicalT2BandStatements
import ThermalCrystals.Ground.GenericAngularPolynomial

/-! # Subcritical Taylor selection for the physical two-hole source -/

noncomputable section
open MeasureTheory Metric Set
open scoped Topology

namespace ThermalCrystals.Ground.GroundCell
open ColumnEngine

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)

local notation "K" => ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- Remove all subcritical Taylor terms from the coefficient of the actual
weighted G1 source. The supplied sphere decomposition can be a.e.; each
finite Taylor summand is integrable without any arbitrary sphere
representative of the low band. This step neither constructs the scalar
Taylor expansions nor assumes the weak Leibniz step. -/
def g1_weightedSource_angCoeff_eq_remainder_statement : Prop :=
  ∀ {ι : Type*} (f : Finset ι)
    (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ o δ : ℝ) (w : TwoHoleWeightW1) (i : ℕ)
    (e : SphIdx) (y : Phys) {r : ℝ} (_hr : 0 < r)
    (j d : ι → ℕ) (P : ι → Poly3) (A : ι → K →L[ℂ] K)
    (_hP : ∀ f' ∈ f, (P f').IsHomogeneous (j f')) (_hsmall : ∀ f' ∈ f, j f' + d f' < e.1)
    (rem : Phys → K)
    (_hrm : Integrable (fun ω : sphere (0 : Phys) 1 => Yk e ω • rem (r • (ω : Phys))) sphMeasure),
    let B := fun x : Phys => E.twoHoleDepthSmoothMask c R δ i
      (E.twoHoleWeightW1Mul η c R Z ζ o w
        (E.twoHoleBMultiplier hN g c R (δ / 2) x y (E.twoHoleGaugedColumn hN c R ζ (x, y))))
    (∀ᵐ ω : sphere (0 : Phys) 1 ∂sphMeasure,
      B (r • (ω : Phys)) = rem (r • (ω : Phys)) +
        ∑ i' ∈ f, peval (P i') (r • (ω : Phys)) •
          A i' (E.g1GaugedBand hN c R ζ (d i') (r • (ω : Phys), y))) →
    angCoeff e B r = angCoeff e rem r

end ThermalCrystals.Ground.GroundCell
