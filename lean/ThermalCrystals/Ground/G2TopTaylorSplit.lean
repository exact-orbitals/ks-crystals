import ThermalCrystals.Ground.G2TopFieldProfile
import ThermalCrystals.Ground.G1PhysicalCartesianTaylor

/-! # The physical Taylor split through the critical order on each lower band -/

noncomputable section
open MeasureTheory Metric

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol

open private g1_cartesian_multiplier_split from ThermalCrystals.Ground.G1PhysicalCartesianTaylor

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "ncol" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S ncol

/-- The column A_* before projection. The tail retains the full sharp
increment and each lower band loses the critical Taylor order as well. -/
def g2TopRemainder (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) (c R : Phys) (Z ζ oB δ : ℝ) (d : ℕ) (z : Phys × Phys) : K :=
  let b := fun x => E.firstTagSymbol hN g c R (δ/2) x z.2
  let J₁ := E.twoHolePhysicalSmoothMask c R (2 * δ)
  let W := E.twoHoleWeightMul η c R Z ζ oB 1 0
  let T := E.g2TopFactor η c R Z ζ oB δ
  T (b z.1) (J₁ (W (E.twoHoleGaugedAngularTail hN c R ζ d z))) +
    ∑ e ∈ Finset.range d,
      T (g1CartesianRemainder b (d-e+1) z.1) (J₁ (W (E.g1GaugedBand hN c R ζ e z)))

/-- One monomial acting on the exact secondary-cusp gauged degree band. -/
def g2TopMonomial (hN : 2 ≤ M.q * l ^ 3) (g : GreenLocalRepresentative S E.cell.green)
    (c R : Phys) (ζ δ : ℝ) (y : Phys) (e j : ℕ) (ι : Fin j → Fin 3) (x : Phys) : K :=
  let q := g1CartesianCoeff (fun u => E.firstTagSymbol hN g c R (δ/2) u y) j ι
  peval (monoPoly ι) x • E.twoHolePhysicalSmoothMask c R (8 * δ)
    (spectatorMul' S ncol q (E.g1GaugedBand hN c R ζ e (x,y)))

/-- The exact pre-projection identity. Boundedness of the coefficient
symbols is only needed through degree d and is supplied on the collar. -/
theorem g2_top_taylor_split (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green)
    (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile)
    (c R : Phys) (Z ζ oB : ℝ) {δ : ℝ} (hδ : 0 < δ) (d : ℕ) (x y : Phys)
    (hx : ‖greenProjection S x‖ ≤ (δ/2) / (l : ℝ))
    (hcoeff : ∀ j ≤ d, ∀ ι, BddSymbol
      (g1CartesianCoeff (fun u => E.firstTagSymbol hN g c R (δ/2) u y) j ι)) :
    E.twoHolePhysicalSmoothMask c R (8 * δ)
      (E.twoHoleBMultiplier hN g c R (δ/2) x y (E.twoHoleGaugedColumn hN c R ζ (x,y))) =
    E.g2TopRemainder hN g η c R Z ζ oB δ d (x,y) +
      ∑ e ∈ Finset.range d, ∑ j ∈ Finset.range (d-e+1), ∑ ι : Fin j → Fin 3,
        E.g2TopMonomial hN g c R ζ δ y e j ι x := by
  let b := fun u => E.firstTagSymbol hN g c R (δ/2) u y
  let J₀ := E.twoHolePhysicalSmoothMask c R (8 * δ)
  let J₁ := E.twoHolePhysicalSmoothMask c R (2 * δ)
  let W := E.twoHoleWeightMul η c R Z ζ oB 1 0
  let T := E.g2TopFactor η c R Z ζ oB δ
  let B := fun e => E.g1GaugedBand hN c R ζ e (x,y)
  let U := E.twoHoleGaugedAngularTail hN c R ζ d (x,y)
  let P := E.g2TopMonomial hN g c R ζ δ y
  have hb : BddSymbol (b x) :=
    E.firstTagSymbol_bdd hN g c R (show 0 < δ/2 by positivity) (fun _ => (0,0)) hx y
  have hband (e : ℕ) :
      J₀ (spectatorMul' S ncol (b x) (B e)) =
        T (g1CartesianRemainder b (d-e+1) x) (J₁ (W (B e))) +
          ∑ j ∈ Finset.range (d-e+1), ∑ ι : Fin j → Fin 3, P e j ι x := by
    have hs := @g1_cartesian_multiplier_split (Λ.supercell l hl) ncol b (d-e+1) x hb
      (fun j hj ι => hcoeff j (by omega) ι)
    have hp : T (g1CartesianRemainder b (d-e+1) x) (J₁ (W (B e))) =
        J₀ (spectatorMul' S ncol (g1CartesianRemainder b (d-e+1) x) (B e)) :=
      E.g2_top_factor_cancel η hη c R Z ζ oB hδ _ hs.1 (B e)
    rw [hp, hs.2 (B e), map_add]
    simp only [map_sum, ContinuousLinearMap.map_smul_of_tower, P, g2TopMonomial, J₀, B, b]
  have ht : J₀ (spectatorMul' S ncol (b x) U) = T (b x) (J₁ (W U)) :=
    (E.g2_top_factor_cancel η hη c R Z ζ oB hδ _ hb U).symm
  rw [E.g1_BMultiplier_angular_split hN g c R ζ (δ/2) d (x,y), map_add, map_sum]
  change J₀ (spectatorMul' S ncol (b x) U) +
    (∑ e ∈ Finset.range d, J₀ (spectatorMul' S ncol (b x) (B e))) =
    (T (b x) (J₁ (W U)) + ∑ e ∈ Finset.range d,
      T (g1CartesianRemainder b (d-e+1) x) (J₁ (W (B e)))) +
      ∑ e ∈ Finset.range d, ∑ j ∈ Finset.range (d-e+1), ∑ ι : Fin j → Fin 3, P e j ι x
  rw [ht, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg (T (b x) (J₁ (W U)) + ·) (Finset.sum_congr rfl fun e _ => hband e)

end ThermalCrystals.Ground.GroundCell
