import ThermalCrystals.Ground.G1RungTwoFactor
import ThermalCrystals.Ground.G1PhysicalCartesianTaylor
import ThermalCrystals.Ground.G1PhysicalSubcritical

/-! # Sphere integrability of the literal finite lower sum at depth two -/

noncomputable section
open MeasureTheory Metric Set

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary Transport GateKinetic SpectatorSymbol ColumnEngine
open private g1_cartesian_multiplier_split from ThermalCrystals.Ground.G1PhysicalCartesianTaylor
open private g1_sphere_gaugedBand_continuous from ThermalCrystals.Ground.G1PhysicalSubcritical

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2
local notation "K" => ColumnSpace' S n

/-- The second summand of g1RungTwoPaidSplit, with the same observation
radius and the same field, input mask and output mask. -/
def g1RungTwoPaidLower (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    (c R : Phys) (Z ζ o δ : ℝ) (k : ℕ) (z : Phys × Phys) : K :=
  let b (x : Phys) := E.firstTagSymbol hN g c R (δ/2) x z.2
  let F := E.twoHoleFieldSymbol η c R Z ζ o
  let J := E.twoHolePhysicalSmoothMask c R δ
  let W := E.twoHoleWeightMul η c R Z ζ o 1 0
  let j := twoHoleSmooth (cellPoint S c) (cellPoint S R) ((2 * δ) / (l : ℝ)) n
  let T (q : ColumnIndex' n → ℝ) := spectatorMul' S n (fun p => j p * (q p / F p))
  ∑ d ∈ Finset.range k,
    T (g1CartesianRemainder b (k-d) z.1) (J (W (E.g1GaugedBand hN c R ζ d z)))

/-- On a fixed sphere each band is continuous after paying the multiplier.
This uses no uniform bound on the underlying finite-cell field operator. -/
theorem g1_rungTwo_lower_sphere (hN : 2 ≤ M.q*l^3)
    (g : GreenLocalRepresentative S E.cell.green) (η : NeutralSmear)
    {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (Z ζ o : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (a : Fin (2*k+1)) (y : Phys) {u : ℝ} (hu : 0 < u) :
    let b := fun x => E.firstTagSymbol hN g c R (δ/2) x y
    (∀ ω : sphere (0 : Phys) 1, BddSymbol (b (u • (ω : Phys)))) →
    (∀ j < k, ∀ i, BddSymbol (g1CartesianCoeff b j i)) →
    (Continuous fun ω : sphere (0 : Phys) 1 => spectatorMul' S n (b (u • (ω : Phys)))) →
    Integrable (fun ω : sphere (0 : Phys) 1 => Yk ⟨k,a⟩ ω •
      E.g1RungTwoPaidLower hN g η c R Z ζ o δ k (u • (ω : Phys),y)) sphMeasure := by
  intro b hb coeff hT
  let ray := fun ω : sphere (0 : Phys) 1 => u • (ω : Phys)
  have hray : Continuous ray := continuous_subtype_val.const_smul u
  let J := E.twoHolePhysicalSmoothMask c R (2*δ)
  let B (d : ℕ) (ω : sphere (0 : Phys) 1) := E.g1GaugedBand hN c R ζ d (ray ω,y)
  let P (d : ℕ) (ω : sphere (0 : Phys) 1) :=
    ∑ j ∈ Finset.range (k-d), ∑ i : Fin j → Fin 3,
      peval (monoPoly i) (ray ω) • spectatorMul' S n (g1CartesianCoeff b j i) (B d ω)
  let f (ω : sphere (0 : Phys) 1) := ∑ d ∈ Finset.range k,
    J (spectatorMul' S n (b (ray ω)) (B d ω) - P d ω)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro d _
    have hB : Continuous (B d) := g1_sphere_gaugedBand_continuous E hN c R ζ d y hu
    have hP : Continuous (P d) := by
      apply continuous_finsetSum
      intro j _
      apply continuous_finsetSum
      intro i _
      exact ((continuous_peval (monoPoly i)).comp hray).smul
        ((spectatorMul' S n (g1CartesianCoeff b j i)).continuous.comp hB)
    exact J.continuous.comp ((hT.clm_apply hB).sub hP)
  have hY : Continuous (fun ω : sphere (0 : Phys) 1 => Yk ⟨k,a⟩ ω) :=
    (continuous_Yk ⟨k,a⟩).comp continuous_subtype_val
  refine ((hY.smul hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).congr (.of_forall fun ω => ?_)
  change Yk ⟨k,a⟩ ω • f ω =
    Yk ⟨k,a⟩ ω • E.g1RungTwoPaidLower hN g η c R Z ζ o δ k (u • (ω : Phys),y)
  refine congrArg (Yk ⟨k,a⟩ ω • ·) ?_
  unfold f g1RungTwoPaidLower
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcoeff : ∀ j < k-d, ∀ i, BddSymbol (g1CartesianCoeff b j i) :=
    fun j hj i => coeff j (hj.trans_le (Nat.sub_le _ _)) i
  have hrem : BddSymbol (g1CartesianRemainder b (k-d) (ray ω)) :=
    (@g1_cartesian_multiplier_split S n b (k-d) (ray ω) (hb ω) hcoeff).1
  have hs : spectatorMul' S n (b (ray ω)) (B d ω) =
      spectatorMul' S n (g1CartesianRemainder b (k-d) (ray ω)) (B d ω) + P d ω :=
    (@g1_cartesian_multiplier_split S n b (k-d) (ray ω) (hb ω) hcoeff).2 _
  rw [hs,add_sub_cancel_right]
  exact E.g1_rungTwo_paid_factor_holds η hη c R Z ζ o δ hδ _ hrem (B d ω)

end ThermalCrystals.Ground.GroundCell
