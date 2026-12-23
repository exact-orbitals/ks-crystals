module

public import ThermalCrystals.GibbsLocalKinetic
public import ThermalCrystals.GibbsFarField
public import ThermalCrystals.GibbsShortRangeGreenTransfer
public import ThermalCrystals.GibbsPoissonEnergy
public import ThermalCrystals.ElectronCount
public import ThermalCrystals.Ground.SolenoidalFlowVolume

/-!
# Configurations moved by a flow

The local energies that bound the change of the pair energy and of the kinetic energy under a slow
volume-preserving flow. For a spectator configuration `q : Fin n → Cell × Fin 2` on a supercell
torus:

* `electronCharges q`: the electrons as a signed charge list (charge `-1` each);
* `smearEnergy`: the electron-only jellium field energy `E_η(X) = (8π)⁻¹ ∫ |E_X|²`;
* `pairEnergy k`: the unordered pair sum of a kernel `k` (`W_ee` for the Green function);
* `localFieldEnergy`, `localCountSq`, `localPairEnergy`: the local field energy `F_O`, the local integral
  `Q_O` of the squared count and the local short-range pair sum `P_O`;
* `localKinetic`: the local kinetic energy `T_O` of a sector vector.

`LocalFlow` bundles what the comparison assumes of a flow.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

/-! ## Flow hypotheses -/

/-- A trace-free `FlowField` that vanishes outside the ball of radius `R` about `c`,
together with its flow. This is what the comparison assumes of the flow. -/
structure LocalFlow (c : Phys) (R K K₂ : ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys) :
    Prop where
  isField : FlowField v K K₂
  isFlow : IsFlowOf v φ
  traceFree : ∀ x, LinearMap.trace ℝ Phys (fderiv ℝ v x : Phys →ₗ[ℝ] Phys) = 0
  support : ∀ x, R ≤ ‖x - c‖ → v x = 0

/-- The distortion `ε = exp(K|t|) - 1` of the time-`t` flow of a field with `‖Dv‖ ≤ K`. -/
def distortion (K t : ℝ) : ℝ := Real.exp (K * |t|) - 1

/-! ## Local energies of a configuration -/

section Objects

variable {n : ℕ}

/-- The electrons of a configuration as a signed charge list, in the convention of
`Interacting.chargeList` (each electron has charge `-1`). -/
def electronCharges (q : Fin n → Cell × Fin 2) : List (ℝ × Cell) :=
  List.ofFn fun i => ((-1 : ℝ), (q i).1)

/-- The electron-only jellium field energy `E_η(X) = (8π)⁻¹ ∫ |E_X|²` over the supercell torus,
in physical volume. `neutralField S G η X` of a charged list is the mean-zero gradient field of
`μ_X = ∑ η(· - y_i) - n/|Ω|` up to the overall sign of the charges: the periodic Green function
removes the background (`smearedPoisson_centered`). -/
def smearEnergy (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (q : Fin n → Cell × Fin 2) : ℝ :=
  (8 * Real.pi)⁻¹ * ∫ θ, ‖neutralField S G η (electronCharges q) θ‖ ^ 2 ∂cellMeasure S

/-- Unordered pair sum `∑_{j<i} k(y_i - y_j)`, in the form of the first term of
`Interacting.coulomb`. With `k = G` this is `W_ee`. -/
def pairEnergy (k : Cell → ℝ) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i, k ((q i).1 - (q j).1)

/-- `F_O(X) = ∫_O |E_X|²` in the Euclidean chart centred at the point `c`: `O` is a set
of displacements from `c`. -/
def localFieldEnergy (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (O : Set Phys)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  CubePartition.fieldEnergy O (smearChart S G η (electronCharges q) (toCoord S c))

/-- `Q_O(X) = ∫_O N_{B_r(c+v)}(X)² dv`, with the torus count of the projected closed ball. -/
def localCountSq (S : Lattice) (c : Phys) (O : Set Phys) (r : ℝ) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∫ v in O, electronCount (torusBall S (c + v) r) q ^ 2

open Classical in
/-- `P_O(X) = ∑_{j<i; y_i ∈ U or y_j ∈ U} w_a(y_i - y_j)` with the nonnegative
representative `positiveShort S η` of the periodized short kernel. -/
def localPairEnergy (S : Lattice) (η : NeutralSmear) (U : Set Cell) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i,
    if (q i).1 ∈ U ∨ (q j).1 ∈ U then positiveShort S η ((q i).1 - (q j).1) else 0

/-- `T_O` as a quadratic form of a state: `∑_i ∫ 1_U(y_i) |∇_i w|²`, with the `H¹` Fourier
gradient `hardySectorGradient`. For `U = univ` it is `2 (sectorKin S w w).re`
(`hardySectorGradient_total`). -/
def localKinetic (S : Lattice) (U : Set Cell) (w : SpaceSpinL2 S n) : ℝ≥0∞ :=
  ∫⁻ q, ∑ i, U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
    ∑ k, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) ∂fermionConfigMeasure S n

/-- The local field energy is the integral of the squared gradient of the smeared potential of the
electrons. -/
theorem localFieldEnergy_eq (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (O : Set Phys)
    (q : Fin n → Cell × Fin 2) :
    localFieldEnergy S G η c O q =
      ∫ v in O, ‖gradient (smearChart S G η (electronCharges q) (toCoord S c)) v‖ ^ 2 := rfl

end Objects

end Transport

end ThermalCrystals.Ground
