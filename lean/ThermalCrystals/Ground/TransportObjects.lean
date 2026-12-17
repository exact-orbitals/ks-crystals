import ThermalCrystals.GibbsLocalKinetic
import ThermalCrystals.GibbsFarField
import ThermalCrystals.GibbsShortRangeGreenTransfer
import ThermalCrystals.GibbsPoissonEnergy
import ThermalCrystals.GibbsCountMoment
import ThermalCrystals.Ground.TransportFlow

/-!
# Signed transport: configuration-level objects

Definitions shared by the signed pair and kinetic comparison under a slow volume-preserving flow.
For a spectator configuration `q : Fin n → Cell × Fin 2` on a supercell torus:

* `electronCharges q`: the electrons as a signed charge list (charge `-1` each);
* `smearEnergy`: the electron-only jellium field energy `E_η(X) = (8π)⁻¹ ∫ |E_X|²`;
* `pairEnergy k`: the unordered pair sum of a kernel `k` (`W_ee` for the Green function);
* `fieldBudget`, `countBudget`, `pairBudget`: the local budgets `F_O`, `Q_O`, `P_O`;
* `kineticBudget`: the local kinetic budget `T_O` of a sector vector;

`LocalFlow` bundles what the comparison assumes of a flow, and `field_localFlow` shows that the
six transport fields satisfy it with one constant.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

/-! ## Flow hypotheses -/

/-- A trace-free `FlowField` that vanishes outside the ball of radius `R` about `c` and has
speed at most `V`, together with its flow. This is what the comparison assumes of the flow; the
six fields satisfy it with `R = 2D`, `V = C`, `K = C/ℓ`, `K₂ = C/ℓ²` (`field_localFlow`). -/
structure LocalFlow (c : Phys) (R V K K₂ : ℝ) (v : Phys → Phys) (φ : ℝ → Phys → Phys) :
    Prop where
  isField : FlowField v K K₂
  isFlow : IsFlowOf v φ
  traceFree : ∀ x, LinearMap.trace ℝ Phys (fderiv ℝ v x : Phys →ₗ[ℝ] Phys) = 0
  support : ∀ x, R ≤ ‖x - c‖ → v x = 0
  speed : ∀ x, ‖v x‖ ≤ V

/-- The distortion `ε = exp(K|t|) - 1` of the time-`t` flow of a field with `‖Dv‖ ≤ K`. -/
def distortion (K t : ℝ) : ℝ := Real.exp (K * |t|) - 1

/-! ## Part A. Configuration-level objects -/

section Objects

variable {n : ℕ}

/-- The electrons of a configuration as a signed charge list, in the convention of
`PhysicalBoundary.chargeList` (each electron has charge `-1`). -/
def electronCharges (q : Fin n → Cell × Fin 2) : List (ℝ × Cell) :=
  List.ofFn fun i => ((-1 : ℝ), (q i).1)

/-- The electron-only jellium field energy `E_η(X) = (8π)⁻¹ ∫ |E_X|²` over the supercell torus,
in physical volume. `neutralField S G η X` of a charged list is the mean-zero gradient field of
`μ_X = ∑ η(· - y_i) - n/|Ω|` up to the overall sign of the charges: the periodic Green function
removes the background (`smearedPoisson_centered`). -/
def smearEnergy (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (q : Fin n → Cell × Fin 2) : ℝ :=
  (8 * Real.pi)⁻¹ * ∫ θ, ‖neutralField S G η (electronCharges q) θ‖ ^ 2 ∂cellMeasure S

/-- Unordered pair sum `∑_{j<i} k(y_i - y_j)`, in the form of the first term of
`PhysicalBoundary.coulomb`. With `k = G` this is `W_ee`. -/
def pairEnergy (k : Cell → ℝ) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i, k ((q i).1 - (q j).1)

/-- `F_O(X) = ∫_O |E_X|²` in the Euclidean chart centred at the physical point `c`: `O` is a set
of displacements from `c`. Same shape as the budget `GroundUniformCollarEnergy`, which is stated
with `fullSmearChart E.cell η x a = smearChart S E.cell.green η (chargeList M hl x) a`. -/
def fieldBudget (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (O : Set Phys)
    (q : Fin n → Cell × Fin 2) : ℝ :=
  WardShell.fieldEnergy O (smearChart S G η (electronCharges q) (toCoord S c))

/-- `Q_O(X) = ∫_O N_{B_r(c+v)}(X)² dv`, with the torus count of the projected closed ball. -/
def countBudget (S : Lattice) (c : Phys) (O : Set Phys) (r : ℝ) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∫ v in O, taggedCount (radialCoreBall S (c + v) r) q ^ 2

open Classical in
/-- `P_O(X) = ∑_{j<i; y_i ∈ U or y_j ∈ U} w_a(y_i - y_j)` with the library's nonnegative
representative `positiveShort S η` of the periodized short kernel. -/
def pairBudget (S : Lattice) (η : NeutralSmear) (U : Set Cell) (q : Fin n → Cell × Fin 2) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i,
    if (q i).1 ∈ U ∨ (q j).1 ∈ U then positiveShort S η ((q i).1 - (q j).1) else 0

/-- `T_O` as a quadratic form of a state: `∑_i ∫ 1_U(y_i) |∇_i w|²`, with the `H¹` Fourier
gradient `hardySectorGradient`. For `U = univ` it is `2 (sectorKin S w w).re`
(`hardySectorGradient_total`). -/
def kineticBudget (S : Lattice) (U : Set Cell) (w : SpaceSpinL2 S n) : ℝ≥0∞ :=
  ∫⁻ q, ∑ i, U.indicator (fun _ => (1 : ℝ≥0∞)) (q i).1 *
    ∑ k, ENNReal.ofReal (‖hardySectorGradient S w i k q‖ ^ 2) ∂fermionConfigMeasure S n

/-- The field budget is the library chart energy of the electron list. -/
theorem fieldBudget_eq (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (O : Set Phys)
    (q : Fin n → Cell × Fin 2) :
    fieldBudget S G η c O q =
      ∫ v in O, ‖gradient (smearChart S G η (electronCharges q) (toCoord S c)) v‖ ^ 2 := rfl

end Objects

/-! ## The six fields -/

/-- **The six fields are local flows,** with one constant over centres, scales and the unit
coefficient ball. -/
theorem field_localFlow : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Phys) (D ℓ : ℝ) (coef : Coeff),
    0 < ℓ → ℓ ≤ D → ‖coef‖ ≤ 1 → ∀ φ : ℝ → Phys → Phys, IsFlowOf (field c D ℓ coef) φ →
      LocalFlow c (2 * D) C (C / ℓ) (C / ℓ ^ 2) (field c D ℓ coef) φ := by
  obtain ⟨C, hC, h⟩ := exists_field_flowField
  refine ⟨C, hC, fun c D ℓ coef hℓ hD ha φ hφ => ?_⟩
  obtain ⟨hv, hV⟩ := h c D ℓ coef hℓ hD ha
  exact ⟨hv, hφ, fun x => field_trace (hℓ.trans_le hD) hℓ,
    fun x hx => field_eq_zero (hℓ.trans_le hD) hx, hV⟩

end Transport

end ThermalCrystals.Ground
