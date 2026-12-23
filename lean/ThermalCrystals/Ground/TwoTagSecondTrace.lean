module

public import ThermalCrystals.Ground.LeadingTraceDipole
public import ThermalCrystals.Ground.CornerWeakPoisson
public import ThermalCrystals.Ground.CornerGreenIdentity
public import ThermalCrystals.Ground.TwoHoleLiftForms

/-!
# The second traces of two tagged electrons and the norming vector

On `GroundCell M l hl`, with `S = Λ.supercell l hl` and `K = ColumnSpace' S (N − 2)`:

* `harmonicGradCoeff`: the coefficient of `Y_{k,b}` in `∂_j Y_{k+1,a}` (the degree-`k` part of
  the gradient of a degree-`m` solid harmonic, `m = k + 1`).
* `twoHoleLeadingTrace`: `p_j^b(0) = [∂_j P_m(V_m(0))]_{k,b} = Σ_a ∂_jY-coefficient · V_m^a(0)`,
  with the second trace `V_m^a`.
* `twoHolePairHessian`: `H_L = Hess G_L(c − R)` of the periodic supercell Green function.
* `twoHoleNormingVector`: `w_i = Σ_j (H_L)_{ij} p_j^b(0)`.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap Interacting Transport

/-! ## 1. Objects -/

/-- The coefficient of `Y_{k,b}` in `∂_j Y_{k+1,a}` (orthonormal real spherical harmonics on
the unit sphere; `∂_j Y_{k+1,a}` is a harmonic polynomial of degree `k`). -/
def harmonicGradCoeff (k : ℕ) (a : Fin (2*(k+1)+1)) (b : Fin (2*k+1)) (j : Fin 3) : ℝ :=
  ∫ ω, Yk ⟨k, b⟩ ω * fderiv ℝ (Yk ⟨k+1, a⟩) ω (EuclideanSpace.single j 1) ∂sphMeasure

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- `p_j^b(0) = [∂_j P_m(V_m(0))]_{k,b}` with `P_m(x) = Σ_a Y_{m,a}(x) V_m^a(0)`, `m = k + 1`. -/
def twoHoleLeadingTrace (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ : ℝ) (k : ℕ)
    (b : Fin (2*k+1)) (j : Fin 3) : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  ∑ a : Fin (2*(k+1)+1),
    ((harmonicGradCoeff k a b j : ℝ) : ℂ) • E.twoHoleSecondTrace hN c R Z ζ δ (k+1) a 0

/-- The pair Hessian `H_L = Hess G_L(c − R)` of the periodic supercell Green function. -/
def twoHolePairHessian (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
    (c R : Phys) (i j : Fin 3) : ℝ :=
  fderiv ℝ (fun x => fderiv ℝ ((Λ.supercell l hl).lift g.value) x (EuclideanSpace.single j 1))
    (c - R) (EuclideanSpace.single i 1)

/-- The norming vector `w_i = Σ_j (H_L)_{ij} p_j^b(0)`. -/
def twoHoleNormingVector (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (Z ζ δ : ℝ)
    (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3) : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  ∑ j : Fin 3, ((E.twoHolePairHessian g c R i j : ℝ) : ℂ) • E.twoHoleLeadingTrace hN c R Z ζ δ k b j

end GroundCell

end ThermalCrystals.Ground
