import ThermalCrystals.Ground.TheoremJLimitStatements
import ThermalCrystals.Ground.TwoHoleLiftStatements
import ThermalCrystals.Ground.CornerParentClosure

/-!
# Theorem J: the physical layer, contradiction form

The corner parent (CornerParentClosure.lean) shows that
`cornerParent_theoremJ … i δ₀` forces `δ₀ = 0`. It is used in contradiction form: a physical
**bad sequence** (`TheoremJBadSequence`) with leading norm `≥ δ₀ > 0` produces an instance of
`cornerParent_theoremJ` with that `δ₀`, which is impossible.

## Objects (on `GroundCell M l hl`, `S = Λ.supercell l hl`, `K = ColumnSpace' S (N − 2)`)

* `twoHoleTestedScalar`: the tested scalar `a_{d,Θ}(X, y) = ⟨Θ, a_d^a(‖X‖, y)⟩` on the degree-`d`
  chart, with the `twoHoleHarmonicCoeff` (`a_d^a = r^{−d}[F]_d^a`).
* `theoremJ_gradCoeff`: the coefficient of `Y_{k,b}` in `∂_j Y_{k+1,a}` (the degree-`k` part of
  the gradient of a degree-`m` solid harmonic, `m = k + 1`).
* `twoHoleLeadingTrace`: `p_j^b(0) = [∂_j P_m(V_m(0))]_{k,b} = Σ_a ∂_jY-coefficient · V_m^a(0)`,
  with the second trace `V_m^a`.
* `twoHolePairHessian`: `H_L = Hess G_L(c − R)` of the periodic supercell Green function.
* `twoHoleNormingVector`: `w_i = Σ_j (H_L)_{ij} p_j^b(0)`.

## The bad sequence (`TheoremJBadSequence`)

The data that the contact argument (contradiction form) supplies at order `m = k + 1`:
a physical `GroundSequence` with two-hole centre data `(c, R)`, a harmonic index `b`, a component
`i`, a mask scale `δ`, and
* `leading`: `‖J_η w_i‖ ≥ δ₀ > 0` along infinitely many volumes (`limsup ≥ δ₀`), `J_η` the
  `32δ` two-hole mask, whose support lies inside the plateau `{J₀ = 1}` of the `8δ` mask `J₀`
  (the norming mask must lie strictly inside the mask of the Q-level bounds);
* `lower` (C4): every lower second trace `V_d^a`, `d ≤ k`, tends to zero uniformly on a fixed
  `y`-ball, in `K` behind `J₁` and in the frozen form behind `J₀`.

## Inputs

* The Π₁ facts `theoremJ_pi1_weakPoisson_statement` and
  `theoremJ_pi1_locallyIntegrable_statement`.

## Conclusions

-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

/-! ## 1. Physical objects -/

/-- The coefficient of `Y_{k,b}` in `∂_j Y_{k+1,a}` (orthonormal real spherical harmonics on
the unit sphere; `∂_j Y_{k+1,a}` is a harmonic polynomial of degree `k`). -/
def theoremJ_gradCoeff (k : ℕ) (a : Fin (2*(k+1)+1)) (b : Fin (2*k+1)) (j : Fin 3) : ℝ :=
  ∫ ω, Yk ⟨k, b⟩ ω * fderiv ℝ (Yk ⟨k+1, a⟩) ω (EuclideanSpace.single j 1) ∂sphMeasure

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Tested scalar** `a_{d,Θ}(X, y) = ⟨Θ, a_d^a(‖X‖, y)⟩` on the degree-`d` chart. -/
def twoHoleTestedScalar (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (d : ℕ) (a : Fin (2*d+1))
    (Θ : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) (z : Chart d) : ℂ :=
  inner ℂ Θ (E.twoHoleHarmonicCoeff hN c R d a ‖z.1‖ z.2)

/-- `p_j^b(0) = [∂_j P_m(V_m(0))]_{k,b}` with `P_m(x) = Σ_a Y_{m,a}(x) V_m^a(0)`, `m = k + 1`. -/
def twoHoleLeadingTrace (hN : 2 ≤ M.q * l ^ 3) (c R : Phys) (Z ζ δ : ℝ) (k : ℕ)
    (b : Fin (2*k+1)) (j : Fin 3) : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2) :=
  ∑ a : Fin (2*(k+1)+1),
    ((theoremJ_gradCoeff k a b j : ℝ) : ℂ) • E.twoHoleSecondTrace hN c R Z ζ δ (k+1) a 0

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

/-! ## 2. The bad sequence -/

/-- **Bad sequence at order `m = k + 1`** (contradiction hypothesis of (I-test), and (C4)).
A physical ground sequence with two-hole centre data, harmonic index `b`, component `i`, mask
scale `δ`; the masked norming vector `J_η w_i` (`J_η` the `32δ` mask, inside the plateau of
`J₀`) has norm `≥ δ₀ > 0` for infinitely many volumes;
the lower second traces `V_d^a` (`d ≤ k`) tend to zero uniformly on `ball 0 s₁`, in `K` behind
`J₁` and in the frozen form `q` (with `‖·‖_K`) behind `J₀`. Here `J₀`, `J₁` are the `8δ`, `2δ`
two-hole masks, `Z = centreCharge M c`, `ζ` the charge of `R`. -/
structure TheoremJBadSequence {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) (r₀ s₀ : ℝ) (k : ℕ) (b : Fin (2*k+1)) (i : Fin 3)
    (δ δ₀ s₁ : ℝ) where
  centre : TwoHoleCentreData M c p_R r₀ s₀
  δ_pos : 0 < δ
  δ₀_pos : 0 < δ₀
  s₁_pos : 0 < s₁
  seq : GroundSequence M
  two : ∀ n, 2 ≤ M.q * seq.size n ^ 3
  green : ∀ n, GreenLocalRepresentative (Λ.supercell (seq.size n) (seq.size_pos n))
    (seq.ensemble n).cell.green
  leading : ∃ᶠ n in atTop, δ₀ ≤
    ‖(seq.ensemble n).twoHolePhysicalSmoothMask c (crystalNucleus M p_R) (32 * δ)
      ((seq.ensemble n).twoHoleNormingVector (two n) (green n) c (crystalNucleus M p_R)
        (centreCharge M c) (M.charge p_R.1) δ k b i)‖
  lower : ∀ d, d ≤ k → ∀ a : Fin (2*d+1), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ y : Phys, ‖y‖ < s₁ →
      let E := seq.ensemble n
      let S := Λ.supercell (seq.size n) (seq.size_pos n)
      let R := crystalNucleus M p_R
      let V := E.twoHoleSecondTrace (two n) c R (centreCharge M c) (M.charge p_R.1) δ d a y
      have hN' : M.q * seq.size n ^ 3 = (M.q * seq.size n ^ 3 - 2) + 2 := by have := two n; omega
      ‖E.twoHolePhysicalSmoothMask c R (2 * δ) V‖ ≤ ε ∧
      ‖E.twoHolePhysicalSmoothMask c R (8 * δ) V‖ ≤ ε ∧
      E.twoHoleRegularForm hN' (green n) (cellPoint S c) (cellPoint S R)
        (twoHoleSiteCharge M (seq.size n) (seq.size_pos n) (cellPoint S c))
        (twoHoleSiteCharge M (seq.size n) (seq.size_pos n) (cellPoint S R)) 0 0
        (E.twoHolePhysicalSmoothMask c R (8 * δ) V) ≤ ε

end ThermalCrystals.Ground
