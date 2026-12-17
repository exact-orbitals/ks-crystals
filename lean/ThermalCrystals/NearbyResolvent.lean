import ThermalCrystals.FixedPotentialEigenbasis
import ThermalCrystals.PassageResolvent
import ThermalCrystals.GroundRegularizedMass
import ThermalCrystals.WeakQuotientEquation
import ThermalCrystals.OperatorLayerDensity

/-! The fibre resolvent at the actual Γ-ground energy and its ground conjugate.
All norms and integrals below use the normalized Haar cell. -/
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder
noncomputable section
namespace ThermalCrystals.GridMinimizer
open Passage Uniqueness ThermalCrystals.Quotient
local notation "H" => Lp ℂ 2 μcell

private theorem unitGap {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {E : Eigenbasis L v κ} {e : ℝ} (h : ∀ i, e ≤ E.ε i) (i : ℕ) :
    1 ≤ E.ε i + (1-e) := by linarith [h i]

/-- The physical resolvent on the exact basis, with multiplier (1+εᵢ−e)⁻¹. -/
def nearbyPhysicalResolvent {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (e : ℝ) (he : ∀ i, e ≤ E.ε i) : H →L[ℂ] H :=
  spectralResolvent E (1-e) (unitGap he)

/-- Multiplication on cell L² by the given bounded representative. -/
def groundMul (g : Cell → ℂ) (hg : MemLp g ∞ μcell) : H →L[ℂ] H :=
  DensityMatrix.multiplication (hg.toLp g)

theorem groundMul_ae (g : Cell → ℂ) (hg : MemLp g ∞ μcell) (x : H) :
    groundMul g hg x =ᵐ[μcell] fun t => g t * x t := by
  filter_upwards [DensityMatrix.multiplication_coe (hg.toLp g) x,hg.coeFn_toLp] with t ht h
  exact ht.trans (by rw [h])

variable {L : Lattice} {v g : Cell → ℝ} {κ : Fin 3 → ℝ} {e m : ℝ}
local notation "G" => (fun x : Cell => (g x : ℂ))
local notation "I" => (fun x : Cell => (g x : ℂ)⁻¹)

/-- The ground-conjugated resolvent on ordinary L² representatives. For each
individual bounded, positive-floor ground this represents all of L²(g²dμ). -/
def nearbyGroundResolvent (E : Eigenbasis L v κ) (e : ℝ) (he : ∀ i, e ≤ E.ε i)
    (g : Cell → ℝ) (hg : MemLp (fun t => (g t : ℂ)) ∞ μcell)
    (hi : MemLp (fun t => (g t : ℂ)⁻¹) ∞ μcell) : H →L[ℂ] H :=
  (groundMul _ hi).comp ((nearbyPhysicalResolvent E e he).comp (groundMul _ hg))

/-- The Hilbert norm after multiplication by the real ground is the integral
of the squared input against g² times normalized Haar measure. -/
theorem groundMul_norm_sq (hg : MemLp G ∞ μcell) (x : H) :
    ‖groundMul G hg x‖^2 = ∫ t, (g t)^2 * ‖x t‖^2 ∂μcell := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← inner2_coeLp]
  change (inner2 (groundMul G hg x) (groundMul G hg x)).re = _
  rw [inner2_self_re (Lp.memLp _)]
  apply integral_congr_ae
  filter_upwards [groundMul_ae G hg x] with t ht
  simp only [ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

section Sampled
variable {β M d : ℝ} {ρ : Cell → ℝ} {N i₀ : ℕ}

end Sampled
end ThermalCrystals.GridMinimizer
