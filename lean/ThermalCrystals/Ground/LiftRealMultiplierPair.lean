import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Real bilinear forms associated with the physical spectator multipliers -/

noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
namespace ThermalCrystals.Ground.LiftRegularity

variable {Ω F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The physical matrix element of a real multiplier on complex-valued
spectator columns, with the actual real part of the sesquilinear pairing. -/
def realMultiplierPair (E : F →L[ℝ] Lp ℂ 2 μ) (c : Ω → ℝ) (u v : F) : ℝ :=
  (∫ p, (c p : ℂ)*(conj (E u p)*E v p) ∂μ).re

theorem realMultiplierPair_symm (E : F →L[ℝ] Lp ℂ 2 μ) (c : Ω → ℝ) (u v : F) :
    realMultiplierPair E c u v=realMultiplierPair E c v u := by
  unfold realMultiplierPair
  rw [←Complex.conj_re (∫ p, _ ∂μ : ℂ),←integral_conj]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by simp only [map_mul,Complex.conj_ofReal,Complex.conj_conj];ring

private theorem matrix_add (E : F →L[ℝ] Lp ℂ 2 μ) (c : Ω → ℝ)
    (h : ∀ v θ, Integrable (fun p => (c p : ℂ)*(conj (E v p)*E θ p)) μ)
    (v x y : F) : realMultiplierPair E c v (x+y)=realMultiplierPair E c v x+realMultiplierPair E c v y := by
  have eq : (fun p => (c p : ℂ)*(conj (E v p)*E (x+y) p)) =ᵐ[μ]
      fun p => (c p : ℂ)*(conj (E v p)*E x p)+(c p : ℂ)*(conj (E v p)*E y p) := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (E x) (E y)] with p hp
    simp only [hp,Pi.add_apply,mul_add]
  simp only [realMultiplierPair,integral_congr_ae eq,integral_add (h v x) (h v y),Complex.add_re]

private theorem matrix_smul (E : F →L[ℝ] Lp ℂ 2 μ) (c : Ω → ℝ) (u v : F) (r : ℝ) :
    realMultiplierPair E c u (r•v)=r*realMultiplierPair E c u v := by
  have eq : (fun p => (c p : ℂ)*(conj (E u p)*E (r•v) p)) =ᵐ[μ]
      fun p => (r:ℂ)*((c p : ℂ)*(conj (E u p)*E v p)) := by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul r (E v)] with p hp
    simp only [hp,Pi.smul_apply,Complex.real_smul]
    ring
  simp only [realMultiplierPair,integral_congr_ae eq,integral_const_mul,Complex.re_ofReal_mul]

/-- Absolute integrability of the original Coulomb pair yields an actual
real bilinear map on the physical form space. -/
def realMultiplierBilin (E : F →L[ℝ] Lp ℂ 2 μ) (c : Ω → ℝ)
    (h : ∀ v θ, Integrable (fun p => (c p : ℂ)*(conj (E v p)*E θ p)) μ) : F →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (realMultiplierPair E c)
    (fun x y z => by rw [realMultiplierPair_symm _ _ (x+y),matrix_add _ _ h,
      realMultiplierPair_symm _ _ z x,realMultiplierPair_symm _ _ z y])
    (fun r x y => by rw [realMultiplierPair_symm _ _ (r•x),matrix_smul,realMultiplierPair_symm _ _ y x];rfl)
    (matrix_add E c h) (fun r x y => matrix_smul E c x y r)

/-- Moving a real spectator mask between the two physical columns does not
differentiate the mask or use symmetry for the spectator form norm. -/
theorem realMultiplierPair_mask (E : F →L[ℝ] Lp ℂ 2 μ) (c g : Ω → ℝ) (A : F →L[ℝ] F)
    (acts : ∀ v, ⇑(E (A v)) =ᵐ[μ] fun p => (g p : ℂ)*E v p) (u θ : F) :
    realMultiplierPair E c u (A θ)=realMultiplierPair E c (A u) θ := by
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [acts u,acts θ] with p hu hθ
  rw [hu,hθ,map_mul,Complex.conj_ofReal]
  ring

end ThermalCrystals.Ground.LiftRegularity
