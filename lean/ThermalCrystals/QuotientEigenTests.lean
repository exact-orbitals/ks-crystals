import ThermalCrystals.H1Basics

/-!
# Cross-tests in the two physical Bloch eigen-equations

On the Haar probability cell, testing the fibre orbital against gη and the
real Γ orbital against conjugate(φ)η cancels the common potential. Bounded
multiplication preserves the weighted integrability part of the form domain.
-/
open MeasureTheory
open scoped ENNReal ComplexConjugate
noncomputable section
namespace ThermalCrystals.Quotient

private theorem weighted_product {v : Cell → ℝ} {f η : Cell → ℂ}
    (hw : Integrable (fun x => |v x| * ‖f x‖ ^ 2) μcell)
    (hη : MemLp η ∞ μcell) : Integrable (fun x => |v x| * ‖f x * η x‖ ^ 2) μcell := by
  have hη2 : MemLp (fun x => ‖η x‖ * ‖η x‖) ∞ μcell := hη.norm.mul hη.norm
  have h := hw.mul_of_top_right hη2
  convert h using 1
  funext x
  simp only [Pi.mul_apply, norm_mul]
  ring

/-- This identity only needs the two products as Sobolev tests. Their
potential integrals are finite from the original form domains and bounded η. -/
theorem kinetic_cross_test {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {g : Cell → ℝ} {φ η : Cell → ℂ} {ε₀ ε : ℝ}
    (hφ : IsWeakEigen L v κ φ ε) (hg : IsWeakEigen L v 0 (fun x => (g x : ℂ)) ε₀)
    (hη : MemLp η ∞ μcell)
    (htφ : MemH1 (fun x => (g x : ℂ) * η x))
    (htg : MemH1 (fun x => conj (φ x) * η x)) :
    kinForm L κ φ (fun x => (g x : ℂ) * η x) -
      kinForm L 0 (fun x => (g x : ℂ)) (fun x => conj (φ x) * η x) =
        ((ε - ε₀ : ℝ) : ℂ) * inner2 φ (fun x => (g x : ℂ) * η x) := by
  have ha := hφ.2 _ ⟨htφ, weighted_product hg.1.2 hη⟩
  have hconj : Integrable (fun x => |v x| * ‖conj (φ x)‖ ^ 2) μcell := by
    simpa using hφ.1.2
  have hb := hg.2 _ ⟨htg, weighted_product hconj hη⟩
  have he (x : Cell) : conj ((g x : ℝ) : ℂ) * (conj (φ x) * η x) =
      conj (φ x) * ((g x : ℂ) * η x) := by rw [Complex.conj_ofReal]; ring
  simp only [form, inner2] at ha hb ⊢
  simp only [he] at hb
  push_cast
  linear_combination ha - hb

end ThermalCrystals.Quotient
