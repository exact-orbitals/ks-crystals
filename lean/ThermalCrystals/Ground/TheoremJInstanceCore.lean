import ThermalCrystals.Ground.TheoremJInstanceVolume
import ThermalCrystals.Ground.GenericMultiplierSelectedPair

/-!
# Theorem J (R-inst): a Lipschitz bound

`abs_sub_le_of_iteratedFDeriv_one`: a `C¹` function with derivative at most `C` on a ball is
`C`-Lipschitz there.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground
open AxisBootstrap PhysicalBoundary Transport

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}


end

/-- A `C¹` function with derivative at most `C` on a ball is `C`-Lipschitz there. -/
theorem abs_sub_le_of_iteratedFDeriv_one {f : Phys → ℝ} {r C : ℝ} {m : WithTop ℕ∞}
    (hf : ContDiffOn ℝ m f (ball 0 r)) (hm : 1 ≤ m)
    (hb : ∀ y ∈ ball (0 : Phys) r, ‖iteratedFDeriv ℝ 1 f y‖ ≤ C) :
    ∀ y ∈ ball (0 : Phys) r, ∀ y' ∈ ball (0 : Phys) r, |f y - f y'| ≤ C * ‖y - y'‖ := by
  intro y hy y' hy'
  have hd : ∀ x ∈ ball (0 : Phys) r, DifferentiableAt ℝ f x := fun x hx =>
    ((hf.differentiableOn (by intro h0; rw [h0] at hm; exact absurd hm (by norm_num))) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hb' : ∀ x ∈ ball (0 : Phys) r, ‖fderiv ℝ f x‖ ≤ C := fun x hx => by
    rw [← norm_iteratedFDeriv_one]; exact hb x hx
  have := (convex_ball (0 : Phys) r).norm_image_sub_le_of_norm_fderiv_le hd hb' hy' hy
  rwa [Real.norm_eq_abs] at this

section
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {p_R : (_ : M.Site) × (Fin 3 → ℤ)}
  {r₀ s₀ : ℝ} {k : ℕ} {b : Fin (2*k+1)} {i : Fin 3} {δ δ₀ s₁ : ℝ}
  {B : TheoremJBadSequence M c p_R r₀ s₀ k b i δ δ₀ s₁} {η : NeutralSmear} {r_obs : ℝ}

end

end ThermalCrystals.Ground
