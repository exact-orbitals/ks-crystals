import ThermalCrystals.GibbsLocalKinetic
import ThermalCrystals.PhysicalSpectatorResidualAssembly

/-! # The narrowed input of the spectator kinetic commutator bound

`CollarSpectatorCommutatorBound` asks for a supercell-uniform bound on
`Σ_j p_j ‖[K, J] a(u) ψ_j‖²`, where `J` is the quartic collar damping. The
commutator is the physical correction vector `correction S G (a(u) ψ_j)` of
the damping jet `G`. Its first-order part pairs the damping derivatives with
the Fourier gradient `WardPilot.first`, which is `hardySectorGradient`
(`wardFirst_eq_hardySectorGradient`). Pointwise, the jet of
`exp(−ε Σ_i c(x_i)⁴)` gives

  `‖[K, J] z‖² ≤ C_ε (∫ (1 + n_V) |z|² + Σ_i ∫ 1_V(x_i) Σ_k |∂_{i,k} z|²)`,

with `V` the projected collar support and `n_V = Σ_i 1_V(x_i)`. The two local
terms of `z = a(u) ψ_j` are reduced to those of `ψ_j` by the fermionic
removal inequality `a*(u) dΓ(h) a(u) ≤ dΓ(h)` for nonnegative one-body `h`
(`OneModeRemovalLocal`), and those of `ψ_j` are bounded uniformly in the
supercell by `gibbs_local_cell_budget`.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace ThermalCrystals.PhysicalSpectator
open PhysicalBoundary

/-- The Fourier derivative used in the kinetic correction vector is the
Fourier gradient of the local budget. -/
theorem wardFirst_eq_hardySectorGradient (S : Lattice) {N : ℕ} (u : SpaceSpinL2 S N)
    (i : Fin N) (j : Fin 3) : WardPilot.first S u i j = hardySectorGradient S u i j := rfl

/-- **Removing one normalized fermionic mode does not increase a
nonnegative local one-body observable.** For a nonnegative measurable
one-body weight `a`, the local count `dΓ(a)` and the local kinetic form
`dΓ(Σ_k ∂_k* a ∂_k)` of `a(u) ψ` are at most those of `ψ`, and `a(u)`
preserves the physical H¹ domain. This is the operator inequality
`a*(u) dΓ(h) a(u) ≤ dΓ(h)` for `‖u‖ = 1` and `h ≥ 0`. It follows from
`a*(u) a*_x a_y a(u) = a*_x a*(u) a(u) a_y` and `a*(u) a(u) ≤ 1`, or by
slicing the remaining coordinate and applying `one_mode_occupation_le` on each
slice. It is our own estimate, not a published premise. -/
def OneModeRemovalLocal : Prop :=
  ∀ (S : Lattice) (n : ℕ) (u : Lp ℂ 2 (spaceSpinMeasure S)) (hu : ‖u‖ = 1)
    (ψ : FermionSpace S (n+1)), sectorMemH1 S ψ.val →
    sectorMemH1 S (annihilate S n u hu ψ).val ∧
    ∀ (a : Cell → ℝ), Measurable a → (∀ θ, 0 ≤ a θ) →
      (∫⁻ x, (∑ i, ENNReal.ofReal (a (x i).1)) *
          ENNReal.ofReal (‖(annihilate S n u hu ψ).val x‖ ^ 2) ∂fermionConfigMeasure S n) ≤
        (∫⁻ x, (∑ i, ENNReal.ofReal (a (x i).1)) *
          ENNReal.ofReal (‖ψ.val x‖ ^ 2) ∂fermionConfigMeasure S (n+1)) ∧
      (∫⁻ x, ∑ i, ENNReal.ofReal (a (x i).1) * ∑ k,
          ENNReal.ofReal (‖hardySectorGradient S (annihilate S n u hu ψ).val i k x‖ ^ 2)
          ∂fermionConfigMeasure S n) ≤
        (∫⁻ x, ∑ i, ENNReal.ofReal (a (x i).1) * ∑ k,
          ENNReal.ofReal (‖hardySectorGradient S ψ.val i k x‖ ^ 2) ∂fermionConfigMeasure S (n+1))

end ThermalCrystals.PhysicalSpectator
