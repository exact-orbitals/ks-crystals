module

public import ThermalCrystals.Ground.AngularGaugedKinetic

/-! # The jointly tested tag kinetic sums from their two sectional Green identities -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure Phys)
local notation "ν" => (volume : Measure P)

/-- The directional weak identities in x and y give the two exact energies in
the six-dimensional product measure. Integrability is required termwise for
both kinetic integrands and their paired traces, as in the Γ chart. -/
theorem joint_kinetic_of_sections {gx gy : Fin 3 → P → ℂ} {kx ky : P → ℂ}
    (mx : ∀ i, Integrable (gx i) ν) (my : ∀ i, Integrable (gy i) ν)
    (tx : Integrable kx ν) (ty : Integrable ky ν)
    (hx : ∀ᵐ y ∂μ, (∑ i, ∫ x, gx i (x,y)) = 2*∫ x, kx (x,y))
    (hy : ∀ᵐ x ∂μ, (∑ i, ∫ y, gy i (x,y)) = 2*∫ y, ky (x,y)) :
    (2:ℂ)⁻¹*(∑ i, ∫ z, gx i z)=∫ z, kx z ∧
    (2:ℂ)⁻¹*(∑ i, ∫ z, gy i z)=∫ z, ky z := by
  constructor
  · have h := integral_congr_ae hx
    have F (i : Fin 3) : Integrable (fun y => ∫ x, gx i (x,y)) μ := (mx i).integral_prod_right
    rw [integral_finsetSum _ (fun i _ => F i),integral_const_mul] at h
    simp_rw [←integral_prod_symm _ (mx _)] at h
    rw [←integral_prod_symm _ tx] at h
    change (∑ i, ∫ z, gx i z ∂ν) = 2*∫ z, kx z ∂ν at h
    rw [h]
    ring
  · have h := integral_congr_ae hy
    have F (i : Fin 3) : Integrable (fun x => ∫ y, gy i (x,y)) μ := (my i).integral_prod_left
    rw [integral_finsetSum _ (fun i _ => F i),integral_const_mul] at h
    simp_rw [←integral_prod _ (my _)] at h
    rw [←integral_prod _ ty] at h
    change (∑ i, ∫ z, gy i z ∂ν) = 2*∫ z, ky z ∂ν at h
    rw [h]
    ring

end ThermalCrystals.Ground.ColumnRegularity
