import ThermalCrystals.ContinuumTargetPhysicalEnergy
import ThermalCrystals.ContinuumTargetPositivePotential
import ThermalCrystals.ContinuumTargetHarnack
import ThermalCrystals.FixedTargetCoolingWindow

/-! Uniform Γ ground and concentration at the same potential as the
physical signed energy and nonnegative kinetic density. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

/-- The Moser floor is uniform in temperature along fixed-target cooling.
The physical energy in the orbital identity is the actual FD zone integral. -/
theorem exact_target_ground_floor (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ A ≥ (0:ℝ), ∃ a > (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ {v d l τ : Cell → ℝ}, MemLp v 2 μcell →
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d, (∀ᵐ x ∂μcell, 0 ≤ τ x) →
      (∀ᵐ x ∂μcell, l x/4 = v x*d x + τ x - physicalZoneField L (fun k : BZ => energyFibre (B.E k) β 0) x) →
      ∃ (i : ℕ) (g : Cell → ℝ), |(B.E 0).ε i| ≤ A ∧ (∀ x, g x = ‖(B.E 0).φ i x‖) ∧
      (∀ x, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μcell) = 1 ∧ IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) ∧
      (∀ k ∈ BZ, ∀ n, (B.E 0).ε i ≤ (B.E k).ε n) ∧ (∀ᵐ x ∂μcell, a ≤ g x) := by
  obtain ⟨C,_,budget⟩ := exact_target_physical_energy L (M:=M) (K:=K) hb hm
  let E := Real.sqrt (C/L.vol)
  let P := m⁻¹*(E+|K|)
  have hP : 0 ≤ P := mul_nonneg (inv_pos.mpr hm).le (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  obtain ⟨A,hA,a,ha,harnack⟩ := exact_ground_floor_of_positive_norm L (M:=M) (K:=K) hb hm hP
  refine ⟨A,hA,a,ha,fun {β} hβ {v d l τ} hv hl hbox hK B hk hid => ?_⟩
  have he := cell_energy_norm _ (budget hβ hv hl hbox hK B)
  have hp := positive_norm_of_product hm (Real.sqrt_nonneg _) hv hK he (.of_forall fun x => (hbox x).1) hk hid
  exact harnack hβ hv hl hbox hK hp B

end ThermalCrystals.ContinuumTarget
