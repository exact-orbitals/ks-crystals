import ThermalCrystals.ContinuumTargetOrbitalZone
import ThermalCrystals.ContinuumTargetCubicAverage
import ThermalCrystals.ContinuumTargetKineticCubic
import ThermalCrystals.ContinuumTargetSpectralMap

/-! Strong cubic residual for the actual common local potential of each
continuum thermal representation of a positive target. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell
attribute [local instance] Measure.Subtype.measureSpace

/-- The original kinetic density retains strong cubic spatial integrability
after the *physical* zone average of its L²-valued fibres. -/
theorem zone_kinetic_memLp_three {L : Lattice} {v : V} {β μ : ℝ} (hβ : 0 < β)
    (E : ∀ k : BZ, Eigenbasis L v k.val) :
    MemLp ((physicalZoneField L (fun k => kineticFibre (E k) β μ) : V) : Cell → ℝ) 3 μcell := by
  let f (k : BZ) := kineticFibre (E k) β μ
  let T : V := ∫ k : BZ, f k
  obtain ⟨K,hK⟩ := kineticFibre_cubic_ball L hβ μ (norm_nonneg v)
  have ht : MemLp (T : Cell → ℝ) 3 μcell :=
    (cubic_bound_integral (integrable_kinetic_fibre (μ:=μ) hβ v E)
      (.of_forall fun k => hK v le_rfl k (E k))).trans_lt ENNReal.ofReal_lt_top
  exact (ht.const_smul L.vol⁻¹).ae_eq (Lp.coeFn_smul L.vol⁻¹ T).symm

/-- An arbitrary positive represented target has the cubic inverse residual
for its own common local potential and any representative of its Laplacian. -/
theorem represented_cubic_residual {L : Lattice} {v : V} {d g : Cell → ℝ} {β μ : ℝ}
    (hβ : 0 < β) (B : BlochFDRep L β μ v d) (hg : IsLaplacian L d g)
    {m : ℝ} (hm : 0 < m) (floor : ∀ᵐ x ∂μcell, m ≤ d x) :
    MemLp (fun x => v x-g x/(4*d x)) 3 μcell := by
  let E (k : BZ) := B.E k.val
  let e := physicalZoneField L (fun k => energyFibre (E k) β μ)
  let τ := physicalZoneField L (fun k => kineticFibre (E k) β μ)
  have he : MemLp (e : Cell → ℝ) 3 μcell := e.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have ht := zone_kinetic_memLp_three (μ:=μ) hβ E
  have hinv : MemLp (fun x => (d x)⁻¹) ∞ μcell := by
    apply memLp_top_of_bound (C:=m⁻¹) hg.1.aemeasurable.inv.aestronglyMeasurable
    filter_upwards [floor] with x hx
    change ‖(d x)⁻¹‖ ≤ m⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.trans_le hx).le)]
    exact inv_anti₀ hm hx
  apply ((he.sub ht).fun_mul (r:=3) hinv).ae_eq
  filter_upwards [floor,physical_forward_orbital_eq hβ B hg] with x hx eqn
  change (e x-τ x)*(d x)⁻¹ = v x-g x/(4*d x)
  have heq : g x/4 = v x*d x+τ x-e x := eqn.2
  have hd := (hm.trans_le hx).ne'
  field_simp [hd] at heq ⊢
  linarith

end ThermalCrystals.ContinuumTarget
