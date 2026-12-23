module

public import ThermalCrystals.PrescribedDensityFibreKineticContinuity
public import ThermalCrystals.PrescribedDensitySpectralAverage

/-! The kinetic energy density averaged over the Brillouin zone, and its continuity under weak
convergence of the potential. -/

@[expose] public noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.PrescribedDensity
local notation "V" => Lp ℝ 2 μcell
attribute [local instance] Measure.Subtype.measureSpace

/-- The kinetic energy density of a fibre is bounded in `L²`, uniformly for potentials in an `L²`
ball and all quasimomenta. -/
theorem kineticFibre_ball (L : Lattice) {β W : ℝ} (hβ : 0 < β) (μ : ℝ) (hW : 0 ≤ W) :
    ∃ K : ℝ, ∀ (v : V), ‖v‖ ≤ W → ∀ k : BZ, ∀ E : Eigenbasis L v k.val,
      ‖kineticFibre E β μ‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := gradientDiagonal_ball L hβ μ hW
  refine ⟨(1/2:ℝ)*(3*K),fun v hv k E => ?_⟩
  rw [kineticFibre,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun a _ => h v hv k E a).trans_eq (by simp))

/-- For a fixed potential, the kinetic energy density of the fibres is integrable over the
Brillouin zone. -/
theorem integrable_kinetic_fibre {L : Lattice} {β μ : ℝ} (hβ : 0 < β) (v : V)
    (E : ∀ k : BZ, Eigenbasis L v k.val) :
    Integrable (fun k => kineticFibre (E k) β μ) (volume : Measure BZ) := by
  obtain ⟨K,hK⟩ := kineticFibre_ball L hβ μ (norm_nonneg v)
  exact (integrable_const K).mono' (continuous_kinetic_fibre hβ v E).aestronglyMeasurable
    (.of_forall fun k => hK v le_rfl k (E k))

/-- If the potentials converge weakly in `L²` with bounded norms, their kinetic energy densities
converge in the norm of `L²`. -/
theorem joint_zone_kinetic {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : V} {vs : ℕ → V}
    (E : ∀ j, ∀ k : BZ, Eigenbasis L (vs j) k.val) (F : ∀ k : BZ, Eigenbasis L v k.val)
    (hs : ∀ j, ‖vs j‖ ≤ W) (hv : ‖v‖ ≤ W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun j => ∫ x, vs j x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) :
    Tendsto (fun j => cartesianZoneField L (fun k => kineticFibre (E j k) β μ)) atTop
      (𝓝 (cartesianZoneField L (fun k => kineticFibre (F k) β μ))) := by
  obtain ⟨K,hK⟩ := kineticFibre_ball L hβ μ hW
  let : TopologicalSpace.SeparableSpace V :=
    (ContinuousMap.toLp_denseRange ℝ μcell ℝ (p:=2) (by norm_num)).separableSpace (ContinuousMap.toLp 2 μcell ℝ).continuous
  exact cartesianZoneField_tendsto L (fun j => continuous_kinetic_fibre hβ (vs j) (E j))
    (fun j k => hK _ (hs j) k (E j k)) (fun k => joint_kinetic_fibre hβ hW
      (fun j => E j k) (F k) hs hv weak tendsto_const_nhds)

end ThermalCrystals.PrescribedDensity
