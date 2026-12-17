import ThermalCrystals.ContinuumTargetSpectralKineticPassage
import ThermalCrystals.ContinuumTargetSpectralAverage

/-! Strong physical full-zone kinetic densities. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell
attribute [local instance] Measure.Subtype.measureSpace

theorem kineticFibre_ball (L : Lattice) {β W : ℝ} (hβ : 0 < β) (μ : ℝ) (hW : 0 ≤ W) :
    ∃ K : ℝ, ∀ (v : V), ‖v‖ ≤ W → ∀ k : BZ, ∀ E : Eigenbasis L v k.val,
      ‖kineticFibre E β μ‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := gradientDiagonal_ball L hβ μ hW
  refine ⟨(1/2:ℝ)*(3*K),fun v hv k E => ?_⟩
  rw [kineticFibre,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun a _ => h v hv k E a).trans_eq (by simp))

theorem integrable_kinetic_fibre {L : Lattice} {β μ : ℝ} (hβ : 0 < β) (v : V)
    (E : ∀ k : BZ, Eigenbasis L v k.val) :
    Integrable (fun k => kineticFibre (E k) β μ) (volume : Measure BZ) := by
  obtain ⟨K,hK⟩ := kineticFibre_ball L hβ μ (norm_nonneg v)
  exact (integrable_const K).mono' (continuous_kinetic_fibre hβ v E).aestronglyMeasurable
    (.of_forall fun k => hK v le_rfl k (E k))

theorem joint_zone_kinetic {L : Lattice} {β μ W : ℝ} (hβ : 0 < β) (hW : 0 ≤ W)
    {v : V} {vs : ℕ → V}
    (E : ∀ j, ∀ k : BZ, Eigenbasis L (vs j) k.val) (F : ∀ k : BZ, Eigenbasis L v k.val)
    (hs : ∀ j, ‖vs j‖ ≤ W) (hv : ‖v‖ ≤ W)
    (weak : ∀ f : Cell → ℝ, MemLp f 2 μcell → Tendsto (fun j => ∫ x, vs j x*f x ∂μcell)
      atTop (𝓝 (∫ x, v x*f x ∂μcell))) :
    Tendsto (fun j => physicalZoneField L (fun k => kineticFibre (E j k) β μ)) atTop
      (𝓝 (physicalZoneField L (fun k => kineticFibre (F k) β μ))) := by
  obtain ⟨K,hK⟩ := kineticFibre_ball L hβ μ hW
  letI : TopologicalSpace.SeparableSpace V :=
    (ContinuousMap.toLp_denseRange ℝ μcell ℝ (p:=2) (by norm_num)).separableSpace (ContinuousMap.toLp 2 μcell ℝ).continuous
  exact physicalZoneField_tendsto L (fun j => continuous_kinetic_fibre hβ (vs j) (E j))
    (fun j k => hK _ (hs j) k (E j k)) (fun k => joint_kinetic_fibre hβ hW
      (fun j => E j k) (F k) hs hv weak tendsto_const_nhds)

end ThermalCrystals.ContinuumTarget
