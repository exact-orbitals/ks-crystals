import ThermalCrystals.Ground.PhysicalGroundFirstGainSourceMode
import ThermalCrystals.Ground.PhysicalLiftedCuspLocalData
import ThermalCrystals.Ground.LiftWeightedSuccessor

/-! # The compact Coulomb gauge on a localized real form source -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity
open ColumnEngine
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem realMode_local_map (d : ℕ) (Y : Fin (2*d+1)) (L : F →L[ℝ] F) (u q : Column 3 F)
    (b : ℝ) (rep : ∀ᵐ x ∂volume, x∈ball (0:Phys) b → q x = L (u x)) :
    ∀ᵐ x ∂volume, x∈ball (0:PartialWaveSpace d) b →
      normalizedRealMode d Y q x=L (normalizedRealMode d Y u x) := by
  let k : SphIdx := ⟨d,Y⟩
  have agree : ∀ᵐ x ∂volume, x∈ball (0:Phys) b → q x=L.compLpL 2 volume u x := by
    filter_upwards [L.coeFn_compLpL u,rep] with x a h hx
    exact (h hx).trans a.symm
  have spheres := ae_sphere_of_ae agree
  have rad : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), r<b →
      realModeCoefficient k q r=L (realModeCoefficient k u r) := by
    filter_upwards [spheres,ae_restrict_mem measurableSet_Ioi,realModeCoefficient_map L k u] with r h hr comm low
    rw [←comm,realModeCoefficient,realModeCoefficient]
    apply integral_congr_ae
    filter_upwards [h] with ω row
    have hn : ‖r • (ω:Phys)‖=r := by simp [norm_smul,abs_of_pos (show 0<r from hr)]
    rw [row (by simpa [mem_ball,hn] using low)]
  filter_upwards [ae_lifted_radius d rad] with x e hx
  simp only [normalizedRealMode,map_smul]
  rw [e (by simpa [mem_ball] using hx)]

omit [CompleteSpace F] in
private theorem id_on_column {n : ℕ} (u : Column n F) : (ContinuousLinearMap.id ℝ F).compLpL 2 volume u=u :=
  Lp.ext ((ContinuousLinearMap.id ℝ F).coeFn_compLpL u)

private theorem cutoff_smaller_radius {n : ℕ} (θ : Cutoff n) {b : ℝ} (hb : 0<b)
    (sub : tsupport θ ⊆ ball 0 b) : ∃ r, 0<r ∧ r<b ∧ tsupport θ ⊆ ball 0 r := by
  by_cases ne : (tsupport θ).Nonempty
  · obtain ⟨z,hz,max⟩ := θ.hasCompactSupport.exists_isMaxOn ne continuous_norm.continuousOn
    have iz : ‖z‖<b := by simpa [mem_ball] using sub hz
    refine ⟨(‖z‖+b)/2,by positivity,by linarith,?_⟩
    intro y hy
    have hd : ‖y‖≤‖z‖ := max hy
    simpa [mem_ball] using (show ‖y‖<(‖z‖+b)/2 by linarith)
  · refine ⟨b/2,by positivity,by linarith,?_⟩
    exact fun y hy => (ne ⟨y,hy⟩).elim

end ThermalCrystals.Ground.LiftRegularity
