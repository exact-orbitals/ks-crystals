import ThermalCrystals.ContinuumTargetMajorant
import ThermalCrystals.GridGroundClasses
import ThermalCrystals.GridSelectedPositivePotential

/-! The actual Γ ground and positive-potential majorant carry one constant
over all targets and grids. All orbital moments use the same inverse witness. -/
open MeasureTheory Filter Set Metric
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.GridMinimizer
open QuotientThermal

/-- This implication uses the actual spectral second moment and hydrodynamic
identity to control v₊. It also records the fixed Γ representative needed by
the subsequent reverse-power or Euclidean-ball argument. -/
theorem selected_uniform_ground_majorant (L : Lattice) {β m M K p : ℝ}
    (hβ : 0 < β) (hm : 0 < m) (hp : 1 < p) (P : (Cell → ℝ) → Prop)
    (hi : ∀ v, P v → Integrable v μcell) (H : SelectedGroundEstimates L β m M K p P) :
    ∃ B ≥ (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ ρ lap : Cell → ℝ, IsLaplacian L ρ lap →
      (∀ x, m ≤ ρ x ∧ ρ x ≤ M) → eLpNorm lap (ENNReal.ofReal p) μcell ≤ ENNReal.ofReal K →
      ∀ {G}, 0 < G → ∀ v, P v → ∀ R : GridFDRep L β 0 v ρ G,
      ∃ i₀ u, IsCanonicalGridGround R i₀ u ∧ |(R.E 0).ε i₀| ≤ B ∧
        MemLp (groundMajorant v ((R.E 0).ε i₀)) (ENNReal.ofReal (p0 p)) μcell ∧
        eLpNorm (groundMajorant v ((R.E 0).ε i₀)) (ENNReal.ofReal (p0 p)) μcell ≤ ENNReal.ofReal W := by
  obtain ⟨B,hB,_,_,A,_,hs⟩ := H
  let r₂ : {s : ℝ // 0 ≤ s} := ⟨2, by norm_num⟩
  let U := (L.vol*m)⁻¹ * Real.sqrt (L.vol*M*A r₂) + (4*m)⁻¹ * |K|
  have hU : 0 ≤ U := by dsimp [U]; have := vol_pos L; positivity
  refine ⟨B,hB,2*(U+B),by positivity,?_⟩
  intro ρ lap hLap hb hK G hG v hv R
  obtain ⟨i₀,u,hground,he,_,habs⟩ := hs ρ lap hLap hb hK hG v hv R
  have hM : 0 < M := hm.trans_le ((hb 0).1.trans (hb 0).2)
  have hV := (target_potential_integrable (hi v hv) hLap.1 hm.le hb).1
  have hfirst := BottomLower.grid_fd_abs_energy_summable hβ R hG hLap.1 hV
  have hsecond j : Summable fun n => fd β 0 (energy R j n) * |energy R j n|^2 := by
    simpa [r₂] using (habs r₂).1 j
  have hpoint j n : fd β 0 (energy R j n) * (max (energy R j n) 0)^2 ≤
      fd β 0 (energy R j n) * |energy R j n|^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2) (fd_pos _ _ _).le
  have hpos j := Summable.of_nonneg_of_le (fun n => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _))
    (hpoint j) (hsecond j)
  have hC : moment R (fun j n => (max (energy R j n) 0)^2) ≤ A r₂ := by
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (hpos j).tsum_le_tsum (hpoint j) (hsecond j))) (gridWeight_pos hG).le) ?_
    simpa [moment,gridWeight,r₂] using (habs r₂).2
  obtain ⟨hvpos,hvbd⟩ := Hydrodynamic.selected_positivePotential_Lp R hG hp.le hm hM
    (Eventually.of_forall fun x => (hb x).1) (Eventually.of_forall fun x => (hb x).2)
    (hi v hv) hLap hK hfirst hpos hC
  exact ⟨i₀,u,hground,he,groundMajorant_norm (le_min hp.le (by norm_num)) hU he hvpos hvbd⟩

end ThermalCrystals.GridMinimizer
