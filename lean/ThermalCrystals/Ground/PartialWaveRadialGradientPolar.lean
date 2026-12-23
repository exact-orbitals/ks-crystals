module

public import ThermalCrystals.Ground.PolarTestFunctions
public import ThermalCrystals.Ground.PartialWaveRadialGradientBase

/-! # Bochner polar integration for lifted partial waves -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff
namespace ThermalCrystals.Ground

/-- Polar integration in the lifted Euclidean dimension with the surface measure. -/
theorem partialWave_integral_polar (d : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : EuclideanSpace ℝ (Fin (2*d+3)) → E} (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0:ℝ), r^(2*d+2) •
      (∫ u : sphere (0:EuclideanSpace ℝ (Fin (2*d+3))) 1, F (r • (u:EuclideanSpace ℝ (Fin (2*d+3))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).toSphere) := by
  let ν := Measure.volumeIoiPow (2*d+2)
  let e := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (2*d+3)))
  have hpunct : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2*d+3)))) := (measurableSet_singleton 0).compl
  have he : MeasurePreserving e ((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).comap (↑)) ((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).toSphere.prod ν) := by
    have h := (volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).measurePreserving_homeomorphUnitSphereProd
    simpa [e, ν, finrank_euclideanSpace] using h
  let G : sphere (0 : (EuclideanSpace ℝ (Fin (2*d+3)))) 1 × Ioi (0 : ℝ) → E := fun p => F ((p.2 : ℝ) • (p.1 : (EuclideanSpace ℝ (Fin (2*d+3)))))
  have hcomp (z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2*d+3))))) : G (e z) = F z := by
    have hz : (z : (EuclideanSpace ℝ (Fin (2*d+3)))) ≠ 0 := z.2
    have hn : 0 < ‖(z : (EuclideanSpace ℝ (Fin (2*d+3))))‖ := norm_pos_iff.2 hz
    simp only [G, e, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hFi : Integrable (F ∘ ((↑) : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2*d+3)))) → (EuclideanSpace ℝ (Fin (2*d+3))))) ((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal hpunct).1 hF.integrableOn
  have hGi : Integrable G ((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).toSphere.prod ν) := by
    rw [← he.integrable_comp_emb (Homeomorph.measurableEmbedding e)]
    exact hFi.congr (ae_of_all _ fun z => (hcomp z).symm)
  calc ∫ x, F x
      = ∫ z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2*d+3)))), F z ∂((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).comap (↑)) := by
        rw [integral_subtype_comap hpunct (fun x => F x), restrict_compl_singleton]
    _ = ∫ z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (2*d+3)))), G (e z) ∂((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).comap (↑)) := by
        simp only [hcomp]
    _ = ∫ p, G p ∂((volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).toSphere.prod ν) := he.integral_comp (Homeomorph.measurableEmbedding e) G
    _ = ∫ r : Ioi (0 : ℝ), ∫ u, G (u, r) ∂(volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).toSphere ∂ν := integral_prod_symm G hGi
    _ = _ := by
        simp only [ν, Measure.volumeIoiPow, ENNReal.ofReal, G]
        rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
          (fun a : ℝ => Real.toNNReal (a ^ (2*d+2)) • (∫ u, F (a • (u : (EuclideanSpace ℝ (Fin (2*d+3))))) ∂(volume : Measure (EuclideanSpace ℝ (Fin (2*d+3)))).toSphere))]
        · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _)]
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- Smooth ambient families can be integrated over a fixed sphere without working in
sphere coordinates. This includes parameter values at the centre. -/
theorem sphere_parametric_smooth {E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {F : ℝ × E → B} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun r : ℝ => ∫ u : sphere (0:E) 1, F (r,(u:E)) ∂(volume : Measure E).toSphere) := by
  let S := sphere (0:E) 1
  let μ := Measure.map ((↑) : S → E) (volume : Measure E).toSphere
  have hm : μ S ≠ ⊤ := by
    rw [show μ = _ from rfl, Measure.map_apply measurable_subtype_coe (isClosed_sphere.measurableSet)]
    exact measure_ne_top _ _
  have h := ContDiff.parametric_integral (f := fun (r:ℝ) (x:E) => F (r,x))
    (isCompact_sphere (0:E) 1) (Subset.rfl) hm hF
  convert h using 1
  ext r
  rw [show μ = _ from rfl, (MeasurableEmbedding.subtype_coe (isClosed_sphere.measurableSet)).setIntegral_map]
  change _ = ∫ u : S in {u : S | u.val ∈ S}, F (r,u.val) ∂(volume : Measure E).toSphere
  rw [show {u : S | u.val ∈ S} = univ from eq_univ_of_forall fun u => u.property, setIntegral_univ]

end ThermalCrystals.Ground
