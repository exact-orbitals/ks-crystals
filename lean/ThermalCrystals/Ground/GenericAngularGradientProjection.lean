import ThermalCrystals.Ground.GenericAngularGradientTransfer
import ThermalCrystals.Ground.GenericAngularHarmonicTest
import ThermalCrystals.Ground.GenericAngularProjectionsH1

/-! # The physical angular projection commutes with radial and rotational derivatives -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev radialMeasure := (volume : Measure ℝ).restrict (Ioi 0)
private abbrev keep (e d : ℕ) : ℝ := if e=d then 1 else 0

omit [CompleteSpace H] in
private theorem coeff_congr (e : SphIdx) {u v : Phys → H} (h : u =ᵐ[(volume : Measure Phys)] v) :
    angCoeff e u =ᵐ[radialMeasure] angCoeff e v := by
  filter_upwards [ae_sphere_of_ae h] with r hr
  exact integral_congr_ae (hr.mono fun w hw => congrArg (Yk e w • ·) hw)

private theorem coeff_proj (e : SphIdx) (d : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ∀ᵐ r ∂radialMeasure, angCoeff e (angularProj d u) r = keep e.1 d • angCoeff e u r := by
  filter_upwards [coeff_congr e (coeFn_angularProj d u), ae_restrict_mem measurableSet_Ioi] with r hr (hr0 : 0 < r)
  rw [hr,angCoeff_partialWave e d u hr0]
  by_cases h : e.1 = d <;> simp [keep,h]

private theorem class_eq_of_coeff [TopologicalSpace.SeparableSpace H] {u v : Lp H 2 (volume : Measure Phys)}
    (h : ∀ e : SphIdx, angCoeff e u =ᵐ[radialMeasure] angCoeff e v) : u = v := by
  have hP (d : ℕ) : angularProj d u = angularProj d v := by
    apply Lp.ext
    refine (coeFn_angularProj d u).trans ((?_ : partialWave d u =ᵐ[volume] partialWave d v).trans (coeFn_angularProj d v).symm)
    have hh := ae_of_ae_radius (ae_all_iff.mpr fun i : Fin (2*d+1) => h ⟨d,i⟩)
    filter_upwards [hh] with x hxi
    simp only [partialWave, hxi]
  have hU := tendsto_sum_angularProj u
  simp_rw [hP] at hU
  exact tendsto_nhds_unique hU (tendsto_sum_angularProj v)

private theorem coeff_tail (e : SphIdx) (k : ℕ) (u : Lp H 2 (volume : Measure Phys)) :
    ∀ᵐ r ∂radialMeasure, angCoeff e (angularTail k u) r = (if e.1 < k then (0:ℝ) else 1) • angCoeff e u r := by
  have h := coeff_proj e e.1 (angularTail k u)
  rw [angularProj_angularTail] at h
  by_cases hd : e.1 < k
  · simp only [hd,↓reduceIte,keep,one_smul,zero_smul] at h ⊢
    have hz := coeff_congr e (Lp.coeFn_zero H 2 (volume : Measure Phys))
    filter_upwards [h,hz] with r hr hz
    rw [←hr,hz]
    simp [angCoeff]
  · simp only [hd,↓reduceIte,keep,one_smul] at h ⊢
    filter_upwards [h, coeff_proj e e.1 u] with r hr hU
    exact hr.symm.trans (by simpa [keep] using hU)

private theorem eq_map_of_coeff [TopologicalSpace.SeparableSpace H] {u v : Phys → H}
    (hu : MemLp u 2 (volume : Measure Phys)) (hv : MemLp v 2 (volume : Measure Phys))
    (T : Lp H 2 (volume : Measure Phys) → Lp H 2 (volume : Measure Phys)) (m : ℕ → ℝ)
    (hT : ∀ (e : SphIdx) (u), ∀ᵐ r ∂radialMeasure, angCoeff e (T u) r = m e.1 • angCoeff e u r)
    (h : ∀ e : SphIdx, ∀ᵐ r ∂radialMeasure, angCoeff e u r = m e.1 • angCoeff e v r) :
    hu.toLp _ = T (hv.toLp _) := by
  apply class_eq_of_coeff
  intro e
  filter_upwards [coeff_congr e hu.coeFn_toLp, coeff_congr e hv.coeFn_toLp,
    hT e (hv.toLp _), h e] with r hu' hv' hP he
  rw [hu',hP,hv',he]

/-- Radial derivative of the Cartesian Sobolev representative, as an actual physical L² class. -/
def radialGradLp (g : Fin 3 → Lp H 2 (volume : Measure Phys)) : Lp H 2 (volume : Measure Phys) :=
  (radialGradientField_memLp (fun j => Lp.memLp (g j))).toLp _

/-- Normalized angular rotation of the Cartesian gradient, as a physical L² class. -/
def rotationGradLp (g : Fin 3 → Lp H 2 (volume : Measure Phys)) (j : Fin 3) : Lp H 2 (volume : Measure Phys) :=
  (rotationGradientField_memLp (fun i => Lp.memLp (g i)) j).toLp _

variable [TopologicalSpace.SeparableSpace H]

private theorem radialGradLp_map
    (T : Lp H 2 (volume : Measure Phys) → Lp H 2 (volume : Measure Phys)) (m : ℕ → ℝ)
    (hT : ∀ (e : SphIdx) (u), ∀ᵐ r ∂radialMeasure, angCoeff e (T u) r = m e.1 • angCoeff e u r)
    (u : Lp H 2 (volume : Measure Phys)) (g h : Fin 3 → Lp H 2 (volume : Measure Phys))
    (wu : HasHilbertWeakGradient u (fun j => g j)) (wp : HasHilbertWeakGradient (T u) (fun j => h j)) :
    radialGradLp h = T (radialGradLp g) := by
  apply eq_map_of_coeff _ _ T m hT
  intro e
  exact radialCoefficient_transfer e _ (Lp.memLp u) (Lp.memLp (T u))
    (fun j => Lp.memLp (g j)) (fun j => Lp.memLp (h j)) wu wp (hT e u)

private theorem rotationGradLp_map
    (T : Lp H 2 (volume : Measure Phys) → Lp H 2 (volume : Measure Phys)) (m : ℕ → ℝ)
    (hT : ∀ (e : SphIdx) (u), ∀ᵐ r ∂radialMeasure, angCoeff e (T u) r = m e.1 • angCoeff e u r)
    (u : Lp H 2 (volume : Measure Phys)) (g h : Fin 3 → Lp H 2 (volume : Measure Phys))
    (wu : HasHilbertWeakGradient u (fun j => g j)) (wp : HasHilbertWeakGradient (T u) (fun j => h j)) (j : Fin 3) :
    rotationGradLp h j = T (rotationGradLp g j) := by
  apply eq_map_of_coeff _ _ T m hT
  intro e
  let v := T u
  let p := Ypoly e
  have hp : p ∈ harmSpace e.1 := sphHarmPoly_mem _ _
  have hr (w : Lp H 2 (volume : Measure Phys)) :=
    ae_memLp_sphereSlice (Lp.stronglyMeasurable w) ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable w)).mp (Lp.memLp w))
  have hkeep := ae_all_iff.mpr fun i : Fin (2*e.1+1) => hT ⟨e.1,i⟩ u
  filter_upwards [ae_restrict_mem measurableSet_Ioi,hr u,hr v,hkeep,
    rotationCoefficient_ibp (mem_harmSpace.mp hp).1 (Lp.memLp u) (fun i => Lp.memLp (g i)) wu j,
    rotationCoefficient_ibp (mem_harmSpace.mp hp).1 (Lp.memLp v) (fun i => Lp.memLp (h i)) wp j]
    with r (hr0 : 0 < r) hu hv hY hG hH
  have t := harmonic_test_transfer (angL_mem_harmSpace hp j) (m e.1)
    (integrable_of_memLp_sphere hv) (integrable_of_memLp_sphere hu) hY
  rw [hG,hH,smul_neg,neg_inj,smul_comm (m e.1) r] at t
  exact (smul_right_injective H hr0.ne') t

/-- Radial and angular components of a weak Cartesian gradient commute with the high tail. -/
theorem gradient_angularTail (k : ℕ) (u : Lp H 2 (volume : Measure Phys)) (g h : Fin 3 → Lp H 2 (volume : Measure Phys))
    (wu : HasHilbertWeakGradient u (fun j => g j)) (wp : HasHilbertWeakGradient (angularTail k u) (fun j => h j)) :
    radialGradLp h = angularTail k (radialGradLp g) ∧
    ∀ j, rotationGradLp h j = angularTail k (rotationGradLp g j) :=
  ⟨radialGradLp_map _ (fun e => if e<k then 0 else 1) (fun e => coeff_tail e k) u g h wu wp,
   rotationGradLp_map _ (fun e => if e<k then 0 else 1) (fun e => coeff_tail e k) u g h wu wp⟩

end ThermalCrystals.Ground.ColumnEngine
