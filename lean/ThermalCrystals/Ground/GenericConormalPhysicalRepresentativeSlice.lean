import ThermalCrystals.Ground.GenericConormalTraceSphere
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The physical spherical slice as a Hilbert-valued radial profile -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology
namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
open Classical in
/-- The actual angular slice as a sphere L² class. -/
def physicalSphereProfile (u : Phys → H) (r : ℝ) : Lp H 2 sphMeasure :=
  if h : MemLp (fun ω : sphere (0:Phys) 1 => u (r • (ω:Phys))) 2 sphMeasure then h.toLp _ else 0

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem physicalSphereProfile_of_memLp {u : Phys → H} {r : ℝ}
    (h : MemLp (fun ω : sphere (0:Phys) 1 => u (r • (ω:Phys))) 2 sphMeasure) :
    physicalSphereProfile u r = h.toLp _ := by simp [physicalSphereProfile,h]

omit [CompleteSpace H] in
/-- The sphere L² class depends measurably on radius for any strongly measurable column. -/
theorem stronglyMeasurable_physicalSphereProfile (u : Phys → H) (hs : StronglyMeasurable u) :
    StronglyMeasurable (physicalSphereProfile u) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : IsSeparable sphMeasure := isSeparable_of_sigmaFinite (X := sphere (0:Phys) 1) sphMeasure
  let _ : MeasurableSpace (Lp H 2 sphMeasure) := borel _
  have : BorelSpace (Lp H 2 sphMeasure) := ⟨rfl⟩
  let f := fun z : ℝ × sphere (0:Phys) 1 => u (z.1 • (z.2:Phys))
  have hf : StronglyMeasurable f := hs.comp_measurable (by fun_prop)
  let A := {r : ℝ | MemLp (fun ω : sphere (0:Phys) 1 => f (r,ω)) 2 sphMeasure}
  have ha : A = {r | (∫⁻ ω, ‖f (r,ω)‖ₑ^2 ∂sphMeasure) < ⊤} := by
    ext r
    exact memLp_two_iff_lintegral (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hA : MeasurableSet A := ha ▸ measurableSet_lt (hf.eNorm.pow_const 2).lintegral_prod_right' measurable_const
  apply Measurable.stronglyMeasurable
  apply measurable_of_dist
  intro b
  let distSq := fun r => ∫⁻ ω, ‖f (r,ω)-b ω‖ₑ^2 ∂sphMeasure
  have hb : StronglyMeasurable (fun z : ℝ × sphere (0:Phys) 1 => b z.2) :=
    (Lp.stronglyMeasurable b).comp_measurable measurable_snd
  have hm : Measurable distSq := ((hf.sub hb).eNorm.pow_const 2).lintegral_prod_right'
  have he : (fun r => dist (physicalSphereProfile u r) b) =
      A.piecewise (fun r => Real.sqrt (distSq r).toReal) (fun _ => ‖b‖) := by
    funext r
    by_cases hr : r ∈ A
    · have h : MemLp (fun ω : sphere (0:Phys) 1 => u (r • (ω:Phys))) 2 sphMeasure := hr
      have hd := h.sub (Lp.memLp b)
      have eq : hd.toLp _ = h.toLp _ - b := by rw [MemLp.toLp_sub h (Lp.memLp b), Lp.toLp_coeFn]
      have hs' := lintegral_enorm_sq_eq hd
      change distSq r = ENNReal.ofReal (‖hd.toLp _‖^2) at hs'
      rw [piecewise_eq_of_mem _ _ _ hr,physicalSphereProfile_of_memLp h,dist_eq_norm,hs',eq,
        ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
    · have h : ¬MemLp (fun ω : sphere (0:Phys) 1 => u (r • (ω:Phys))) 2 sphMeasure := hr
      simp [physicalSphereProfile,h,piecewise_eq_of_notMem _ _ _ hr]
  exact he ▸ Measurable.piecewise hA hm.ennreal_toReal.sqrt measurable_const

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- On every slice its L² norm is dominated by the physical spherical mass. There is
equality whenever the mass is finite and the physical slice is measurable. -/
theorem physicalSphereProfile_mass_le (u : Phys → H) (r : ℝ) :
    ‖physicalSphereProfile u r‖ₑ^2 ≤ ∫⁻ ω : sphere (0:Phys) 1, ‖u (r • (ω:Phys))‖ₑ^2 ∂sphMeasure := by
  by_cases h : MemLp (fun ω : sphere (0:Phys) 1 => u (r • (ω:Phys))) 2 sphMeasure
  · rw [physicalSphereProfile_of_memLp h,lintegral_enorm_sq_eq h,←ofReal_norm,←ENNReal.ofReal_pow (norm_nonneg _)]
  · simp [physicalSphereProfile,h]

omit [CompleteSpace H] in
/-- A physical L² column gives a locally square-integrable L²-sphere-valued log profile. -/
theorem physicalSphereProfile_log_memLp (u : Phys → H) (hs : StronglyMeasurable u)
    (hu : MemLp u 2 volume) (z : ℝ) :
    MemLp (fun s => physicalSphereProfile u (Real.exp s)) 2 (volume.restrict (Ioo (z-Real.log 2) (z+Real.log 2))) := by
  have hm := (stronglyMeasurable_physicalSphereProfile u hs).comp_measurable Real.measurable_exp
  apply (memLp_two_iff_lintegral hm.aestronglyMeasurable).mpr
  have hj := logShell_energy_le (hs.eNorm.pow_const 2) (Real.exp z) (Real.exp_pos z)
  simp only [Real.log_exp] at hj
  exact (lintegral_mono (fun s => physicalSphereProfile_mass_le u (Real.exp s))).trans_lt
    (hj.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral _ _).trans_lt
      ((memLp_two_iff_lintegral hs.aestronglyMeasurable).mp hu))))

omit [TopologicalSpace.SeparableSpace H] in
/-- A normalized spherical harmonic extracts a Hilbert-valued coefficient with
operator norm at most one. The real linear structure commutes with radial tests. -/
def sphereCoefficient (e : SphIdx) : Lp H 2 sphMeasure →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ ω, Yk e ω • F ω ∂sphMeasure
      map_add' := by
        intro F G
        rw [←integral_add (integrable_Yk_smul e (integrable_of_memLp_sphere (Lp.memLp F)))
          (integrable_Yk_smul e (integrable_of_memLp_sphere (Lp.memLp G)))]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add F G] with ω h
        change Yk e ω • ((F+G : Lp H 2 sphMeasure) ω) = _
        rw [h,Pi.add_apply,smul_add]
      map_smul' := by
        intro c F
        change _ = c • ∫ ω, Yk e ω • F ω ∂sphMeasure
        rw [←integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c F] with ω h using by simp [h,smul_comm c] }
    1 (fun F => by
      have h := bessel_sphere {e} (Lp.memLp F)
      change ‖∫ ω, Yk e ω • F ω ∂sphMeasure‖ ≤ 1*‖F‖
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa only [Finset.sum_singleton,Lp.toLp_coeFn] using h)

omit [TopologicalSpace.SeparableSpace H] in
theorem sphereCoefficient_physicalSphereProfile (e : SphIdx) {u : Phys → H} {r : ℝ}
    (h : MemLp (fun ω : sphere (0:Phys) 1 => u (r • (ω:Phys))) 2 sphMeasure) :
    sphereCoefficient e (physicalSphereProfile u r) = angCoeff e u r := by
  rw [physicalSphereProfile_of_memLp h]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp] with ω he using congrArg (Yk e ω • ·) he

end ThermalCrystals.Ground.ColumnEngine
