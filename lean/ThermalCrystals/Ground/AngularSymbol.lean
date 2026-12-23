module

public import ThermalCrystals.Ground.PolarTestFunctions

/-! # The angular harmonic multiplier and its inverse-radius Cartesian gradient -/

@[expose] public noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.ColumnRegularity

/-- The spherical harmonic evaluated on the unit direction of a nonzero tag coordinate. -/
def unitHarmonic (k : SphIdx) (x : Phys) : ℝ := Yk k (‖x‖⁻¹ • x)

theorem unitHarmonic_smooth (k : SphIdx) {x : Phys} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (unitHarmonic k) x :=
  (contDiff_peval (Ypoly k)).contDiffAt.comp x
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)

theorem unitHarmonic_scale (k : SphIdx) {c : ℝ} (hc : 0 < c) (x : Phys) :
    unitHarmonic k (c • x) = unitHarmonic k x := by
  simp only [unitHarmonic,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne',mul_one]

private theorem norm_direction_mem (x : Phys) (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : Phys) 1 := by
  simp [norm_smul, norm_ne_zero_iff.mpr hx]

/-- The normalized harmonic is bounded, and its derivative has inverse-distance growth. -/
theorem unitHarmonic_bounds (k : SphIdx) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Phys, x ≠ 0 →
    |unitHarmonic k x| ≤ C ∧ ∀ v : Phys, |fderiv ℝ (unitHarmonic k) x v| ≤ C*‖x‖⁻¹*‖v‖ := by
  obtain ⟨C,hC⟩ := exists_bound_Yk k
  have hc : ContinuousOn (fderiv ℝ (unitHarmonic k)) (sphere (0 : Phys) 1) := by
    intro x hx
    have h0 : x ≠ 0 := by rintro rfl; simp at hx
    exact ((unitHarmonic_smooth k h0).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_sphere (0 : Phys) 1).exists_bound_of_continuousOn hc
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro x hx
  let c := ‖x‖⁻¹
  have hc' : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
  have hu : c • x ∈ sphere (0 : Phys) 1 := norm_direction_mem x hx
  have hs : (fun z => unitHarmonic k (c • z)) = unitHarmonic k := funext (unitHarmonic_scale k hc')
  have huc := (unitHarmonic_smooth k (smul_ne_zero hc'.ne' hx)).differentiableAt (by simp)
  have hf := huc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  change HasFDerivAt (fun z => unitHarmonic k (c • z)) _ x at hf
  rw [hs] at hf
  refine ⟨(hC ⟨_,hu⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro v
  rw [hf.fderiv]
  change |fderiv ℝ (unitHarmonic k) (c • x) (c • v)| ≤ _
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hc']
  have hh := (fderiv ℝ (unitHarmonic k) (c • x)).le_opNorm v
  change |fderiv ℝ (unitHarmonic k) (c • x) v| ≤ _ at hh
  have hd : ‖fderiv ℝ (unitHarmonic k) (c • x)‖ ≤ max 0 (max C D) :=
    (hD _ hu).trans ((le_max_right _ _).trans (le_max_right _ _))
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hc'.le).trans_eq
  dsimp [c]
  ring

end ThermalCrystals.Ground.ColumnRegularity
