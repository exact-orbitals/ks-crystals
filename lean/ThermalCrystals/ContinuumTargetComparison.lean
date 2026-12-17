import ThermalCrystals.Uniqueness.GibbsL2Forms
import ThermalCrystals.Uniqueness.Symmetric
import ThermalCrystals.WeakDensityFloor

/-! Grand-canonical comparison for the two continuum forward densities on
the first homotopy segment. They can have different particle numbers. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
open Uniqueness

/-- The two Gibbs comparisons at a common level give antimonotonicity in
physical volume for bounded represented densities and real L² potentials. -/
theorem integrated_density_comparison {L : Lattice} {β μ : ℝ} (hβ : 0 < β)
    {v w r d : Cell → ℝ} (hv : MemLp v 2 μcell) (hw : MemLp w 2 μcell)
    (hr : MemLp r ∞ μcell) (hd : MemLp d ∞ μcell)
    (B : BlochFDRep L β μ v r) (C : BlochFDRep L β μ w d) :
    (∫ x, (v x - w x) * (r x - d x) ∂cellMeasure L) ≤ 0 ∧
    ((∫ x, (v x - w x) * (r x - d x) ∂cellMeasure L) = 0 → v =ᵐ[μcell] w) := by
  have hiv := hv.integrable (by norm_num)
  have hiw := hw.integrable (by norm_num)
  let δ := fun x => v x - w x
  have hiδ : Integrable δ μcell := hiv.sub hiw
  have jB := bloch_density_mul_integrable B hr hiδ
  have jC := bloch_density_mul_integrable C hd hiδ
  let gap (κ : Fin 3 → ℝ) :=
    (∫ x, δ x * fibreDensity β μ (C.E κ) x ∂μcell) -
    (∫ x, δ x * fibreDensity β μ (B.E κ) x ∂μcell)
  have hbound := GibbsFormBounds.of_memLp_two (L := L) hv
  have kbound := GibbsFormBounds.of_memLp_two (L := L) hw
  have hh : ∀ᵐ κ ∂volume.restrict BZ, 0 ≤ gap κ ∧ (gap κ = 0 → v =ᵐ[μcell] w) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet BZ by
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      B.integrable.prod_right_ae, C.integrable.prod_right_ae,
      (bloch_density_mul_integrable B hr hiv.norm).prod_right_ae,
      (bloch_density_mul_integrable B hr hiw.norm).prod_right_ae,
      (bloch_density_mul_integrable C hd hiv.norm).prod_right_ae,
      (bloch_density_mul_integrable C hd hiw.norm).prod_right_ae,
      (bloch_density_mul_integrable B hr hiv).prod_right_ae,
      (bloch_density_mul_integrable B hr hiw).prod_right_ae,
      (bloch_density_mul_integrable C hd hiv).prod_right_ae,
      (bloch_density_mul_integrable C hd hiw).prod_right_ae] with
      κ hκ hB hC havB hawB havC hawC hvB hwB hvC hwC
    have hgap := symmetric_gibbs_of_bounds hbound kbound hκ (B.E κ) (C.E κ) hβ μ μ
      (B.summable κ hκ) (C.summable κ hκ) hB hC havB hawB havC hawC hvB hwB hvC hwC
    refine ⟨by simpa [δ,gap] using hgap, fun hzero => ?_⟩
    have tB := (hbound.occupation hκ (B.E κ) hβ μ).1
    have tC := (kbound.occupation hκ (C.E κ) hβ μ).1
    have same : occupationOperator (hilbertBasis (B.E κ)) (fun i => fd β μ ((B.E κ).ε i)) tB =
        occupationOperator (hilbertBasis (C.E κ)) (fun i => fd β μ ((C.E κ).ε i)) tC := by
      by_contra hn
      have hlt := symmetric_gibbs_strict_of_bounds hbound kbound hκ (B.E κ) (C.E κ) hβ μ μ
        (B.summable κ hκ) (C.summable κ hκ) hB hC havB hawB havC hawC hvB hwB hvC hwC tB tC hn
      exact (ne_of_gt (by simpa [gap,δ] using hlt : 0 < gap κ)) hzero
    have sameGauge := kato_potential_eq_of_fd_operator_eq (B.E κ) (C.E κ)
      hbound.kato kbound.kato hβ tB tC same
    filter_upwards [sameGauge] with x hx
    exact sub_left_inj.mp hx
  have hiGap : Integrable gap (volume.restrict BZ) :=
    jC.integral_prod_left.sub jB.integral_prod_left
  have hiR : Integrable (fun x => δ x * r x) μcell := (memLp_one_iff_integrable.mpr hiδ).integrable_mul hr
  have hiD : Integrable (fun x => δ x * d x) μcell := (memLp_one_iff_integrable.mpr hiδ).integrable_mul hd
  have identity : (∫ x, (v x - w x) * (r x - d x) ∂cellMeasure L) = -(∫ κ in BZ, gap κ) := by
    change (∫ x, δ x * (r x - d x) ∂cellMeasure L) = _
    simp_rw [mul_sub, gap]
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos L).le, smul_eq_mul,
      integral_sub hiR hiD, integral_sub jC.integral_prod_left jB.integral_prod_left,
      ← integral_prod _ jB, ← integral_prod _ jC,
      bloch_density_mul_integral B hr hiδ, bloch_density_mul_integral C hd hiδ]
    ring
  rw [identity]
  have hnon := hh.mono fun _ h => h.1
  refine ⟨neg_nonpos.mpr (integral_nonneg_of_ae hnon), fun hzero => ?_⟩
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnon hiGap).mp (neg_eq_zero.mp hzero)
  let : NeZero (volume.restrict BZ) := ⟨by
    intro hν
    have hν' := congrArg (fun ν : Measure (Fin 3 → ℝ) => ν univ) hν
    simp [volume_BZ] at hν'⟩
  obtain ⟨κ,hκ,hzκ⟩ := (hh.and hz).exists
  exact hκ.2 hzκ

end ThermalCrystals.ContinuumTarget
