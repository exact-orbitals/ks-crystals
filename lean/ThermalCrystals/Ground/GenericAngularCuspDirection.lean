import ThermalCrystals.Ground.GenericAngularCuspGauge
import ThermalCrystals.Ground.ColumnHardy

/-! # Cartesian weak derivatives of the physical Coulomb direction -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal
namespace ThermalCrystals.Ground.ColumnEngine
private abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Cartesian derivative of the i-th component of the radial unit vector.
The chosen value at the origin is immaterial for distributions in dimension at least two. -/
def cuspDirectionDerivative {n : ℕ} (i j : Fin n) (x : X n) : ℝ :=
  ((if i=j then 1 else 0)-cuspDirection i x*cuspDirection j x)/‖x‖

theorem cuspDirection_partial {n : ℕ} (i j : Fin n) {x : X n} (hx : x≠0) :
    fderiv ℝ (cuspDirection i) x (EuclideanSpace.single j 1)=cuspDirectionDerivative i j x := by
  classical
  have z := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (cusp_norm_hasFDerivAt hx)
  have h := (EuclideanSpace.proj i : X n →L[ℝ] ℝ).hasFDerivAt.mul z
  change HasFDerivAt (fun x : X n => x i * ‖x‖⁻¹) _ x at h
  rw [show cuspDirection i=(fun x : X n => x i*‖x‖⁻¹) by funext; simp [cuspDirection,div_eq_mul_inv]]
  rw [h.fderiv]
  simp [cuspDirectionDerivative,cuspDirection,EuclideanSpace.inner_single_right,PiLp.single_apply,eq_comm]
  split <;> field_simp [norm_ne_zero_iff.mpr hx] <;> ring

theorem cuspDirection_sq_sum {n : ℕ} {x : X n} (hx : x≠0) :
    ∑ i, (cuspDirection i x)^2=1 := by
  simp only [cuspDirection,div_pow,←Finset.sum_div,←EuclideanSpace.real_norm_sq_eq,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

theorem cuspDirection_divergence {n : ℕ} {x : X n} (hx : x≠0) :
    ∑ i, cuspDirectionDerivative i i x = ((n:ℝ)-1)/‖x‖ := by
  simp only [cuspDirectionDerivative,ite_true,←Finset.sum_div,Finset.sum_sub_distrib,←sq,
    cuspDirection_sq_sum hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Weak derivatives of a unit-direction multiplier through the pole. The only
singular L² term is the usual Hardy quotient of the undifferentiated column. -/
theorem cuspDirection_weakGradient {n : ℕ} (hn : 2≤n) (i : Fin n)
    {u : X n → H} {du : Fin n → X n → H} (mu : MemLp u 2 volume) (md : ∀ j, MemLp (du j) 2 volume)
    (weak : HasHilbertWeakGradientN u du) (hardy : MemLp (fun x => ‖x‖⁻¹ • u x) 2 volume) :
    let D := fun j x => cuspDirectionDerivative i j x • u x + cuspDirection i x • du j x
    (∀ j, MemLp (D j) 2 volume) ∧ HasHilbertWeakGradientN (fun x => cuspDirection i x • u x) D := by
  intro D
  have mD (j : Fin n) : MemLp (D j) 2 volume := by
    let C := fun x : X n => (if i=j then (1:ℝ) else 0)-cuspDirection i x*cuspDirection j x
    have mC : MemLp C ∞ volume := (memLp_top_const (μ:=volume) _).sub
      ((cuspDirection_memLp_top i).mul (cuspDirection_memLp_top j))
    have h := (mC.smul (r:=2) hardy).add ((cuspDirection_memLp_top i).smul (r:=2) (md j))
    change MemLp (fun x => C x • (‖x‖⁻¹ • u x) + cuspDirection i x • du j x) 2 volume at h
    simpa only [D,cuspDirectionDerivative,div_eq_mul_inv,C,smul_smul] using h
  refine ⟨mD,weakGradient_smul_off_pole hn _ (fun x hx => ?_) (fun _ hx j => cuspDirection_partial i j hx)
    mu md weak ((cuspDirection_memLp_top i).smul mu) mD⟩
  exact (EuclideanSpace.proj i : X n →L[ℝ] ℝ).contDiff.contDiffAt.div
    (contDiffAt_id.norm ℝ hx) (norm_ne_zero_iff.mpr hx)

/-- The inverse-radius premise follows from the physical three-dimensional Hilbert
Hardy inequality for every native weak column. -/
theorem cuspGauge_hardy {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] {u : Phys → K} {du : Fin 3 → Phys → K}
    (mu : MemLp u 2 volume) (md : ∀ j, MemLp (du j) 2 volume) (weak : HasHilbertWeakGradient u du) :
    MemLp (fun x => ‖x‖⁻¹ • u x) 2 volume := by
  have sm := continuous_norm.measurable.inv.aestronglyMeasurable.smul mu.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm sm).mpr
  change Integrable (fun x => ‖‖x‖⁻¹ • u x‖^2) volume
  simpa only [sub_zero,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,mul_pow,inv_pow,div_eq_mul_inv,mul_comm] using
    hardy_hilbert_integrable 0 mu md weak

end ThermalCrystals.Ground.ColumnEngine
