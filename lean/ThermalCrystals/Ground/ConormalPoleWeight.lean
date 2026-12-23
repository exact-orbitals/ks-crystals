module

public import ThermalCrystals.Ground.ConormalLaplacian
public import ThermalCrystals.RegularizedDistance

/-! # Regularized Coulomb weights along rotations and dilations -/

@[expose] public noncomputable section
open MeasureTheory Set Filter InnerProductSpace CoulombSystems.ProbeHydrogen
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

/-- Homogeneity of 1/r under the given conormal field. -/
def ConormalGenerator.radialDegree : ConormalGenerator → ℝ
  | .dilation => 1
  | .rotation _ => 0

/-- The inverse of the regularized radial distance. -/
private abbrev cpole (δ : ℝ) (x : Phys) : ℝ := (regDist δ x)⁻¹

private theorem cpole_smooth {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (cpole δ) :=
  (contDiff_regDist hδ).inv (fun x => (regDist_pos hδ x).ne')

private theorem cpole_dir {δ : ℝ} (hδ : 0 < δ) (x v : Phys) :
    fderiv ℝ (cpole δ) x v = -(regDist δ x)^(-3:ℤ)*inner ℝ x v := by
  have h := (hasFDerivAt_regDist_zpow hδ (-1) x).fderiv
  simp only [zpow_neg_one] at h
  rw [show fderiv ℝ (cpole δ) x = _ from h]
  simp [innerSL_apply_apply]

private theorem rotation_orthogonal (j : Fin 3) (x : Phys) : inner ℝ x (rotationGenerator j x) = 0 := by
  simp [rotationGenerator,inner_sub_right,inner_smul_right,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right,mul_comm]

private theorem conormal_cpole {δ : ℝ} (hδ : 0 < δ) (V : ConormalGenerator) (x : Phys) :
    V.testDerivative (cpole δ) x = -V.radialDegree*(‖x‖^2/(regDist δ x)^2)*cpole δ x := by
  cases V with
  | dilation =>
    rw [ConormalGenerator.testDerivative_dilation,cpole_dir hδ x x,real_inner_self_eq_norm_sq]
    simp only [ConormalGenerator.radialDegree,cpole,neg_one_mul]
    have hp := (regDist_pos hδ x).ne'
    field_simp [hp]
  | rotation j =>
    rw [←rotation_testVector j,cpole_dir hδ x _,rotation_orthogonal,mul_zero]
    simp [ConormalGenerator.radialDegree]

/-- A positive regularization sequence tending to zero. -/
private def step (n : ℕ) : ℝ := 1/((n:ℝ)+1)
private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem pole_radius_cap {δ : ℝ} (hδ : 0 < δ) (x : Phys) (hx : x ≠ 0) :
    0 ≤ cpole δ x ∧ cpole δ x ≤ ‖x‖⁻¹ ∧
    0 ≤ ‖x‖^2/(regDist δ x)^2 ∧ ‖x‖^2/(regDist δ x)^2 ≤ 1 := by
  have h : ‖x‖ ≤ regDist δ x := (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg δ])
  refine ⟨inv_nonneg.mpr (regDist_pos hδ x).le,inv_anti₀ (norm_pos_iff.mpr hx) h,by positivity,?_⟩
  rw [div_le_one (sq_pos_of_pos (regDist_pos hδ x))]
  exact pow_le_pow_left₀ (norm_nonneg x) h 2

private theorem pole_radius_limits {x : Phys} (hx : x ≠ 0) :
    Tendsto (fun n => cpole (step n) x) atTop (𝓝 ‖x‖⁻¹) ∧
      Tendsto (fun n => ‖x‖^2/(regDist (step n) x)^2) atTop (𝓝 1) := by
  have h₀ : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : Tendsto (fun n => regDist (step n) x) atTop (𝓝 ‖x‖) := by
    have hh := ((tendsto_const_nhds (x:=‖x‖^2)).add (h₀.pow 2)).sqrt
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq (norm_nonneg x),regDist] using hh
  refine ⟨h.inv₀ (norm_ne_zero_iff.mpr hx),?_⟩
  have hpos : ‖x‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [←div_self hpos]
  exact (tendsto_const_nhds (x:=‖x‖^2)).div (h.pow 2) hpos

/-- Simultaneously regularize 1/r and the radial derivative of the regularization.
The multipliers b and c remain between zero and one, and converge to one a.e.
These bounds apply to both signs of the original form pairing. -/
theorem exists_conormal_pole_masks :
    ∃ (b c : ℕ → Phys → ℝ) (p : ℕ → Phys → ℝ),
      (∀ n, ContDiff ℝ ∞ (p n) ∧ Measurable (b n) ∧ Measurable (c n)) ∧
      (∀ᵐ x ∂(volume : Measure Phys), (∀ n, 0 ≤ b n x ∧ b n x ≤ 1 ∧ 0 ≤ c n x ∧ c n x ≤ 1 ∧
        p n x = b n x*‖x‖⁻¹ ∧ ∀ V : ConormalGenerator,
          V.testDerivative (p n) x = -V.radialDegree*c n x*p n x) ∧
        Tendsto (fun n => b n x) atTop (𝓝 1) ∧ Tendsto (fun n => c n x) atTop (𝓝 1)) := by
  let p := fun n => cpole (step n)
  let b := fun n (x : Phys) => ‖x‖*p n x
  let c := fun n (x : Phys) => ‖x‖^2/(regDist (step n) x)^2
  refine ⟨b,c,p,fun n => ⟨cpole_smooth (step_pos n),continuous_norm.measurable.mul
    (cpole_smooth (step_pos n)).continuous.measurable,
    (continuous_norm.measurable.pow_const _).div ((contDiff_regDist (step_pos n)).continuous.measurable.pow_const _)⟩,?_⟩
  filter_upwards [volume.ae_ne (0:Phys)] with x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨h₁,h₂⟩ := pole_radius_limits hx
  refine ⟨fun n => ?_,?_,h₂⟩
  · obtain ⟨hp,hle,hc,hc'⟩ := pole_radius_cap (step_pos n) x hx
    refine ⟨mul_nonneg hr.le hp,(mul_le_mul_of_nonneg_left hle hr.le).trans_eq (mul_inv_cancel₀ hr.ne'),hc,hc',?_,
      fun V => conormal_cpole (step_pos n) V x⟩
    dsimp [b]
    field_simp
  · rw [←mul_inv_cancel₀ hr.ne']
    exact tendsto_const_nhds.mul h₁

end ThermalCrystals.Ground.ColumnRegularity
