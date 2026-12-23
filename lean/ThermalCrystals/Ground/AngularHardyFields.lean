module

public import ThermalCrystals.Ground.AngularMomentum

/-! # Radial and rotational components of a three-dimensional gradient -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Radial component of a Cartesian gradient, defined as zero at the origin. -/
def radialGradientField (g : Fin 3 → Phys → H) (x : Phys) : H :=
  ∑ j, (x j / ‖x‖) • g j x

/-- Angular momentum component divided by the radius, in the order 01, 02, 12. -/
def rotationGradientField (g : Fin 3 → Phys → H) (j : Fin 3) (x : Phys) : H :=
  (x (angPairA j) / ‖x‖) • g (angPairB j) x - (x (angPairB j) / ‖x‖) • g (angPairA j) x

private theorem dirCoeff_meas (j : Fin 3) : Measurable (fun x : Phys => x j / ‖x‖) := by
  apply Measurable.div _ continuous_norm.measurable
  exact (EuclideanSpace.proj j : Phys →L[ℝ] ℝ).continuous.measurable

/-- Multiplication by one component of the unit direction preserves square integrability. -/
private theorem dirCoeff_memLp (j : Fin 3) {u : Phys → H} (hu : MemLp u 2) :
    MemLp (fun x => (x j / ‖x‖) • u x) 2 := by
  refine hu.norm.mono' ((dirCoeff_meas j).aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
  by_cases hx : x = 0
  · simp [hx]
  · have hle : |x j| ≤ ‖x‖ := PiLp.norm_apply_le x j
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (norm_pos_iff.mpr hx)).mpr hle)

theorem radialGradientField_memLp {g : Fin 3 → Phys → H} (hg : ∀ j, MemLp (g j) 2) :
    MemLp (radialGradientField g) 2 :=
  memLp_finsetSum _ fun j _ => dirCoeff_memLp j (hg j)

theorem rotationGradientField_memLp {g : Fin 3 → Phys → H} (hg : ∀ j, MemLp (g j) 2) (k : Fin 3) :
    MemLp (rotationGradientField g k) 2 :=
  (dirCoeff_memLp (angPairA k) (hg (angPairB k))).sub (dirCoeff_memLp (angPairB k) (hg (angPairA k)))

theorem stronglyMeasurable_radialGradientField {g : Fin 3 → Phys → H}
    (hg : ∀ j, StronglyMeasurable (g j)) : StronglyMeasurable (radialGradientField g) := by
  exact Finset.stronglyMeasurable_fun_sum (f := fun j x => (x j / ‖x‖) • g j x) Finset.univ
      (fun j _ => (dirCoeff_meas j).stronglyMeasurable.smul (hg j))

theorem stronglyMeasurable_rotationGradientField {g : Fin 3 → Phys → H}
    (hg : ∀ j, StronglyMeasurable (g j)) (k : Fin 3) : StronglyMeasurable (rotationGradientField g k) :=
  ((dirCoeff_meas _).stronglyMeasurable.smul (hg (angPairB k))).sub
    ((dirCoeff_meas _).stronglyMeasurable.smul (hg (angPairA k)))

private theorem three_gradient_sq (p : Fin 3 → ℝ) (u : Fin 3 → H) :
    ‖∑ i, p i • u i‖^2 + ∑ k, ‖p (angPairA k) • u (angPairB k) - p (angPairB k) • u (angPairA k)‖^2 =
      (∑ i, (p i)^2) * ∑ i, ‖u i‖^2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  simp only [Fin.sum_univ_three, angPairA, angPairB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_add_sq_real, norm_sub_sq_real,
    inner_add_left, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm (u 1) (u 0), real_inner_comm (u 2) (u 0), real_inner_comm (u 2) (u 1)]
  ring

/-- The radius and the three infinitesimal rotations account for the full Cartesian energy. -/
theorem radial_rotation_energy_pointwise (g : Fin 3 → Phys → H) {x : Phys} (hx : x ≠ 0) :
    ‖radialGradientField g x‖^2 + ∑ j, ‖rotationGradientField g j x‖^2 = ∑ i, ‖g i x‖^2 := by
  have hu : ∑ i : Fin 3, (x i / ‖x‖)^2 = 1 := by
    simp only [div_pow, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  exact (three_gradient_sq (fun i => x i / ‖x‖) (fun i => g i x)).trans (by rw [hu, one_mul])

/-- Integrated decomposition, valid for any representatives of the Cartesian L² fields. -/
theorem radial_rotation_energy {g : Fin 3 → Phys → H} (hg : ∀ j, MemLp (g j) 2) :
    (∫⁻ x, ‖radialGradientField g x‖ₑ^2) + (∑ j, ∫⁻ x, ‖rotationGradientField g j x‖ₑ^2) =
      ∫⁻ x, ∑ j, ‖g j x‖ₑ^2 := by
  rw [← lintegral_finsetSum' _ (fun j _ => (rotationGradientField_memLp hg j).aestronglyMeasurable.eNorm.pow_const 2),
    ← lintegral_add_left' ((radialGradientField_memLp hg).aestronglyMeasurable.eNorm.pow_const 2)]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0 : Phys)] with x hx
  have h := congrArg ENNReal.ofReal (radial_rotation_energy_pointwise g hx)
  simpa only [ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm] using h

end ThermalCrystals.Ground
