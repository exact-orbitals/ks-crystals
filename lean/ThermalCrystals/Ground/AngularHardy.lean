module

public import ThermalCrystals.Ground.AngularHardyEnergy
public import ThermalCrystals.Ground.AngularCoefficientRadialDerivative
public import ThermalCrystals.Ground.AngularCoefficientRotation

/-! # Sharp Hardy inequality on the tail of the angular spectrum -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace ContDiff
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- Add the one-dimensional radial constant to the first allowed spherical eigenvalue. -/
private theorem combine_angular_energies (k : ℕ) (W R T : ℝ≥0∞)
    (hr : W ≤ 4 * R) (ht : ENNReal.ofReal ((k:ℝ) * (k+1)) * W ≤ T) :
    W ≤ ENNReal.ofReal ((k + 1/2 : ℝ)⁻¹ ^ 2) * (R + T) := by
  let c := (k:ℝ) + 1/2
  have hc : 0 < c := by dsimp [c]; positivity
  have normc : ENNReal.ofReal (c⁻¹^2) * ENNReal.ofReal (c^2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, inv_mul_cancel₀ hc.ne']
    norm_num
  have splitc : ENNReal.ofReal (c^2) = (4:ℝ≥0∞)⁻¹ + ENNReal.ofReal ((k:ℝ)*(k+1)) := by
    rw [show c^2 = 1/4+(k:ℝ)*(k+1) by dsimp [c]; ring,
      ENNReal.ofReal_add (by norm_num) (by positivity)]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hrad : (4:ℝ≥0∞)⁻¹ * W ≤ R := calc
    _ ≤ (4:ℝ≥0∞)⁻¹ * (4 * R) := mul_le_mul_right hr _
    _ = R := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  calc W = (ENNReal.ofReal (c⁻¹^2) * ENNReal.ofReal (c^2)) * W := by rw [normc, one_mul]
       _ = ENNReal.ofReal (c⁻¹^2) * ((4:ℝ≥0∞)⁻¹ * W + ENNReal.ofReal ((k:ℝ)*(k+1)) * W) := by
         rw [mul_assoc, splitc, add_mul]
       _ ≤ _ := mul_le_mul_right (add_le_add hrad ht) _

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
private theorem weakGradient_rep {f F : Phys → H} {g G : Fin 3 → Phys → H}
    (he : F =ᵐ[volume] f) (hge : ∀ j, G j =ᵐ[volume] g j)
    (hw : HasHilbertWeakGradient f g) : HasHilbertWeakGradient F G := by
  intro φ hd hc v
  calc (∫ x, fderiv ℝ φ x v • F x) = ∫ x, fderiv ℝ φ x v • f x :=
          integral_congr_ae (he.mono fun x eq => by simp only [eq])
       _ = _ := hw φ hd hc v
       _ = _ := congrArg Neg.neg (integral_congr_ae ((ae_all_iff.mpr hge).mono
         fun x eq => by simp only [eq]))

/-- Sharp inverse-square estimate for functions orthogonal to the spherical harmonics of
degrees below `k`. Both the function and its Cartesian weak derivatives may be arbitrary
representatives of their L² classes. -/
theorem angular_hardy (k : ℕ) {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2) (hgrad : HasHilbertWeakGradient f g)
    (htail : ∀ d < k, angularProj d (hf.toLp f) = 0) :
    ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2 / ‖x‖ ^ 2) ≤
      ENNReal.ofReal ((k + 1/2 : ℝ)⁻¹ ^ 2) * ∫⁻ x, ∑ a, ‖g a x‖ₑ ^ 2 := by
  let F := hf.toLp f
  let G (j) := (hg j).toLp (g j)
  let G' (j) (x : Phys) := G j x
  have he : (F : Phys → H) =ᵐ[volume] f := hf.coeFn_toLp
  have hge (j) : G' j =ᵐ[volume] g j := (hg j).coeFn_toLp
  have hw := weakGradient_rep he hge hgrad
  have hG (j) : MemLp (G' j) 2 := Lp.memLp (G j)
  have sG (j) : StronglyMeasurable (G' j) := Lp.stronglyMeasurable (G j)
  have htail' (d : ℕ) (hd : d < k) : angularProj d ((Lp.memLp F).toLp (F : Phys → H)) = 0 := by
    rw [MemLp.toLp_congr _ hf he, htail d hd]
  have hr := angular_radial_energy (Lp.stronglyMeasurable F) (Lp.memLp F)
    (stronglyMeasurable_radialGradientField sG) (radialGradientField_memLp hG)
    (angular_inverse_square_lt_top (Lp.memLp F) hG hw) (angCoeff_radial_weak (Lp.memLp F) hG hw)
  have ht := angular_tangential_energy k (Lp.stronglyMeasurable F) (Lp.memLp F)
    (stronglyMeasurable_rotationGradientField sG) (rotationGradientField_memLp hG)
    htail' (ae_angCoeff_rotation (Lp.memLp F) hG hw)
  have h := combine_angular_energies k _ _ _ hr ht
  rw [radial_rotation_energy hG] at h
  have left : (∫⁻ x, ENNReal.ofReal (‖F x‖^2 / ‖x‖^2)) = ∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2) :=
    lintegral_congr_ae (he.mono fun x eq => by simp only [eq])
  have right : (∫⁻ x, ∑ j, ‖G' j x‖ₑ^2) = ∫⁻ x, ∑ j, ‖g j x‖ₑ^2 :=
    lintegral_congr_ae ((ae_all_iff.mpr hge).mono fun x eq => by simp only [eq])
  rwa [left, right] at h

/-- Integrability of the weighted function and the real integral version of angular Hardy. -/
theorem angular_hardy_integral (k : ℕ) {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2) (hg : ∀ a, MemLp (g a) 2) (hw : HasHilbertWeakGradient f g)
    (htail : ∀ d < k, angularProj d (hf.toLp f) = 0) :
    Integrable (fun x => ‖f x‖ ^ 2 / ‖x‖ ^ 2) ∧
      ∫ x, ‖f x‖ ^ 2 / ‖x‖ ^ 2 ≤ ((k + 1/2 : ℝ)⁻¹ ^ 2) * ∫ x, ∑ a, ‖g a x‖ ^ 2 := by
  have hI : Integrable (fun x => ‖f x‖ ^ 2 / ‖x‖ ^ 2) := by
    simpa only [sub_zero] using hardy_hilbert_integrable 0 hf hg hw
  refine ⟨hI, ?_⟩
  have hG : Integrable (fun x => ∑ a, ‖g a x‖ ^ 2) := integrable_finsetSum _ fun a _ =>
    (memLp_two_iff_integrable_sq_norm (hg a).aestronglyMeasurable).mp (hg a)
  have he : (∫⁻ x, ∑ a, ‖g a x‖ₑ ^ 2) = ENNReal.ofReal (∫ x, ∑ a, ‖g a x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ fun _ => by positivity)]
    apply lintegral_congr
    intro x
    simp only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h := angular_hardy k hf hg hw htail
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => by positivity),
    he, ← ENNReal.ofReal_mul (sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))).mp h

end ThermalCrystals.Ground
