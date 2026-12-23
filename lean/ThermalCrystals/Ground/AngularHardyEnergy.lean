module

public import ThermalCrystals.Ground.AngularMomentum
public import ThermalCrystals.Ground.RadialHardy
public import ThermalCrystals.Ground.ColumnHardy

/-! # Radial and angular contributions to the Hardy energy

Parseval on a sphere and polar integration use different radial weights. The inverse
square of the distance cancels the polar Jacobian for the function; the coefficients
of its derivatives retain that Jacobian. The weak one-dimensional Hardy inequality
and the spherical spectral estimate therefore control the same inverse-square energy.
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

omit [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- The inverse-square weight cancels the Jacobian in three dimensions. -/
theorem angular_inverse_square_polar {f : Phys → H} (hs : StronglyMeasurable f) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ u : sphere (0:Phys) 1, ‖f (r • (u:Phys))‖ₑ^2 ∂sphMeasure := by
  have meas : Measurable (fun x : Phys => ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) :=
    ENNReal.measurable_ofReal.comp ((hs.norm.measurable.pow_const 2).div (continuous_norm.measurable.pow_const 2))
  rw [lintegral_polar_radial meas]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro u
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, norm_eq_of_mem_sphere u, mul_one,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_div_cancel₀ _ (pow_ne_zero 2 hr0.ne'),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem weighted_sphere_parseval (w : ℝ → ℝ≥0∞) (hw : Measurable w)
    {f : Phys → H} (hs : StronglyMeasurable f) (hf : MemLp f 2) :
    (∫⁻ r in Ioi (0:ℝ), w r * ∫⁻ u : sphere (0:Phys) 1, ‖f (r • (u:Phys))‖ₑ^2 ∂sphMeasure) =
      ∑' k : SphIdx, ∫⁻ r in Ioi (0:ℝ), w r * ‖angCoeff k f r‖ₑ^2 := by
  have meas (k : SphIdx) : AEMeasurable (fun r : ℝ => w r * ‖angCoeff k f r‖ₑ^2)
      (volume.restrict (Ioi (0:ℝ))) :=
    (hw.mul ((stronglyMeasurable_angCoeff k hs).eNorm.pow_const 2)).aemeasurable
  rw [← lintegral_tsum meas]
  apply lintegral_congr_ae
  have hfin := (memLp_two_iff_lintegral hs.aestronglyMeasurable).mp hf
  filter_upwards [ae_memLp_sphereSlice hs hfin] with r hr
  rw [ENNReal.tsum_mul_left]
  exact congrArg (w r * ·) (parseval_sphere hr).symm

/-- The ordinary Hilbert-valued Hardy bound gives a finite inverse-square energy before
any angular-mode estimate is applied. -/
theorem angular_inverse_square_lt_top {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2) (hg : ∀ j, MemLp (g j) 2) (hgrad : HasHilbertWeakGradient f g) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) < ⊤ := by
  have hfin : ∫⁻ x, ∑ j, ‖g j x‖ₑ^2 < ⊤ := by
    rw [lintegral_finsetSum' _ fun j _ => (hg j).aestronglyMeasurable.eNorm.pow_const 2]
    exact ENNReal.sum_lt_top.mpr fun j _ =>
      (memLp_two_iff_lintegral (hg j).aestronglyMeasurable).mp (hg j)
  simpa only [sub_zero] using (hardy_hilbert 0 hf hg hgrad).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hfin)

/-- Integrate radial Hardy over every partial wave, with the radial L² derivative on the
right and the full inverse-square energy on the left. -/
theorem angular_radial_energy {f R : Phys → H} (fs : StronglyMeasurable f)
    (hf : MemLp f 2) (rs : StronglyMeasurable R) (hR : MemLp R 2)
    (hW : (∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) < ⊤)
    (hweak : ∀ (k : SphIdx) (ψ : ℝ → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioi 0 → ∫ r, deriv ψ r • angCoeff k f r = -∫ r, ψ r • angCoeff k R r) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) ≤ 4 * ∫⁻ x, ‖R x‖ₑ^2 := by
  have fparse : (∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) =
      ∑' k : SphIdx, ∫⁻ r in Ioi (0:ℝ), ‖angCoeff k f r‖ₑ^2 := by
    rw [angular_inverse_square_polar fs]
    simpa only [one_mul] using weighted_sphere_parseval (fun _ => 1) measurable_const fs hf
  have rparse : (∫⁻ x, ‖R x‖ₑ^2) =
      ∑' k : SphIdx, ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2)*‖angCoeff k R r‖ₑ^2 := by
    rw [lintegral_polar_radial (rs.eNorm.pow_const 2)]
    exact weighted_sphere_parseval _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) rs hR
  have rfin := (memLp_two_iff_lintegral rs.aestronglyMeasurable).mp hR
  rw [fparse] at hW ⊢
  rw [rparse] at rfin ⊢
  rw [← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro k
  exact radial_hardy (stronglyMeasurable_angCoeff k fs) (stronglyMeasurable_angCoeff k rs)
    ((le_tsum _ k).trans_lt hW) ((le_tsum _ k).trans_lt rfin) (hweak k)

omit [TopologicalSpace.SeparableSpace H] in
/-- Vanishing of the three-dimensional degree projections gives vanishing of every
lower angular coefficient on almost every sphere, on one common set of radii. -/
theorem ae_angCoeff_zero_of_angularProj (K : ℕ) {f : Phys → H} (hs : StronglyMeasurable f)
    (hf : MemLp f 2) (htail : ∀ d < K, angularProj d (hf.toLp f) = 0) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ k : SphIdx, k.1 < K → angCoeff k f r = 0 := by
  rw [ae_all_iff]
  rintro ⟨d,i⟩
  by_cases hd : d < K
  · have eq : partialWave d f =ᵐ[volume] (fun _ => 0) := by
      have ae := (coeFn_angularProj d (hf.toLp f)).trans (partialWave_congr_ae d hf.coeFn_toLp)
      rw [htail d hd] at ae
      exact ae.symm.trans (Lp.coeFn_zero H 2 (volume : Measure Phys))
    have zero : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^2) *
        ∑ i : Fin (2*d+1), ‖angCoeff ⟨d,i⟩ f r‖ₑ^2 = 0 := by
      rw [← lintegral_partialWave_eq d hs]
      calc
        _ = ∫⁻ _ : Phys, (0:ℝ≥0∞) := lintegral_congr_ae (eq.mono fun x hx => by simp [hx])
        _ = 0 := by simp
    have m : Measurable fun r : ℝ => ENNReal.ofReal (r^2) *
        ∑ i : Fin (2*d+1), ‖angCoeff ⟨d,i⟩ f r‖ₑ^2 :=
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
        (Finset.measurable_fun_sum _ fun i _ => (stronglyMeasurable_angCoeff _ hs).eNorm.pow_const 2)
    filter_upwards [(lintegral_eq_zero_iff m).mp zero, ae_restrict_mem measurableSet_Ioi] with r hz hr
    intro _
    have hr0 : 0 < r := hr
    have hp : ENNReal.ofReal (r^2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hr0)
    have sumz := (mul_eq_zero.mp hz).resolve_left hp
    have each := Finset.single_le_sum (f := fun j : Fin (2*d+1) => ‖angCoeff ⟨d,j⟩ f r‖ₑ^2)
      (fun _ _ => bot_le) (Finset.mem_univ i)
    rw [sumz] at each
    simpa using (le_antisymm each bot_le)
  · exact ae_of_all _ fun _ h => (hd h).elim

/-- Integrate the rotational estimate over the radii for which all lower coefficients
vanish. The derivatives are square-integrable on `ℝ³`. -/
theorem angular_tangential_energy (K : ℕ) {f : Phys → H} {G : Fin 3 → Phys → H}
    (fs : StronglyMeasurable f) (hf : MemLp f 2) (gs : ∀ j, StronglyMeasurable (G j))
    (hg : ∀ j, MemLp (G j) 2) (htail : ∀ d < K, angularProj d (hf.toLp f) = 0)
    (hrot : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ j (k : SphIdx),
      (∫ u : sphere (0:Phys) 1, peval (angL j (angL j (Ypoly k))) u • f (r • (u:Phys)) ∂sphMeasure) =
      -(r • ∫ u : sphere (0:Phys) 1, peval (angL j (Ypoly k)) u • G j (r • (u:Phys)) ∂sphMeasure)) :
    ENNReal.ofReal ((K:ℝ)*(K+1)) * (∫⁻ x, ENNReal.ofReal (‖f x‖^2 / ‖x‖^2)) ≤
      ∑ j, ∫⁻ x, ‖G j x‖ₑ^2 := by
  have gL (j : Fin 3) := ae_memLp_sphereSlice (gs j)
    ((memLp_two_iff_lintegral (gs j).aestronglyMeasurable).mp (hg j))
  have fL := ae_memLp_sphereSlice fs ((memLp_two_iff_lintegral fs.aestronglyMeasurable).mp hf)
  have jm (j : Fin 3) : Measurable fun r : ℝ => ENNReal.ofReal (r^2) *
      ∫⁻ u : sphere (0:Phys) 1, ‖G j (r • (u:Phys))‖ₑ^2 ∂sphMeasure :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)).mul
      (((gs j).eNorm.pow_const 2).comp measurable_smul_sphere).lintegral_prod_right'
  rw [angular_inverse_square_polar fs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [lintegral_polar_radial ((gs _).eNorm.pow_const 2)]
  rw [← lintegral_finsetSum _ fun j _ => jm j]
  apply lintegral_mono_ae
  filter_upwards [hrot, fL, ae_all_iff.mpr gL, ae_angCoeff_zero_of_angularProj K fs hf htail,
    ae_restrict_mem measurableSet_Ioi] with r hr hF hG ht pos
  rw [← Finset.mul_sum]
  exact tangential_sphere K pos hF hG hr ht

end ThermalCrystals.Ground
