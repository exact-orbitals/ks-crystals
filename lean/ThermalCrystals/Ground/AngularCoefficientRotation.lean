module

public import ThermalCrystals.Ground.AngularCoefficientIntegrable
public import ThermalCrystals.Ground.AngularHardyFields

/-! # Rotation identities for weak gradients on almost every sphere -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem divergence_rot {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioi 0)
    (hc : HasCompactSupport η) (a b : Fin 3) (hab : a ≠ b) (p : Poly3) (x : Phys) :
    fderiv ℝ (radTest η (X a * p)) x (EuclideanSpace.single b 1) -
      fderiv ℝ (radTest η (X b * p)) x (EuclideanSpace.single a 1) =
      η ‖x‖ * peval (angMom a b p) x := by
  rw [fderiv_radTest hη hs hc, fderiv_radTest hη hs hc, angMom_eq_pderiv a b hab]
  simp only [peval_sub, peval_mul, peval_X]
  ring

/-- Cartesian integration by parts on one rotation of a homogeneous polynomial test. -/
theorem angular_rotation_test {p : Poly3} {d : ℕ} (hp : p.IsHomogeneous d)
    {f : Phys → H} {g : Fin 3 → Phys → H} (hf : MemLp f 2 volume)
    (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g)
    (j : Fin 3) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ Ioi 0) :
    (∫ r in Ioi (0 : ℝ), θ r • ∫ u : sphere (0 : Phys) 1,
      peval (angL j p) u • f (r • (u : Phys)) ∂sphMeasure) =
      -(∫ r in Ioi (0 : ℝ), θ r • r • ∫ u : sphere (0 : Phys) 1,
        peval p u • rotationGradientField g j (r • (u : Phys)) ∂sphMeasure) := by
  let a := angPairA j
  let b := angPairB j
  have hab : a ≠ b := by fin_cases j <;> decide
  let η (r : ℝ) := θ r / r ^ (d+2)
  obtain ⟨hd, hcs, hsub⟩ := div_pow_radial_test hθ hc hs (d+2)
  let dir : Fin 2 → Fin 3 := ![b, a]
  let V : Fin 2 → Phys → ℝ := ![radTest η (X a * p), -(radTest η (X b * p))]
  have hV (i : Fin 2) : ContDiff ℝ ∞ (V i) := by
    fin_cases i
    · exact contDiff_radTest hd hsub hcs _
    · exact (contDiff_radTest hd hsub hcs _).neg
  have hcV (i : Fin 2) : HasCompactSupport (V i) := by
    fin_cases i
    · exact hasCompactSupport_radTest hsub hcs _
    · exact (hasCompactSupport_radTest hsub hcs _).neg
  have hw' := weak_polar_flux dir V hV hcV hf hg hw
  have hn {r : ℝ} (hr : 0 < r) (u : sphere (0 : Phys) 1) : ‖r • (u : Phys)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  have hdiv (x : Phys) : (∑ i, fderiv ℝ (V i) x (EuclideanSpace.single (dir i) 1)) =
      η ‖x‖ * peval (angL j p) x := by
    rw [Fin.sum_univ_two]
    change fderiv ℝ (radTest η (X a * p)) x _ + fderiv ℝ (-(radTest η (X b * p))) x _ = _
    rw [fderiv_neg, neg_apply, ← sub_eq_add_neg]
    exact divergence_rot hd hsub hcs a b hab p x
  have he {r : ℝ} (hr : 0 < r) : r^2 * η r * r^d = θ r := by
    dsimp [η]
    rw [pow_add]
    field_simp
  have hl (r : ℝ) (hr : r ∈ Ioi 0) :
      r^2 • (∫ u : sphere (0 : Phys) 1, (∑ i, fderiv ℝ (V i) (r • (u : Phys))
        (EuclideanSpace.single (dir i) 1)) • f (r • (u : Phys)) ∂sphMeasure) =
      θ r • ∫ u : sphere (0 : Phys) 1, peval (angL j p) u • f (r • (u : Phys)) ∂sphMeasure := by
    rw [← integral_smul, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hp' : (angL j p).IsHomogeneous d := isHomogeneous_angMom a b hp
    simp only [hdiv, hn hr, peval_smul hp', smul_smul]
    congr 1
    linear_combination peval (angL j p) u * he hr
  have hright (r : ℝ) (hr : r ∈ Ioi 0) :
      r^2 • (∫ u : sphere (0 : Phys) 1, (∑ i, V i (r • (u : Phys)) •
        g (dir i) (r • (u : Phys))) ∂sphMeasure) = θ r • r • ∫ u : sphere (0 : Phys) 1,
          peval p u • rotationGradientField g j (r • (u : Phys)) ∂sphMeasure := by
    rw [← integral_smul, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [Fin.sum_univ_two]
    change r^2 • (radTest η (X a * p) (r • (u : Phys)) • g b _ +
      (-radTest η (X b * p) (r • (u : Phys))) • g a _) =
      θ r • r • peval p u • (((r * (u : Phys) a) / ‖r • (u : Phys)‖) • g b _ -
      ((r * (u : Phys) b) / ‖r • (u : Phys)‖) • g a _)
    simp only [radTest, hn hr, peval_mul, peval_X, peval_smul hp,
      mul_div_cancel_left₀ _ (ne_of_gt (show 0 < r from hr)), neg_smul, ← sub_eq_add_neg,
      smul_sub, smul_smul]
    congr 1 <;> congr 1
    · change r ^ 2 * (η r * ((r * (u : Phys) a) * (r ^ d * peval p u))) = _
      linear_combination r * (u : Phys) a * peval p u * he hr
    · change r ^ 2 * (η r * ((r * (u : Phys) b) * (r ^ d * peval p u))) = _
      linear_combination r * (u : Phys) b * peval p u * he hr
  rwa [setIntegral_congr_fun measurableSet_Ioi hl, setIntegral_congr_fun measurableSet_Ioi hright] at hw'

/-- Integration by parts for all angular momenta on a common full-measure set of radii. -/
theorem ae_angCoeff_rotation {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), ∀ j (k : SphIdx),
      (∫ u : sphere (0 : Phys) 1, peval (angL j (angL j (Ypoly k))) u • f (r • (u : Phys))
        ∂sphMeasure) = -(r • ∫ u : sphere (0 : Phys) 1, peval (angL j (Ypoly k)) u •
          rotationGradientField g j (r • (u : Phys)) ∂sphMeasure) := by
  apply ae_all_iff.2
  intro j
  apply ae_all_iff.2
  intro k
  let p := angL j (Ypoly k)
  have hp : p.IsHomogeneous k.1 :=
    isHomogeneous_angMom _ _ (isHomogeneous_sphHarmPoly k.1 k.2)
  let A (r : ℝ) := ∫ u : sphere (0 : Phys) 1, peval (angL j p) u • f (r • (u : Phys)) ∂sphMeasure
  let B (r : ℝ) := ∫ u : sphere (0 : Phys) 1, peval p u • rotationGradientField g j (r • (u : Phys))
    ∂sphMeasure
  suffices h : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), A r + r • B r = 0 by
    filter_upwards [h] with r hr
    exact eq_neg_of_add_eq_zero_left hr
  have hi (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
      (hs : tsupport θ ⊆ Ioi 0) :
      IntegrableOn (fun r => θ r • A r) (Ioi 0) ∧
      IntegrableOn (fun r => θ r • r • B r) (Ioi 0) := by
    refine ⟨integrableOn_test_polyCoeff (isHomogeneous_angMom _ _ hp) hf hθ hc hs, ?_⟩
    simp only [smul_smul]
    exact integrableOn_test_polyCoeff hp (rotationGradientField_memLp hg j) (hθ.mul contDiff_id) hc.mul_right
      (tsupport_mul_subset_left.trans hs)
  apply ae_zero_of_radial_tests
  · intro θ hθ hc hs
    obtain ⟨hA,hB⟩ := hi θ hθ hc hs
    apply (hA.add hB).congr
    exact ae_of_all _ fun r => (smul_add (θ r) (A r) (r • B r)).symm
  · intro θ hθ hc hs
    obtain ⟨hA,hB⟩ := hi θ hθ hc hs
    simp only [smul_add, integral_add hA hB]
    exact add_eq_zero_iff_eq_neg.mpr (angular_rotation_test hp hf hg hw j θ hθ hc hs)

end ThermalCrystals.Ground
