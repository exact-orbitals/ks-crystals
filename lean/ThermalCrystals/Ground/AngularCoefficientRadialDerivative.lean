module

public import ThermalCrystals.Ground.PolarIntegrationByParts
public import ThermalCrystals.Ground.AngularHardyFields

/-! # Radial weak derivative of a spherical harmonic coefficient -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Module MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem divergence_radTest {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioi 0) (hc : HasCompactSupport η)
    (x : Phys) :
    ∑ c : Fin 3, fderiv ℝ (radTest η (X c * p)) x (EuclideanSpace.single c 1) =
      (deriv η ‖x‖ * ‖x‖ + (3 + d : ℝ) * η ‖x‖) * peval p x := by
  have he := peval_euler hp x
  have hn := EuclideanSpace.real_norm_sq_eq x
  have h (c : Fin 3) :
      fderiv ℝ (radTest η (X c * p)) x (EuclideanSpace.single c 1) =
        (deriv η ‖x‖ * peval p x / ‖x‖) * (x c)^2 +
          η ‖x‖ * peval p x + η ‖x‖ * (x c * peval (pderiv c p) x) := by
    rw [fderiv_radTest hη hs hc]
    simp [Derivation.leibniz, pderiv_X, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, he, ← hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The radial weak derivative of an angular coefficient of `f` is the same angular coefficient of
the radial component of the gradient of `f`. -/
theorem angCoeff_radial_weak {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume)
    (hw : HasHilbertWeakGradient f g) (k : SphIdx)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi 0) :
    (∫ r, deriv ψ r • angCoeff k f r) =
      -∫ r, ψ r • angCoeff k (radialGradientField g) r := by
  let p := Ypoly k
  have hp : p.IsHomogeneous k.1 := isHomogeneous_sphHarmPoly k.1 k.2
  let η (r : ℝ) := ψ r / r ^ (k.1 + 3)
  obtain ⟨hd, hcs, hsub⟩ := div_pow_radial_test hψ hc hs (k.1 + 3)
  let V (c : Fin 3) := radTest η (X c * p)
  have hw' := weak_polar_flux id V (fun c => contDiff_radTest hd hsub hcs _)
    (fun c => hasCompactSupport_radTest hsub hcs _) hf hg hw
  have hn {r : ℝ} (hr : 0 < r) (u : sphere (0 : Phys) 1) : ‖r • (u : Phys)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  have hpoint {r : ℝ} (hr : 0 < r) :
      r^2 * ((deriv η r * r + (3 + k.1 : ℝ) * η r) * r^k.1) = deriv ψ r := by
    have h := div_pow_radial_deriv hψ (k.1+3) hr
    change r ^ (k.1 + 3 + 1) * deriv η r + _ * r ^ (k.1 + 3) * η r = _ at h
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_ofNat] at h
    apply (mul_left_cancel₀ hr.ne')
    linear_combination h
  have hscalar {r : ℝ} (hr : 0 < r) : r ^ 2 * (η r * (r ^ k.1 * r)) = ψ r := by
    dsimp [η]
    rw [pow_add]
    field_simp
  have hleft (r : ℝ) (hr : r ∈ Ioi 0) :
      r ^ 2 • (∫ u : sphere (0 : Phys) 1,
        (∑ i, fderiv ℝ (V i) (r • (u : Phys)) (EuclideanSpace.single (id i) 1)) •
          f (r • (u : Phys)) ∂sphMeasure) = deriv ψ r • angCoeff k f r := by
    simp only [V, id_eq, divergence_radTest hp (η := η) hd hsub hcs,
      hn hr, peval_smul hp]
    rw [← integral_smul, angCoeff, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [smul_smul]
    change _ • f _ = (deriv ψ r * peval p u) • f _
    congr 1
    linear_combination peval p u * hpoint hr
  have hright (r : ℝ) (hr : r ∈ Ioi 0) :
      r ^ 2 • (∫ u : sphere (0 : Phys) 1,
        ∑ c, V c (r • (u : Phys)) • g (id c) (r • (u : Phys)) ∂sphMeasure) =
        ψ r • angCoeff k (fun x => ∑ c, (x c / ‖x‖) • g c x) r := by
    rw [← integral_smul, angCoeff, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [V, radTest, hn hr, peval_mul, peval_X, peval_smul hp, id_eq, Finset.smul_sum,
      smul_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    change _ • g c _ = (ψ r * (peval p u * ((r * (u : Phys) c) / r))) • g c _
    congr 1
    rw [mul_div_cancel_left₀ _ hr.ne']
    change r^2 * (η r * ((r * (u : Phys) c) * (r ^ k.1 * peval p u))) = _
    linear_combination (u : Phys) c * peval p u * hscalar hr
  rw [setIntegral_congr_fun measurableSet_Ioi hleft,
    setIntegral_congr_fun measurableSet_Ioi hright] at hw'
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs (tsupport_deriv_subset h))), zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)), zero_smul])] at hw'

end ThermalCrystals.Ground
