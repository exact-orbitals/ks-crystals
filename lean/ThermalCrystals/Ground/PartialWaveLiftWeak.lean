import ThermalCrystals.Ground.PartialWaveLift
import ThermalCrystals.Ground.AngularHardyTransferRadial
import ThermalCrystals.Ground.AngularHardyTransferAnnulus

/-!
# Dirichlet pairings against a radial partial-wave test

Testing a physical Cartesian weak gradient with `η(|x|) P(x)` produces a radial
term and the derivative of the solid harmonic `P`. Integration by parts transfers
the latter to the radial cutoff, since `P` is harmonic.
-/

noncomputable section

open MeasureTheory Metric Set Filter MvPolynomial
open scoped ENNReal InnerProductSpace ContDiff

namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem divergence_radial_harmonic {p : Poly3} {d : ℕ} (hp : p ∈ harmSpace d)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioi 0)
    (x : Phys) :
    ∑ i, fderiv ℝ (radTest η (pderiv i p)) x (EuclideanSpace.single i 1) =
      (d : ℝ) * deriv η ‖x‖ / ‖x‖ * peval p x := by
  have hδ := congrArg (fun q => peval q x) (mem_harmSpace.1 hp).2
  simp only [polyLap_apply, peval_sum, peval_zero] at hδ
  simp_rw [fderiv_radTest hη hs hc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hδ, mul_zero, add_zero]
  have h (i : Fin 3) :
      deriv η ‖x‖ * (x i / ‖x‖) * peval (pderiv i p) x =
        (deriv η ‖x‖ / ‖x‖) * (x i * peval (pderiv i p) x) := by ring
  simp_rw [h]
  rw [← Finset.mul_sum, peval_euler (mem_harmSpace.1 hp).1]
  ring

omit [CompleteSpace H] in
/-- Physical Cartesian Dirichlet form against a separated, compact test in one
harmonic. The column has only the ambient Bochner weak gradient. -/
theorem partialWave_weak_dirichlet_cartesian (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioi 0) :
    (∫ x, ∑ i, fderiv ℝ (radTest η (sphHarmPoly d Y)) x (EuclideanSpace.single i 1) • g i x) =
      (∫ x, (deriv η ‖x‖ * sphHarm d Y x) • radialGradientField g x) -
        ∫ x, ((d : ℝ) * deriv η ‖x‖ / ‖x‖ * sphHarm d Y x) • f x := by
  let p := sphHarmPoly d Y
  let C (i : Fin 3) : Phys → ℝ := radTest η (pderiv i p)
  let D (i : Fin 3) (x : Phys) := fderiv ℝ (C i) x (EuclideanSpace.single i 1)
  let A (i : Fin 3) (x : Phys) := fderiv ℝ (radTest η p) x (EuclideanSpace.single i 1)
  have hC (i : Fin 3) : ContDiff ℝ ∞ (C i) := contDiff_radTest hη hs hc _
  have hsC (i : Fin 3) : HasCompactSupport (C i) := hasCompactSupport_radTest hs hc _
  have hci (i : Fin 3) : Integrable (fun x => C i x • g i x) :=
    ((hg i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (hC i).continuous (hsC i)
  have hdi (i : Fin 3) : Integrable (fun x => D i x • f x) :=
    (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp ((hC i).continuous_fderiv (by simp)))
      ((hsC i).fderiv_apply ℝ _)
  have hai (i : Fin 3) : Integrable (fun x => A i x • g i x) :=
    ((hg i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
        ((contDiff_radTest hη hs hc p).continuous_fderiv (by simp)))
      ((hasCompactSupport_radTest hs hc p).fderiv_apply ℝ _)
  have hcoord (i : Fin 3) : (∫ x, C i x • g i x) = -∫ x, D i x • f x := by
    have h := hw (C i) (hC i) (hsC i) (EuclideanSpace.single i 1)
    simpa [D, Pi.single_apply, ite_smul] using (congrArg Neg.neg h).symm
  have had (x : Phys) :
      (∑ i, A i x • g i x) - (∑ i, C i x • g i x) =
        (deriv η ‖x‖ * sphHarm d Y x) • radialGradientField g x := by
    rw [← Finset.sum_sub_distrib, radialGradientField, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [A, fderiv_radTest hη hs hc, C, radTest, add_smul, add_sub_cancel_right, smul_smul]
    change (deriv η ‖x‖ * (x i / ‖x‖) * sphHarm d Y x) • g i x = _
    congr 1
    ring
  have hdiv (x : Phys) : ∑ i, D i x • f x =
      ((d : ℝ) * deriv η ‖x‖ / ‖x‖ * sphHarm d Y x) • f x := by
    rw [← Finset.sum_smul]
    exact congrArg (· • f x) (divergence_radial_harmonic (sphHarmPoly_mem d Y) hη hc hs x)
  have hsA := integrable_finsetSum Finset.univ fun i _ => hai i
  have hsC' := integrable_finsetSum Finset.univ fun i _ => hci i
  have heq : (∫ x, ∑ i, C i x • g i x) = -∫ x, ∑ i, D i x • f x := by
    rw [integral_finsetSum _ fun i _ => hci i, integral_finsetSum _ fun i _ => hdi i]
    simp_rw [hcoord, Finset.sum_neg_distrib]
  simp_rw [← had, ← hdiv]
  rw [integral_sub hsA hsC', heq]
  abel

private theorem integral_solid_radial_coefficient (d : ℕ) (Y : Fin (2*d+1))
    {η : ℝ → ℝ} {f : Phys → H}
    (hi : Integrable (fun x => (η ‖x‖ * sphHarm d Y x) • f x)) :
    (∫ x, (η ‖x‖ * sphHarm d Y x) • f x) =
      ∫ r in Ioi (0 : ℝ), (r^(d+2) * η r) • angCoeff ⟨d,Y⟩ f r := by
  rw [integral_polar hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0 < r)
  dsimp only
  rw [angCoeff, ← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one,
    sphHarm_smul, smul_smul, Yk]
  congr 1
  ring

/-- The physical Dirichlet pairing expressed in the two radial coefficients. The
second term is the derivative of the factor `r⁻ᵈ` in the lifted wave. -/
theorem partialWave_weak_dirichlet_polar (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ Ioi 0) :
    (∫ x, ∑ i, fderiv ℝ (radTest η (sphHarmPoly d Y)) x (EuclideanSpace.single i 1) • g i x) =
      (∫ r in Ioi (0 : ℝ), (r^(d+2) * deriv η r) • angCoeff ⟨d,Y⟩ (radialGradientField g) r) -
        ∫ r in Ioi (0 : ℝ), (r^(d+2) * ((d : ℝ) * deriv η r / r)) • angCoeff ⟨d,Y⟩ f r := by
  rw [partialWave_weak_dirichlet_cartesian d Y hf hg hw hη hc hs]
  have hh : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hpos := tsupport_deriv_subset.trans hs
  have h₁ := (contDiff_radTest hh hpos hc.deriv (sphHarmPoly d Y)).continuous
  have hR := radialGradientField_memLp hg
  have hI := (hR.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport h₁
    (hasCompactSupport_radTest hpos hc.deriv _)
  have hI' : Integrable (fun x : Phys => (deriv η ‖x‖ * sphHarm d Y x) • radialGradientField g x) := hI
  rw [integral_solid_radial_coefficient d Y hI']
  congr 1
  obtain ⟨hdiv, hcs, hsub⟩ := div_pow_radial_test hh hc.deriv hpos 1
  let θ (r : ℝ) := deriv η r / r^1
  have h₂ := (contDiff_radTest hdiv hsub hcs (sphHarmPoly d Y)).continuous
  have hI₂ := (hf.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport h₂
    (hasCompactSupport_radTest hsub hcs _)
  have hi : Integrable (fun x : Phys => (((d : ℝ) * deriv η ‖x‖ / ‖x‖) * sphHarm d Y x) • f x) := by
    convert (hI₂.smul (d : ℝ)) using 1
    ext x
    simp only [Pi.smul_apply, radTest, smul_smul, pow_one, sphHarm]
    congr 1
    ring
  exact integral_solid_radial_coefficient d Y (η := fun r => (d:ℝ) * deriv η r / r) hi

/-- The lifted radial profile and its distributional radial derivative. -/
def partialWaveDerivative (d : ℕ) (a b : ℝ → H) (r : ℝ) : H :=
  r⁻¹^d • (b r - ((d : ℝ) / r) • a r)

omit [CompleteSpace H] in
private theorem integrable_test_angCoeff (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} (hf : MemLp f 2 volume) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioi 0) :
    Integrable (fun r => θ r • angCoeff ⟨d,Y⟩ f r) := by
  have hi := integrableOn_test_polyCoeff (isHomogeneous_sphHarmPoly d Y) hf hθ hc hs
  apply (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro r hr
  apply hs
  apply subset_tsupport
  exact fun hz => hr (by simp [hz])

/-- The one-dimensional weak derivative of the lifted radial representative, obtained
from the original Cartesian weak gradient with no smoothness of the column. -/
theorem partialWave_radial_weak_derivative (d : ℕ) (Y : Fin (2*d+1))
    {f : Phys → H} {g : Fin 3 → Phys → H}
    (hf : MemLp f 2 volume) (hg : ∀ c, MemLp (g c) 2 volume) (hw : HasHilbertWeakGradient f g)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi 0) :
    (∫ r, deriv ψ r • (r⁻¹^d • angCoeff ⟨d,Y⟩ f r)) =
      -∫ r, ψ r • partialWaveDerivative d (angCoeff ⟨d,Y⟩ f)
        (angCoeff ⟨d,Y⟩ (radialGradientField g)) r := by
  let a := angCoeff ⟨d,Y⟩ f
  let b := angCoeff ⟨d,Y⟩ (radialGradientField g)
  let q (r : ℝ) := ψ r / r^d
  obtain ⟨hq, hqc, hqs⟩ := div_pow_radial_test hψ hc hs d
  obtain ⟨h₁, h₁c, h₁s⟩ := div_pow_radial_test hq hqc hqs 1
  have hqb : Integrable (fun r => q r • b r) := integrable_test_angCoeff d Y (radialGradientField_memLp hg) hq hqc hqs
  have hqa : Integrable (fun r => deriv q r • a r) :=
    integrable_test_angCoeff d Y hf ((contDiff_infty_iff_deriv.mp hq).2) hqc.deriv (tsupport_deriv_subset.trans hqs)
  have hcA : Integrable (fun r => ((d : ℝ) * (q r / r)) • a r) := by
    have hi := (integrable_test_angCoeff d Y hf h₁ h₁c h₁s).smul (d : ℝ)
    apply hi.congr
    filter_upwards with r
    simp [q, a, Pi.smul_apply, smul_smul]
  have hweak : (∫ r, deriv q r • a r) = -∫ r, q r • b r :=
    angCoeff_radial_weak hf hg hw ⟨d,Y⟩ _ hq hqc hqs
  have hden (r : ℝ) : deriv ψ r * r⁻¹^d = deriv q r + (d : ℝ) * (q r / r) := by
    by_cases hr : 0 < r
    · have h := div_pow_radial_deriv hψ d hr
      change r^(d+1) * deriv q r + (d : ℝ) * r^d * q r = r * deriv ψ r at h
      have hrd : r^d ≠ 0 := pow_ne_zero _ hr.ne'
      rw [pow_succ] at h
      rw [inv_pow]
      field_simp [hrd, hr.ne']
      linear_combination -h
    · have hz : r ∉ tsupport ψ := fun h => hr (hs h)
      have hqz : r ∉ tsupport q := fun h => hr (hqs h)
      simp [deriv_of_notMem_tsupport hz, deriv_of_notMem_tsupport hqz, image_eq_zero_of_notMem_tsupport hqz]
  have hleft (r : ℝ) : deriv ψ r • (r⁻¹^d • a r) =
      deriv q r • a r + ((d : ℝ) * (q r/r)) • a r := by
    rw [smul_smul, hden, add_smul]
  have hright (r : ℝ) : ψ r • partialWaveDerivative d a b r =
      q r • b r - ((d : ℝ) * (q r/r)) • a r := by
    simp only [partialWaveDerivative, smul_sub, smul_smul, q, inv_pow, div_eq_mul_inv]
    congr 2
    ring
  change (∫ r, deriv ψ r • (r⁻¹^d • a r)) = -∫ r, ψ r • partialWaveDerivative d a b r
  simp_rw [hleft, hright]
  rw [integral_add hqa hcA, integral_sub hqb hcA, hweak]
  abel

end ThermalCrystals.Ground
