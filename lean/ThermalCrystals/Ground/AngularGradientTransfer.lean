module

public import ThermalCrystals.Ground.PartialWaveLift
public import ThermalCrystals.Ground.AngularCoefficientRadialDerivative
public import ThermalCrystals.Ground.AngularCoefficientRotation
public import ThermalCrystals.Ground.AngularHardyEnergy
public import ThermalCrystals.Ground.AngularPolynomial

/-! # Angular degree of the radial and rotational components of a weak gradient -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter MvPolynomial
open scoped ContDiff
namespace ThermalCrystals.Ground.ColumnRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem radius_integral (ψ : ℝ → ℝ) (hs : tsupport ψ ⊆ Ioi 0) (f : ℝ → H) :
    (∫ r in Ioi (0:ℝ), ψ r • f r) = ∫ r, ψ r • f r :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)),zero_smul]

/-- Equality of radial mode profiles up to a constant implies the same equality for
the corresponding coefficients of the radial Cartesian derivative. -/
theorem radialCoefficient_transfer (e : SphIdx) (c : ℝ) {f u : Phys → H} {g h : Fin 3 → Phys → H}
    (hf : MemLp f 2 (volume : Measure Phys)) (hu : MemLp u 2 (volume : Measure Phys))
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys)) (hh : ∀ j, MemLp (h j) 2 (volume : Measure Phys))
    (wf : HasHilbertWeakGradient f g) (wu : HasHilbertWeakGradient u h)
    (he : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), angCoeff e u r = c • angCoeff e f r) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), angCoeff e (radialGradientField h) r = c • angCoeff e (radialGradientField g) r := by
  let B := angCoeff e (radialGradientField h)
  let A := angCoeff e (radialGradientField g)
  have hi {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioi 0) :
      IntegrableOn (fun r => θ r • B r) (Ioi 0) ∧ IntegrableOn (fun r => θ r • A r) (Ioi 0) :=
    ⟨integrableOn_test_polyCoeff (isHomogeneous_sphHarmPoly e.1 e.2) (radialGradientField_memLp hh) hθ hc hs,
     integrableOn_test_polyCoeff (isHomogeneous_sphHarmPoly e.1 e.2) (radialGradientField_memLp hg) hθ hc hs⟩
  have hz : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), B r-c • A r = 0 := by
    apply ae_zero_of_radial_tests
    · intro θ hθ hc hs
      obtain ⟨hB,hA⟩ := hi hθ hc hs
      have hiC : IntegrableOn (fun r => c • θ r • A r) (Ioi 0) := hA.smul c
      exact (hB.sub hiC).congr (ae_of_all _ fun r => by simp only [Pi.sub_apply,smul_sub,smul_comm (θ r) c])
    · intro θ hθ hc hs
      obtain ⟨hB,hA⟩ := hi hθ hc hs
      have hiC : IntegrableOn (fun r => c • θ r • A r) (Ioi 0) := hA.smul c
      simp only [smul_sub,smul_comm (θ _) c,integral_sub hB hiC,integral_smul]
      apply sub_eq_zero.mpr
      rw [radius_integral θ hs, radius_integral θ hs]
      have hleft : (∫ r, deriv θ r • angCoeff e u r) = c • ∫ r, deriv θ r • angCoeff e f r := by
        rw [← radius_integral (deriv θ) (tsupport_deriv_subset.trans hs),
            ← radius_integral (deriv θ) (tsupport_deriv_subset.trans hs), ← integral_smul]
        apply integral_congr_ae (he.mono fun r hr => ?_)
        simp only [hr,smul_comm (deriv θ r) c]
      rw [angCoeff_radial_weak hu hh wu e θ hθ hc hs,
          angCoeff_radial_weak hf hg wf e θ hθ hc hs,smul_neg,neg_inj] at hleft
      exact hleft
  exact hz.mono fun r hr => sub_eq_zero.mp hr

/-- Integration by parts for an arbitrary solid homogeneous test polynomial against a
first infinitesimal rotation of the column, on almost every sphere. -/
theorem rotationCoefficient_ibp {f : Phys → H} {g : Fin 3 → Phys → H} {P : Poly3} {d : ℕ}
    (hP : P.IsHomogeneous d) (hf : MemLp f 2 (volume : Measure Phys))
    (hg : ∀ j, MemLp (g j) 2 (volume : Measure Phys)) (wf : HasHilbertWeakGradient f g) (j : Fin 3) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
    (∫ w : sphere (0:Phys) 1, peval (angL j P) w • f (r • (w:Phys)) ∂sphMeasure) =
      -(r • ∫ w : sphere (0:Phys) 1, peval P w • rotationGradientField g j (r • (w:Phys)) ∂sphMeasure) := by
  let A (r : ℝ) := ∫ w : sphere (0:Phys) 1, peval (angL j P) w • f (r • (w:Phys)) ∂sphMeasure
  let B (r : ℝ) := ∫ w : sphere (0:Phys) 1, peval P w • rotationGradientField g j (r • (w:Phys)) ∂sphMeasure
  have hi {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ Ioi 0) :
      IntegrableOn (fun r => θ r • A r) (Ioi 0) ∧ IntegrableOn (fun r => θ r • r • B r) (Ioi 0) := by
    refine ⟨integrableOn_test_polyCoeff (isHomogeneous_angMom _ _ hP) hf hθ hc hs, ?_⟩
    simp only [smul_smul]
    exact integrableOn_test_polyCoeff hP (rotationGradientField_memLp hg j)
      (hθ.mul contDiff_id) hc.mul_right (tsupport_mul_subset_left.trans hs)
  have hz : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), A r+r • B r=0 := by
    apply ae_zero_of_radial_tests
    · intro θ hd hc hs
      obtain ⟨hA,hB⟩ := hi hd hc hs
      exact (hA.add hB).congr (ae_of_all _ fun r => (smul_add (θ r) _ _).symm)
    · intro θ hd hc hs
      obtain ⟨hA,hB⟩ := hi hd hc hs
      simp only [smul_add,integral_add hA hB]
      exact add_eq_zero_iff_eq_neg.mpr (angular_rotation_test hP hf hg wf j θ hd hc hs)
  exact hz.mono fun r hr => eq_neg_of_add_eq_zero_left hr

end ThermalCrystals.Ground.ColumnRegularity
