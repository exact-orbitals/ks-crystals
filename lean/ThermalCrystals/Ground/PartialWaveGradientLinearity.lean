module

public import ThermalCrystals.Ground.PartialWaveRadialGradientBase
public import ThermalCrystals.Ground.AngularCoefficientIntegrable

/-! # Uniqueness and linearity of Euclidean weak-gradient representatives -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- Weak derivatives of the same L² class agree whenever both are locally integrable. -/
theorem weakGradientN_unique {f f' : Euclid n → H} {g g' : Fin n → Euclid n → H}
    (he : f =ᵐ[volume] f') (hg : ∀ i, LocallyIntegrable (g i))
    (hg' : ∀ i, LocallyIntegrable (g' i)) (hw : HasHilbertWeakGradientN f g)
    (hw' : HasHilbertWeakGradientN f' g') (i : Fin n) : g i =ᵐ[volume] g' i := by
  apply ae_eq_of_integral_contDiff_smul_eq (hg i) (hg' i)
  intro ψ hd hc
  have h := hw ψ hd hc (EuclideanSpace.single i 1)
  have h' := hw' ψ hd hc (EuclideanSpace.single i 1)
  simp [ite_smul] at h h'
  apply neg_injective
  rw [← h, ← h']
  exact integral_congr_ae (he.mono fun x eq => by simp only [eq])

omit [CompleteSpace H] in
private theorem integral_test_linear (φ : Euclid n → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (c : ℂ) (u v : Lp H 2 (volume : Measure (Euclid n))) :
    (∫ x, φ x • (u + c • v) x) = (∫ x, φ x • u x) + c • (∫ x, φ x • v x) := by
  have hi (a : Lp H 2 (volume : Measure (Euclid n))) :=
    ((Lp.memLp a).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hc
  have hv : Integrable (fun x => c • (φ x • v x)) := (hi v).smul c
  rw [← integral_smul, ← integral_add (hi u) hv]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add u (c • v), Lp.coeFn_smul c v] with x ha hs
  simp only [ha, Pi.add_apply, hs, Pi.smul_apply, smul_add, smul_comm (φ x) c]

omit [CompleteSpace H] in
theorem integral_test_sum (φ : Euclid n → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (v : Euclid n) (g : Fin n → Lp H 2 (volume : Measure (Euclid n))) :
    (∫ x, φ x • ∑ j, v j • g j x) = ∑ j, v j • ∫ x, φ x • g j x := by
  have hi (j : Fin n) :=
    ((Lp.memLp (g j)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hφ hc
  simp_rw [Finset.smul_sum, smul_comm (φ _) (v _), ← integral_smul]
  exact integral_finsetSum _ fun j _ => (hi j).smul (v j)

omit [CompleteSpace H] in
/-- A linear combination of Hilbert-valued Sobolev classes has weak gradient equal to the
corresponding linear combination of their gradients. -/
theorem weakGradientN_add_smul (c : ℂ) {u v : Lp H 2 (volume : Measure (Euclid n))}
    {g h : Fin n → Lp H 2 (volume : Measure (Euclid n))}
    (hu : HasHilbertWeakGradientN u (fun i => g i))
    (hv : HasHilbertWeakGradientN v (fun i => h i)) :
    HasHilbertWeakGradientN (u + c • v : Lp H 2 _) (fun i => (g i + c • h i : Lp H 2 _)) := by
  intro φ hd hc w
  let D (x : Euclid n) := fderiv ℝ φ x w
  have hD : Continuous D := (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hd.continuous_fderiv (by simp))
  have h₁ := hu φ hd hc w
  have h₂ := hv φ hd hc w
  rw [integral_test_sum φ hd.continuous hc w g] at h₁
  rw [integral_test_sum φ hd.continuous hc w h] at h₂
  rw [integral_test_linear D hD (hc.fderiv_apply ℝ _) c u v,
    integral_test_sum φ hd.continuous hc w (fun j => g j + c • h j), h₁, h₂]
  simp only [integral_test_linear φ hd.continuous hc, smul_add, smul_comm _ c,
    Finset.sum_add_distrib, ← Finset.smul_sum, smul_neg, neg_add]

end ThermalCrystals.Ground
