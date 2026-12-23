module

public import ThermalCrystals.Ground.LiftDifferenceSobolev

/-! # Continuous tests describing the lifted weak gradient and its translation -/

@[expose] public noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integration of a Hilbert-valued column against a compact smooth scalar test. -/
def scalarTest (φ : Euclid n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Column n H →L[ℝ] H := testPairing (hd.continuous.memLp_of_hasCompactSupport hc)

/-- Integration of a column against a directional derivative of the scalar test. -/
def derivativeTest (φ : Euclid n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (v : Euclid n) : Column n H →L[ℝ] H :=
  testPairing (((hd.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hc.fderiv_apply ℝ v))

/-- The Bochner distributional equation is equivalently a system of continuous
linear equations on L² values and all Cartesian derivative rows. -/
theorem weakGradient_iff_tests (f : Column n H) (g : Fin n → Column n H) :
    HasHilbertWeakGradientN f (fun j => g j) ↔
      ∀ φ (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) v,
        derivativeTest φ hd hc v f + ∑ j, v j • scalarTest φ hd hc (g j) = 0 := by
  have test (φ : Euclid n → ℝ) (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : Euclid n) :
      ∫ x, φ x • ∑ j, v j • g j x = ∑ j, v j • scalarTest φ hd hc (g j) := by
    have hi j := ((Lp.memLp (g j)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hd.continuous hc
    simp only [scalarTest,testPairing_apply,Finset.smul_sum,smul_comm (φ _) (v _),← integral_smul]
    exact integral_finsetSum _ fun j _ => (hi j).smul (v j)
  constructor <;> intro h φ hd hc v
  · rw [← test φ hd hc v,derivativeTest,testPairing_apply,add_eq_zero_iff_eq_neg]
    exact h φ hd hc v
  · rw [test φ hd hc v]
    simpa only [derivativeTest,testPairing_apply] using add_eq_zero_iff_eq_neg.mp (h φ hd hc v)

private theorem testPairing_translate {φ : Euclid n → ℝ} (hm : MemLp φ 2 volume) (a : Euclid n)
    (f : Column n H) : testPairing hm (translate a f) = ∫ x, φ (x-a) • f x := by
  rw [testPairing_apply]
  calc _ = ∫ x, (fun z => φ (z-a) • f z) (x+a) := by
             apply integral_congr_ae
             filter_upwards [translate_ae a f] with x h
             simp [h]
       _ = _ := integral_add_right_eq_self (μ := volume) (fun z => φ (z-a) • f z) a

/-- Spatial translation preserves weak gradients and translates their derivative rows. -/
theorem weakGradient_translate (f : Column n H) (g : Fin n → Column n H)
    (h : HasHilbertWeakGradientN f (fun j => g j)) (a : Euclid n) :
    HasHilbertWeakGradientN (translate a f) (fun j => translate a (g j)) := by
  apply (weakGradient_iff_tests _ _).mpr
  intro φ hd hc v
  let ψ (x : Euclid n) := φ (x-a)
  have ds : ContDiff ℝ ∞ ψ := hd.comp (contDiff_id.sub contDiff_const)
  have cs : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subRight a)
  have eq := (weakGradient_iff_tests f g).mp h ψ ds cs v
  have d (x : Euclid n) : fderiv ℝ ψ x v = fderiv ℝ φ (x-a) v := by
    have ht : HasFDerivAt (fun z : Euclid n => z-a) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const a
    have hr := ((hd.differentiable (by simp) (x-a)).hasFDerivAt).comp x ht
    change fderiv ℝ (φ ∘ fun z => z-a) x v = _
    rw [hr.fderiv]; rfl
  simp only [derivativeTest,scalarTest,testPairing_translate]
  simpa only [derivativeTest,scalarTest,testPairing_apply,d,ψ] using eq

end ThermalCrystals.Ground.LiftRegularity
