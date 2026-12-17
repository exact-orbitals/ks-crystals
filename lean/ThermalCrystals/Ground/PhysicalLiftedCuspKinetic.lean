import ThermalCrystals.Ground.PhysicalLiftedCuspGraph

/-! # Weak conjugation of the kinetic term from a single first derivative -/

noncomputable section
open MeasureTheory Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def axis (j : Fin n) := EuclideanSpace.single j (1:ℝ)
private def part (j : Fin n) (p : Space n → ℝ) (x : Space n) := fderiv ℝ p x (axis j)

private theorem part_smooth (i : Fin n) {p : Space n → ℝ} (s : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (part i p) :=
  (s.fderiv_right (by simp)).clm_apply contDiff_const

private theorem part_mul (i : Fin n) {a b : Space n → ℝ} (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b) :
    part i (a*b)=fun x => b x*part i a x+a x*part i b x := by
  funext x
  change fderiv ℝ (a*b) x (axis i)=_
  rw [fderiv_mul (sa.differentiable (by simp) x) (sb.differentiable (by simp) x)]
  simp [part,mul_comm,add_comm]

private theorem testable {p : Space n → ℝ} (s : Continuous p) (c : HasCompactSupport p) (u : Column n H) :
    Integrable (fun x => p x • u x) := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport s c

/-- Conjugate the kinetic form on a smooth scalar test in one coordinate.
Only the column's first weak gradient enters. The derivative of the multiplier
is integrated by parts before the two commutator terms are combined. -/
theorem smooth_multiplier_kinetic_test (u : Column n H) (g : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN u (fun i => g i)) (φ s : Space n → ℝ)
    (hs : ContDiff ℝ ∞ s) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (i : Fin n) :
    let e := EuclideanSpace.single i (1:ℝ)
    let d := fun (p : Space n → ℝ) x => fderiv ℝ p x e
    (∫ x, d φ x • (d s x • u x + s x • g i x)) =
      (∫ x, d (s*φ) x • g i x) - (2:ℝ) • (∫ x, (φ x*d s x) • g i x) -
        (∫ x, (φ x*d (d s) x) • u x) := by
  change (∫ x, part i φ x • (part i s x • u x + s x • g i x))=_
  let ds := part i s
  let dp := part i φ
  let dd := part i ds
  have dss := part_smooth i hs
  have dps := part_smooth i hφ
  have dds := part_smooth i dss
  have cp : HasCompactSupport dp := hc.fderiv_apply ℝ (axis i)
  have m₁ : Integrable (fun x => (dp x*ds x) • u x) :=
    testable (dps.continuous.mul dss.continuous) cp.mul_right u
  have m₂ : Integrable (fun x => (s x*dp x) • g i x) :=
    testable (hs.continuous.mul dps.continuous) cp.mul_left (g i)
  have m₃ : Integrable (fun x => (φ x*ds x) • g i x) :=
    testable (hφ.continuous.mul dss.continuous) hc.mul_right (g i)
  have m₄ : Integrable (fun x => (φ x*dd x) • u x) :=
    testable (hφ.continuous.mul dds.continuous) hc.mul_right u
  have h := weak (ds*φ) (dss.mul hφ) hc.mul_left (axis i)
  have axisSum (x : Space n) : (∑ j, axis i j • g j x)=g i x := by
    simp [axis,EuclideanSpace.single,PiLp.single_apply,ite_smul,Finset.sum_ite_eq']
  change (∫ x, part i (ds*φ) x • u x) = -(∫ x, (ds*φ) x • ∑ j, axis i j • g j x) at h
  rw [part_mul i dss hφ] at h
  simp only [Pi.mul_apply,axisSum,add_smul] at h
  change (∫ x, (φ x*dd x) • u x + (ds x*dp x) • u x) = -(∫ x, (ds x*φ x) • g i x) at h
  simp only [mul_comm (ds _) (dp _),mul_comm (ds _) (φ _)] at h
  rw [integral_add m₄ m₁] at h
  change (∫ x, dp x • (ds x • u x+s x • g i x)) =
    (∫ x, part i (s*φ) x • g i x) - (2:ℝ) • (∫ x, (φ x*ds x) • g i x) - (∫ x, (φ x*dd x) • u x)
  rw [part_mul i hs hφ]
  simp only [smul_add,smul_smul,add_smul,mul_comm (dp _) (s _)]
  change (∫ x, (dp x*ds x) • u x + (s x*dp x) • g i x)=
    (∫ x, (φ x*ds x) • g i x + (s x*dp x) • g i x) -
      (2:ℝ) • (∫ x, (φ x*ds x) • g i x) - (∫ x, (φ x*dd x) • u x)
  rw [integral_add m₁ m₂,integral_add m₃ m₂,two_smul]
  linear_combination (norm := abel) h

end ThermalCrystals.Ground.LiftRegularity
