import ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation
import ThermalCrystals.Ground.PhysicalLiftedCuspSourceTest
import ThermalCrystals.Ground.OneHoleJetRowHolds
import ThermalCrystals.Ground.PhysicalEulerScalarKinetic
import ThermalCrystals.Ground.PhysicalParentPoleTensor

/-! # Read the single-tag Coulomb equation as a real physical tensor law

Work before the one-tag chart's multiplication of evaluation by √2. The
kinetic coefficient is then 1/2. The right side contains the positive pole
and the regular forcing (shift times the value minus the displacement).
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground
open LiftRegularity ColumnEngine
open private weakGradient_comp from ThermalCrystals.Ground.GenericConormalTagFormEquation
open private integral_inner_test from ThermalCrystals.Ground.PhysicalEulerScalarKinetic
open private readKinetic from ThermalCrystals.Ground.LiftPhysicalModeEnergyEquation
open private test_smul_int from ThermalCrystals.Ground.PhysicalLiftedCuspSourceTest
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

private theorem oneHole_tag_action (Z : ℝ) (P : Column 3 H) (g : Fin 3 → Column 3 H)
    (weak : HasHilbertWeakGradientN P (fun i => g i)) (v : H) {φ : Phys → ℝ}
    (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) :
    (conormalTagPair Z φ (fun x => inner ℂ v (P x))).re =
      (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => g i)) v -
        inner ℝ (∫ x, φ x • parentPrimaryPole Z P x) v := by
  let L := innerSL ℂ v
  have hw := weakGradient_comp L (Lp.memLp P) (fun j => Lp.memLp (g j))
    (hasHilbertWeakGradientN_three_iff.mp weak)
  have raw := congrArg Complex.re (conormalTagPair_first_gradient Z (L.comp_memLp P)
    (fun j => L.comp_memLp (g j)) hw φ sm cp)
  have term (i : Fin 3) : (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • L (g i x)).re =
      inner ℝ (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • g i x) v :=
    integral_inner_test v (g i) ((sm.continuous_fderiv (by simp)).clm_apply continuous_const)
      (cp.fderiv_apply ℝ _)
  have pole : conormalPolePair Z φ (fun x => L (P x)) =
      ∫ x, φ x • inner ℂ v (parentPrimaryPole Z P x) := by
    unfold conormalPolePair
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [parentPrimaryPole_ae Z P g weak] with x hx
    change Z • (φ x • (‖x‖⁻¹ • L (P x))) = φ x • L (parentPrimaryPole Z P x)
    rw [hx, L.map_smul_of_tower, L.map_smul_of_tower, smul_comm Z (φ x)]
  change (conormalTagPair Z φ (fun x => L (P x))).re =
    Complex.re ((1/2 : ℝ) • (∑ i : Fin 3, ∫ x : Phys,
      fderiv ℝ φ x (EuclideanSpace.single i 1) • L (g i x)) -
        conormalPolePair Z φ (fun x => L (P x))) at raw
  rw [pole] at raw
  simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, Complex.re_sum, term,
    integral_inner_test v (parentPrimaryPole Z P) sm.continuous cp] at raw
  rw [readKinetic φ sm cp g v]
  exact raw

omit [TopologicalSpace.SeparableSpace H] in
private theorem oneHole_pair_integrable (u : Column 3 H) (v : H) {φ : Phys → ℝ}
    (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ) :
    Integrable (fun x => φ x • inner ℂ v (u x)) := by
  have h := (innerSL ℂ v).integrable_comp (test_smul_int (Lp.memLp u) sm.continuous cp)
  exact h.congr (ae_of_all _ fun x => (innerSL ℂ v).map_smul_of_tower (φ x) (u x))

/-- The original tested equation suffices once the displacement has been
identified on the test support. No equation for the cut column outside the
plateau, or second derivative of that column, is required. -/
theorem oneHole_tensor_of_tested (Z : ℝ) (u : Column 3 F) (P A : Column 3 H)
    (g : Fin 3 → Column 3 H) (weak : HasHilbertWeakGradientN P (fun i => g i))
    (z : F) (v : H) (y : Phys → H) (R : Phys → ℂ) {φ : Phys → ℝ}
    (sm : ContDiff ℝ ∞ φ) (cp : HasCompactSupport φ)
    (val : ∀ᵐ x ∂volume, x ∈ tsupport φ → P x = y x)
    (split : ∀ᵐ x ∂volume, x ∈ tsupport φ →
      R x = inner ℂ z (u x) - inner ℂ v (A x))
    (tested : (∫ x : Phys, tagCoulombTest Z φ x • inner ℂ v (y x)) +
      (∫ x : Phys, (φ x : ℂ) * R x) = 0) :
    inner ℝ (∫ x, φ x • u x) z + (1/2 : ℝ) * inner ℝ (modeKinetic φ (fun i => g i)) v =
      inner ℝ (∫ x, φ x • (parentPrimaryPole Z P + A) x) v := by
  have kin : (∫ x, tagCoulombTest Z φ x • inner ℂ v (y x)) =
      conormalTagPair Z φ (fun x => inner ℂ v (P x)) := by
    unfold conormalTagPair
    apply integral_congr_ae
    filter_upwards [val] with x h
    by_cases hx : x ∈ tsupport φ
    · rw [h hx]
    · simp [tagCoulombTest, AdjointCoulomb.laplacian_eq_zero_off_support sm hx,
        image_eq_zero_of_notMem_tsupport hx]
  have reg : (∫ x, (φ x : ℂ) * R x) = (∫ x, φ x • inner ℂ z (u x)) -
      ∫ x, φ x • inner ℂ v (A x) := by
    rw [← integral_sub (oneHole_pair_integrable u z sm cp) (oneHole_pair_integrable A v sm cp)]
    apply integral_congr_ae
    filter_upwards [split] with x h
    by_cases hx : x ∈ tsupport φ
    · rw [h hx, ← smul_sub, Complex.real_smul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have add : (∫ x, φ x • (parentPrimaryPole Z P + A) x) =
      (∫ x, φ x • parentPrimaryPole Z P x) + ∫ x, φ x • A x := by
    rw [← integral_add (test_smul_int (Lp.memLp (parentPrimaryPole Z P)) sm.continuous cp)
      (test_smul_int (Lp.memLp A) sm.continuous cp)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (parentPrimaryPole Z P) A] with x hx
    rw [hx, Pi.add_apply, smul_add]
  rw [kin, reg] at tested
  have h := congrArg Complex.re tested
  rw [Complex.add_re, Complex.sub_re, Complex.zero_re, oneHole_tag_action Z P g weak v sm cp,
    integral_inner_test z u sm.continuous cp, integral_inner_test v A sm.continuous cp] at h
  rw [add, inner_add_left]
  linarith only [h]

end ThermalCrystals.Ground
