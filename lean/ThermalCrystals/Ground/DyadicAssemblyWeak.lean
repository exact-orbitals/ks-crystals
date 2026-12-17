import ThermalCrystals.Ground.DyadicAssemblyRadial
import ThermalCrystals.Ground.DyadicAssemblySymbols

/-! # Weak Cartesian partial derivatives on the punctured chart -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground.DyadicAssembly

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def PartialOn (R : ℝ) (i : Fin n) (f g : Space n → H) : Prop :=
  ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
    0 ∉ tsupport φ → (∫ x, fderiv ℝ φ x (EuclideanSpace.single i 1) • f x) =
      -∫ x, φ x • g x

theorem PartialOn.zero (R : ℝ) (i : Fin n) : PartialOn R i (0 : Space n → H) 0 :=
  fun _ _ _ _ _ => by simp

theorem PartialOn.add {R : ℝ} {i : Fin n} {f f' g g' : Space n → H}
    (a : PartialOn R i f g) (b : PartialOn R i f' g')
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) (hf' : MemLp f' 2 (volume.restrict (ball 0 R)))
    (hg : MemLp g 2 (volume.restrict (ball 0 R))) (hg' : MemLp g' 2 (volume.restrict (ball 0 R))) :
    PartialOn R i (f+f') (g+g') := by
  intro φ hφ hc hs ho
  let v := EuclideanSpace.single i (1:ℝ)
  let d := fun x => fderiv ℝ φ x v
  have dc : Continuous d := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have hd : HasCompactSupport d := hc.fderiv_apply ℝ v
  have sub : tsupport d ⊆ ball 0 R := (tsupport_fderiv_apply_subset ℝ v).trans hs
  change (∫ x, d x • (f+f') x) = -∫ x, φ x • (g+g') x
  simp only [Pi.add_apply,smul_add]
  rw [integral_add (integrable_test_smul measurableSet_ball hf dc hd sub)
    (integrable_test_smul measurableSet_ball hf' dc hd sub),
    integral_add (integrable_test_smul measurableSet_ball hg hφ.continuous hc hs)
    (integrable_test_smul measurableSet_ball hg' hφ.continuous hc hs)]
  rw [show (∫ x, d x • f x) = _ from a φ hφ hc hs ho,show (∫ x, d x • f' x) = _ from b φ hφ hc hs ho]
  abel

/-- The product rule needs smoothness of the homogeneous multiplier only off zero.
All paired products are the actual L² fields on the physical chart. -/
theorem PartialOn.symbol_product {R : ℝ} {k : ℕ} {i : Fin n} {f g : Space n → H}
    (base : PartialOn R i f g) (a : Symbol n k)
    (hu : MemLp (fun x => a.val x • f x) 2 (volume.restrict (ball 0 R)))
    (hv : MemLp (fun x => (a.coordinateDerivative i).val x • f x) 2 (volume.restrict (ball 0 R)))
    (hw : MemLp (fun x => a.val x • g x) 2 (volume.restrict (ball 0 R))) :
    PartialOn R i (fun x => a.val x • f x)
      (fun x => (a.coordinateDerivative i).val x • f x + a.val x • g x) := by
  intro φ hφ hc hs h0
  let v := EuclideanSpace.single i (1:ℝ)
  let d := fun x => fderiv ℝ φ x v
  let ψ := a.val*φ
  have sc : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with x hx
      simp [ψ,hx]
    · exact ((a.smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).mul hφ.contDiffAt)
  have ψsub : tsupport ψ ⊆ tsupport φ := tsupport_mul_subset_right
  have id := base ψ sc hc.mul_left (ψsub.trans hs) (fun he => h0 (ψsub he))
  have eqn (x : Space n) : fderiv ℝ ψ x v = (a.coordinateDerivative i).val x * φ x + a.val x * d x := by
    by_cases hx : x = 0
    · subst x
      rw [fderiv_of_notMem_tsupport ℝ (fun he => h0 (ψsub he)),image_eq_zero_of_notMem_tsupport h0,
        show d 0 = 0 by simp [d,fderiv_of_notMem_tsupport ℝ h0]]
      simp
    · have ha := (a.smooth.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt (by simp)
      rw [fderiv_mul ha (hφ.differentiable (by simp) x)]
      simp only [add_apply,smul_apply,smul_eq_mul,Symbol.coordinateDerivative,d,v]
      ring
  have dC : Continuous d := (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))
  have dK := hc.fderiv_apply ℝ v
  have ds : tsupport d ⊆ ball 0 R := (tsupport_fderiv_apply_subset ℝ v).trans hs
  let D := fun x => d x • (a.val x • f x)
  let E := fun x => φ x • ((a.coordinateDerivative i).val x • f x)
  let W := fun x => φ x • (a.val x • g x)
  have iD : Integrable D := integrable_test_smul measurableSet_ball hu dC dK ds
  have iE : Integrable E := integrable_test_smul measurableSet_ball hv hφ.continuous hc hs
  have iW : Integrable W := integrable_test_smul measurableSet_ball hw hφ.continuous hc hs
  have h₁ (x : Space n) : fderiv ℝ ψ x v • f x = D x+E x := by rw [eqn]; simp only [D,E,smul_smul,add_smul]; rw [mul_comm (d x), mul_comm (φ x), add_comm]
  have h₂ (x : Space n) : ψ x • g x = W x := by simp [ψ,W,smul_smul,mul_comm]
  have h₃ (x : Space n) : φ x • ((a.coordinateDerivative i).val x • f x + a.val x • g x) = E x + W x := smul_add _ _ _
  change (∫ x, fderiv ℝ ψ x v • f x) = -∫ x, ψ x • g x at id
  simp only [h₁,h₂,integral_add iD iE] at id
  change (∫ x, D x) = -∫ x, φ x • ((a.coordinateDerivative i).val x • f x + a.val x • g x)
  simp only [h₃,integral_add iE iW]
  exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc,id,neg_add_cancel])

end ThermalCrystals.Ground.DyadicAssembly
