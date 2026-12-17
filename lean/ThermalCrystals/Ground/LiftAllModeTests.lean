import ThermalCrystals.Ground.LiftRadialEnergyTests
import ThermalCrystals.Ground.PartialWaveRadialTests

/-! # Remove both radial and punctured restrictions from the lifted equation -/

noncomputable section
open MeasureTheory Set Metric Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ}

private def pairing (a : Column n ℝ) : Column n ℝ →L[ℝ] ℝ := innerSL ℝ a

private theorem scalar_pair (u : Column n ℝ) {φ : Space n → ℝ} (m : MemLp φ 2 volume) :
    pairing u (jetColumn φ)=∫ x, φ x * u x := by
  change inner ℝ u (jetColumn φ)=_
  rw [L2.inner_def]
  exact integral_congr_ae ((jetColumn_ae m).mono (fun x h => by simp [h]))

private def coord (i : Fin n) := EuclideanSpace.single i (1:ℝ)
private def testDer (φ : Space n → ℝ) (i : Fin n) (x : Space n) := fderiv ℝ φ x (coord i)

private theorem laplace_trace (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (x : Space n) :
    Laplacian.laplacian φ x=∑ i, testDer (testDer φ i) i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun _ ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have d := (hs.fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply]
  change _=fderiv ℝ (fun y => fderiv ℝ φ y (coord i)) x (coord i)
  rw [fderiv_clm_apply d (differentiableAt_const (coord i))]
  simp [coord]

private theorem weak_trace (u : Column n ℝ) (g : Fin n → Column n ℝ)
    (weak : HasHilbertWeakGradientN u (fun i => g i))
    (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, Laplacian.laplacian φ x*u x) = -∑ i, pairing (g i) (jetColumn (testDer φ i)) := by
  have d (i : Fin n) : ContDiff ℝ ∞ (testDer φ i) := (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have c (i : Fin n) : HasCompactSupport (testDer φ i) := hc.fderiv_apply ℝ (coord i)
  have eq (i : Fin n) : (∫ x, testDer (testDer φ i) i x*u x)= -pairing (g i) (jetColumn (testDer φ i)) := by
    rw [scalar_pair _ ((d i).continuous.memLp_of_hasCompactSupport (c i))]
    have h := weak (testDer φ i) (d i) (c i) (coord i)
    simpa [testDer,coord,EuclideanSpace.single,PiLp.single_apply,ite_smul,Finset.sum_ite_eq'] using h
  have m (i : Fin n) : Integrable (fun x => testDer (testDer φ i) i x*u x) := by
    have m₁ : Continuous (testDer (testDer φ i) i) :=
      ((d i).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=coord i))
    have m₂ : HasCompactSupport (testDer (testDer φ i) i) := (c i).fderiv_apply ℝ (coord i)
    have htest : MemLp (testDer (testDer φ i) i) 2 volume := m₁.memLp_of_hasCompactSupport m₂
    exact MemLp.integrable_mul (𝕜 := ℝ) htest (Lp.memLp u)
  calc
    (∫ x, Laplacian.laplacian φ x*u x) = ∫ x, ∑ i, testDer (testDer φ i) i x*u x := by
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [laplace_trace φ hs x,Finset.sum_mul])
    _ = ∑ i, ∫ x, testDer (testDer φ i) i x*u x := integral_finsetSum _ (fun i _ => m i)
    _ = ∑ i, -pairing (g i) (jetColumn (testDer φ i)) := Finset.sum_congr rfl (fun i _ => eq i)
    _ = _ := Finset.sum_neg_distrib _

/-- For a lifted radial value and radial source the energy equation on compact
positive-radius tests implies the equation on every Cartesian test in the ball,
including nonradial tests that are nonzero at the nucleus. -/
theorem all_tests_of_annular_mode {R : ℝ} (hn : 2<n) (hR : 0<R)
    (u f : Column n ℝ) (g : Fin n → Column n ℝ) (weak : HasHilbertWeakGradientN u (fun i => g i))
    (U F : ℝ → ℝ) (ur : ⇑u=ᵐ[volume] fun x => U ‖x‖) (fr : ⇑f=ᵐ[volume] fun x => F ‖x‖)
    (annular : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η⊆Ioo 0 R →
      (∫ x : Space n, η ‖x‖*f x) = ∑ i, ∫ x, fderiv ℝ (fun z : Space n => η ‖z‖) x
        (EuclideanSpace.single i (1:ℝ))*g i x) :
    ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ⊆ball 0 R →
      (∫ x, φ x*f x)=∑ i, ∫ x, fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))*g i x := by
  have : NeZero n := ⟨by omega⟩
  let L := -(pairing f)
  let D := fun i => pairing (g i)
  have radial (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (sub : tsupport φ⊆ball 0 R) (rr : ∀ x y, ‖x‖=‖y‖ → φ x=φ y) :
      L (jetColumn φ) + ∑ i, D i (jetColumn (testDer φ i))=0 := by
    apply radial_energy_test_extension hn R L D _ φ hs hc sub rr
    intro η he ce inside
    have smooth : ContDiff ℝ ∞ (fun z : Space n => η ‖z‖) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      by_cases hx : x=0
      · subst x
        have away : (0:ℝ)∉tsupport η := fun h => (lt_irrefl 0) (inside h).1
        have ev := (notMem_tsupport_iff_eventuallyEq.mp away).comp_tendsto (show Tendsto (fun z : Space n => ‖z‖) (𝓝 0) (𝓝 0) by simpa using (continuous_norm (E:=Space n)).tendsto 0)
        exact contDiffAt_const.congr_of_eventuallyEq ev
      · exact he.contDiffAt.comp x (contDiffAt_norm ℝ hx)
    have cc : HasCompactSupport (fun z : Space n => η ‖z‖) := by
      obtain ⟨r,b⟩ := ce.isBounded.subset_ball (0:ℝ)
      refine HasCompactSupport.intro (isCompact_closedBall (0:Space n) r) (fun x h => image_eq_zero_of_notMem_tsupport (fun t => ?_))
      have xR : r<‖x‖ := by simpa using h
      exact (not_lt_of_ge (le_of_lt xR)) (by simpa using b t)
    have d (i : Fin n) : MemLp (fun x => fderiv ℝ (fun z : Space n => η ‖z‖) x (EuclideanSpace.single i (1:ℝ))) 2 volume := ((smooth.continuous_fderiv (by simp)).clm_apply (continuous_const (y:=coord i))).memLp_of_hasCompactSupport
      (μ:=volume) (p:=2) (cc.fderiv_apply ℝ (coord i))
    change -pairing f (jetColumn _) + ∑ i, pairing (g i) (jetColumn _) = 0
    rw [scalar_pair f (smooth.continuous.memLp_of_hasCompactSupport cc)]
    simp_rw [scalar_pair (g _) (d _)]
    linarith only [annular η he ce inside]
  have hU := ((Lp.memLp u).locallyIntegrable (by norm_num)).congr ur
  have hF := ((Lp.memLp f).locallyIntegrable (by norm_num)).congr fr
  have transfer (φ : Space n → ℝ) : (∫ x, φ x • (-F ‖x‖))= -(∫ x, φ x*f x) := by
    rw [← integral_neg]
    exact integral_congr_ae (fr.mono (fun x hx => by simp [hx]))
  have actual (φ : Space n → ℝ) : (∫ x, Laplacian.laplacian φ x • U ‖x‖) =
      (∫ x, Laplacian.laplacian φ x*u x) := integral_congr_ae (ur.mono (fun x hx => by simp [hx]))
  have hlo := PartialWaveTest.weak_laplacian_ball_of_radial_tests hR (hU.locallyIntegrableOn _)
      (show LocallyIntegrableOn (fun x : Space n => -F ‖x‖) (ball 0 R) volume from hF.neg.locallyIntegrableOn _) (fun _ _ eq => congrArg U eq)
      (fun _ _ eq => congrArg (fun t => -F t) eq) (fun φ hs hc sub rr => by
        rw [actual,transfer,weak_trace u g weak φ hs hc]
        have p := radial φ hs hc sub rr
        change -pairing f (jetColumn φ)+ ∑ i, pairing (g i) (jetColumn (testDer φ i))=0 at p
        rw [scalar_pair _ (hs.continuous.memLp_of_hasCompactSupport hc)] at p
        linarith only [p])
  intro φ hs hc sub
  have q := hlo φ hs hc sub
  rw [actual,transfer,weak_trace u g weak φ hs hc,neg_inj] at q
  have d (i : Fin n) : MemLp (testDer φ i) 2 volume := ((hs.continuous_fderiv (by simp)).clm_apply
    continuous_const).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ (coord i))
  simp_rw [scalar_pair _ (d _)] at q
  exact q.symm

end ThermalCrystals.Ground.LiftRegularity
