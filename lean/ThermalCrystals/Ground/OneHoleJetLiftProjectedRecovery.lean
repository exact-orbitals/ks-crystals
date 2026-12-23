module

public import ThermalCrystals.Ground.OneHoleJetLiftWeakColumns
public import ThermalCrystals.Ground.HilbertSobolevCutoff
public import ThermalCrystals.Ground.LiftDifferenceRecovery

/-! Uniform real difference-quotient estimates for the rough column imply a weak gradient through
adjoint testing. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
section RealProbes
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem testPairing_tensor (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (v : H) :
    let p := fun (i : Fin 3) x => fderiv ℝ φ x (EuclideanSpace.single i (1:ℝ))
    HasHilbertWeakGradientN (jetColumn (fun x => φ x • v))
      (fun i => jetColumn (fun x => p i x • v)) := by
  intro p
  let f := fun x => φ x • v
  have sf : ContDiff ℝ ∞ f := hs.smul contDiff_const
  have mf : MemLp f 2 volume := sf.continuous.memLp_of_hasCompactSupport hc.smul_right
  have mp (i : Fin 3) : MemLp (fun x => p i x • v) 2 volume := by
    have cp : Continuous (p i) := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
    have sp : HasCompactSupport (p i) := hc.fderiv_apply ℝ (EuclideanSpace.single i (1:ℝ))
    exact (cp.smul (continuous_const (y := v))).memLp_of_hasCompactSupport sp.smul_right
  have wf : HasHilbertWeakGradientN f (fun i x => p i x • v) := by
    intro ψ s c d
    have a : Continuous (fun x => fderiv ℝ ψ x d) :=
      (s.continuous_fderiv (by simp)).clm_apply continuous_const
    have b : Continuous (fun x => fderiv ℝ f x d) :=
      (sf.continuous_fderiv (by simp)).clm_apply continuous_const
    have ip := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := (volume : Measure Phys)) (f:=ψ) (g:=f) (v:=d)
      ((a.smul sf.continuous).integrable_of_hasCompactSupport (c.fderiv_apply ℝ d).smul_right)
      ((s.continuous.smul b).integrable_of_hasCompactSupport c.smul_right)
      ((s.continuous.smul sf.continuous).integrable_of_hasCompactSupport c.smul_right)
      (fun _ _ => s.differentiable (by simp) _) (fun _ _ => sf.differentiable (by simp) _)
    have df (x : Phys) : fderiv ℝ f x d = ∑ i, d i • (p i x • v) := by
      change fderiv ℝ (fun y => φ y • v) x d = _
      rw [fderiv_smul_const (hs.differentiable (by simp) x) v,
        ContinuousLinearMap.smulRight_apply,fderiv_eq_sum_axes,Finset.sum_smul]
      simp only [mul_smul,p]
    rw [← neg_neg (∫ x, fderiv ℝ ψ x d • f x),← ip]
    simp only [df]
  exact weakGradient_congr_ae wf (jetColumn_ae mf).symm (fun i => (jetColumn_ae (mp i)).symm)

theorem testPairing_pair (φ : Phys → ℝ) (c : Continuous φ) (s : HasCompactSupport φ)
    (v : H) (u : Column 3 H) :
    inner ℝ (jetColumn (fun x => φ x • v)) u = inner ℝ (∫ x, φ x • u x) v := by
  have m : MemLp (fun x => φ x • v) 2 volume :=
    (c.smul continuous_const).memLp_of_hasCompactSupport s.smul_right
  have intg := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport c s
  rw [L2.inner_def,real_inner_comm v (∫ x, φ x • u x),← integral_inner (𝕜 := ℝ) intg v]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae m] with x h
  rw [h,real_inner_smul_left,real_inner_smul_right]

end RealProbes

attribute [local instance] InnerProductSpace.complexToReal

end ThermalCrystals.Ground.LiftRegularity
