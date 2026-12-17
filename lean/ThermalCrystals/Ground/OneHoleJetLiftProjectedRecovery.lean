import ThermalCrystals.Ground.OneHoleJetLiftWeakColumns
import ThermalCrystals.Ground.HilbertSobolevCutoff
import ThermalCrystals.Ground.LiftDifferenceRecovery

/-! # Recover a physical trace gradient from estimates at real steps

The bounded difference is on the rough column. Its adjoint acts on a
smooth scalar test times a constant vector. This does not require a
weak derivative of the unweighted kinetic column.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity
open private dir_eq_sum from ThermalCrystals.Ground.HilbertSobolevCutoff
section RealProbes
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem probe_tensor (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ)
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
        ContinuousLinearMap.smulRight_apply,dir_eq_sum,Finset.sum_smul]
      simp only [mul_smul,p]
    rw [← neg_neg (∫ x, fderiv ℝ ψ x d • f x),← ip]
    simp only [df]
  exact weakGradient_congr_ae wf (jetColumn_ae mf).symm (fun i => (jetColumn_ae (mp i)).symm)

private theorem probe_pair (φ : Phys → ℝ) (c : Continuous φ) (s : HasCompactSupport φ)
    (v : H) (u : Column 3 H) :
    inner ℝ (jetColumn (fun x => φ x • v)) u = inner ℝ (∫ x, φ x • u x) v := by
  have m : MemLp (fun x => φ x • v) 2 volume :=
    (c.smul continuous_const).memLp_of_hasCompactSupport s.smul_right
  have intg := ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport c s
  rw [L2.inner_def,real_inner_comm v (∫ x, φ x • u x),← integral_inner (𝕜 := ℝ) intg v]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae m] with x h
  rw [h,real_inner_smul_left,real_inner_smul_right]

private theorem recover_real_steps (u : Column 3 H) {B : ℝ}
    (h : ∀ (i : Fin 3) (t : ℝ), ‖difference (EuclideanSpace.single i 1) t u‖ ≤ B) :
    OneHoleGradient u B := by
  let e := fun i : Fin 3 => EuclideanSpace.single i (1:ℝ)
  have axis (i : Fin 3) := bounded_tested_limit (F := 𝓝[≠] (0:ℝ))
    (fun t => difference (e i) (-t) u) B (.of_forall fun t => h i (-t))
  choose g cap read using axis
  refine ⟨g,?_,cap⟩
  intro φ hs hc d
  let p := fun (i : Fin 3) x => fderiv ℝ φ x (e i)
  have cp (i : Fin 3) : Continuous (p i) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have sp (i : Fin 3) : HasCompactSupport (p i) := hc.fderiv_apply ℝ _
  have ider (i : Fin 3) : (∫ x, p i x • u x) = -(∫ x, φ x • g i x) := by
    apply ext_inner_right ℝ
    intro v
    let w := jetColumn (fun x => φ x • v)
    let dw := fun i => jetColumn (fun x => p i x • v)
    have step : Tendsto (fun t => difference (e i) t w) (𝓝[≠] 0) (𝓝 (dw i)) :=
      difference_tendsto w dw (probe_tensor φ hs hc v) i
    have lim : Tendsto (fun t => inner ℝ w (difference (e i) (-t) u))
        (𝓝[≠] 0) (𝓝 (-inner ℝ (dw i) u)) := by
      have eq (t : ℝ) : inner ℝ w (difference (e i) (-t) u) =
          -inner ℝ (difference (e i) t w) u := by
        rw [difference_adjoint (e i) t w u,neg_neg]
      simp only [eq]
      exact (step.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u))).neg
    have obs : inner ℝ w (g i) = -inner ℝ (dw i) u := by
      have pair := read i (innerSL ℝ w) (-inner ℝ (dw i) u)
        (by simpa only [innerSL_apply_apply] using lim)
      simpa only [innerSL_apply_apply] using pair
    rw [inner_neg_left,← probe_pair (p i) (cp i) (sp i) v u,← probe_pair φ hs.continuous hc v (g i)]
    change inner ℝ (dw i) u = -inner ℝ w (g i)
    rw [obs,neg_neg]
  have lhs (x : Phys) : fderiv ℝ φ x d • u x = ∑ i, d i • (p i x • u x) := by
    rw [dir_eq_sum,Finset.sum_smul]
    simp only [mul_smul,p,e]
  have rhs (x : Phys) : φ x • ∑ i, d i • g i x = ∑ i, d i • (φ x • g i x) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have m (i : Fin 3) : Integrable (fun x => p i x • u x) :=
    ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport (cp i) (sp i)
  have n (i : Fin 3) : Integrable (fun x => φ x • g i x) :=
    ((Lp.memLp (g i)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport hs.continuous hc
  simp only [lhs,rhs]
  have l (i : Fin 3) : Integrable (fun x => d i • (p i x • u x)) := (m i).smul (d i)
  have r (i : Fin 3) : Integrable (fun x => d i • (φ x • g i x)) := (n i).smul (d i)
  rw [integral_finsetSum Finset.univ (fun i _ => l i),
    integral_finsetSum Finset.univ (fun i _ => r i)]
  simp only [integral_smul,ider,smul_neg,Finset.sum_neg_distrib]

end RealProbes

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the physical tag, bounded differences of a product recover its
weak gradient without differentiating the unweighted factor. -/
theorem oneHole_gradient_of_steps (u : Column 3 H) {B : ℝ}
    (h : ∀ (i : Fin 3) (t : ℝ), ‖difference (EuclideanSpace.single i 1) t u‖ ≤ B) :
    OneHoleGradient u B :=
  recover_real_steps u h

end ThermalCrystals.Ground.LiftRegularity
