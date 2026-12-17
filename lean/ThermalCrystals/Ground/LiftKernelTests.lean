import ThermalCrystals.Ground.LiftKernelPair

/-! # Approximate a weak-gradient energy pairing by scalar tensor tests -/

noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity

open private bumps from ThermalCrystals.Ground.HilbertHardyWeak
open private kernel_integrable joint_integrable from ThermalCrystals.Ground.LiftKernelPair

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def translatedKernel (k : ℕ) (y x : Space n) : ℝ := energyKernel n k (y-x)

private theorem smooth (k : ℕ) : ContDiff ℝ ∞ (energyKernel n k) := (bumps n k).contDiff_normed
private theorem compact (k : ℕ) : HasCompactSupport (energyKernel n k) := (bumps n k).hasCompactSupport_normed

theorem translatedKernel_smooth (k : ℕ) (y : Space n) : ContDiff ℝ ∞ (translatedKernel k y) :=
  (smooth k).comp (contDiff_const.sub contDiff_id)
theorem translatedKernel_compact (k : ℕ) (y : Space n) : HasCompactSupport (translatedKernel k y) :=
  (compact k).comp_homeomorph (Homeomorph.subLeft y)

private def reflectedDerivative (k : ℕ) (e : Space n) (z : Space n) : ℝ := -fderiv ℝ (energyKernel n k) z e

private theorem reflected (k : ℕ) (y x e : Space n) :
    fderiv ℝ (translatedKernel k y) x e = reflectedDerivative k e (y-x) := by
  have hl : HasFDerivAt (fun z : Space n => y-z) (-ContinuousLinearMap.id ℝ (Space n)) x := by
    simpa using (hasFDerivAt_id x).const_sub y
  change fderiv ℝ (energyKernel n k ∘ (fun z => y-z)) x e = _
  rw [((((smooth k).differentiable (by simp)) _).hasFDerivAt.comp x hl).fderiv]
  simp [reflectedDerivative]

private theorem outer_integrable {K : Space n → ℝ} (hc : Continuous K) (hk : HasCompactSupport K)
    (u v : Column n H) : Integrable (fun y => inner ℝ (∫ x, K (y-x) • u x) (v y)) := by
  refine (joint_integrable hc hk u v).integral_prod_left.congr (ae_of_all _ fun y => ?_)
  change (∫ x, K (y-x)*inner ℝ (u x) (v y))=inner ℝ (∫ x, K (y-x) • u x) (v y)
  rw [real_inner_comm (v y) (∫ x, K (y-x) • u x),←integral_inner (kernel_integrable hc hk u y)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [real_inner_smul_right,real_inner_comm (v y) (u x)])

private theorem kernel_value (k : ℕ) (u v : Column n H) :
    (∫ y, inner ℝ (∫ x, translatedKernel k y x • u x) (v y)) = inner ℝ (jetColumn (smoothRow k u)) v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae (smoothRow_memLp k u)] with y hy
  change inner ℝ _ (v y)=inner ℝ (jetColumn (smoothRow k u) y) (v y)
  rw [hy]
  simp only [translatedKernel,smoothRow,convolution_lsmul_swap]

/-- The derivative of the translated test pairs with the physical weak derivative
of the second row. The convolution is moved using absolutely convergent integrals. -/
theorem kernel_gradient_pair (k : ℕ) (g t : Column n H) (dt : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN t (fun j => dt j)) (i : Fin n) :
    let e := EuclideanSpace.single i (1:ℝ)
    let a := fun y => inner ℝ (∫ x, fderiv ℝ (translatedKernel k y) x e • g x) (t y)
    Integrable a ∧ (∫ y, a y) = inner ℝ (jetColumn (smoothRow k g)) (dt i) := by
  intro e a
  let K := energyKernel n k
  let d := reflectedDerivative k e
  have cd : Continuous d := (((smooth k).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e))).neg
  have hd : HasCompactSupport d := ((compact k).fderiv_apply ℝ e).neg
  have rd (y : Space n) : a y = inner ℝ (∫ x, d (y-x) • g x) (t y) := by simp only [a,d,reflected]
  refine ⟨(outer_integrable cd hd g t).congr (ae_of_all _ fun y => (rd y).symm),?_⟩
  have ibp (x : Space n) : (∫ y, d (y-x) • t y) = ∫ y, K (y-x) • dt i y := by
    let φ := fun y : Space n => K (y-x)
    have s : ContDiff ℝ ∞ φ := (smooth k).comp (contDiff_id.sub contDiff_const)
    have c : HasCompactSupport φ := by
      simp only [φ,sub_eq_add_neg,K]
      exact (compact k).comp_homeomorph (Homeomorph.addRight (-x))
    have h := weak φ s c e
    have z (y : Space n) : fderiv ℝ φ y e = -d (y-x) := by
      rw [show fderiv ℝ φ y=fderiv ℝ K (y-x) from fderiv_comp_sub x]
      simp only [d,reflectedDerivative,neg_neg,K]
    simpa only [z,neg_smul,integral_neg,neg_inj,e,EuclideanSpace.single,PiLp.single_apply,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,φ] using h
  calc
    _ = ∫ y, inner ℝ (∫ x, d (y-x) • g x) (t y) := integral_congr_ae (ae_of_all _ rd)
    _ = ∫ x, inner ℝ (g x) (∫ y, d (y-x) • t y) := kernel_pair_swap cd hd g t
    _ = ∫ x, inner ℝ (g x) (∫ y, K (y-x) • dt i y) := by simp only [ibp]
    _ = ∫ y, inner ℝ (∫ x, K (y-x) • g x) (dt i y) := (kernel_pair_swap (smooth k).continuous (compact k) g (dt i)).symm
    _ = _ := kernel_value k g (dt i)

end ThermalCrystals.Ground.LiftRegularity
