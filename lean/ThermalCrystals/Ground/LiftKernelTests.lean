module

public import ThermalCrystals.Ground.LiftKernelPair

/-! # Approximate a weak-gradient energy pairing by scalar tensor tests -/

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ContinuousLinearMap
open scoped Topology Convolution InnerProductSpace ContDiff
namespace ThermalCrystals.Ground.LiftRegularity


variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The energy kernel centered at the prescribed evaluation point. -/
def translatedKernel (k : ℕ) (y x : Euclid n) : ℝ := energyKernel n k (y-x)

theorem energyKernel_smooth (k : ℕ) : ContDiff ℝ ∞ (energyKernel n k) := (shrinkingBump n k).contDiff_normed
theorem energyKernel_compact (k : ℕ) : HasCompactSupport (energyKernel n k) := (shrinkingBump n k).hasCompactSupport_normed

theorem translatedKernel_smooth (k : ℕ) (y : Euclid n) : ContDiff ℝ ∞ (translatedKernel k y) :=
  (energyKernel_smooth k).comp (contDiff_const.sub contDiff_id)
theorem translatedKernel_compact (k : ℕ) (y : Euclid n) : HasCompactSupport (translatedKernel k y) :=
  (energyKernel_compact k).comp_homeomorph (Homeomorph.subLeft y)

/-- The directional derivative in the integration coordinate of a translated kernel. -/
private def reflectedDerivative (k : ℕ) (e : Euclid n) (z : Euclid n) : ℝ := -fderiv ℝ (energyKernel n k) z e

private theorem reflected (k : ℕ) (y x e : Euclid n) :
    fderiv ℝ (translatedKernel k y) x e = reflectedDerivative k e (y-x) := by
  have hl : HasFDerivAt (fun z : Euclid n => y-z) (-ContinuousLinearMap.id ℝ (Euclid n)) x := by
    simpa using (hasFDerivAt_id x).const_sub y
  change fderiv ℝ (energyKernel n k ∘ (fun z => y-z)) x e = _
  rw [((((energyKernel_smooth k).differentiable (by simp)) _).hasFDerivAt.comp x hl).fderiv]
  simp [reflectedDerivative]

theorem integrable_inner_kernel {K : Euclid n → ℝ} (hc : Continuous K) (hk : HasCompactSupport K)
    (u v : Column n H) : Integrable (fun y => inner ℝ (∫ x, K (y-x) • u x) (v y)) := by
  refine (kernel_pair_integrable hc hk u v).integral_prod_left.congr (ae_of_all _ fun y => ?_)
  change (∫ x, K (y-x)*inner ℝ (u x) (v y))=inner ℝ (∫ x, K (y-x) • u x) (v y)
  rw [real_inner_comm (v y) (∫ x, K (y-x) • u x),←integral_inner (kernel_integrable hc hk u y)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [real_inner_smul_right,real_inner_comm (v y) (u x)])

omit [CompleteSpace H] in
theorem integral_inner_smoothRow (k : ℕ) (u v : Column n H) :
    (∫ y, inner ℝ (∫ x, translatedKernel k y x • u x) (v y)) = inner ℝ (jetColumn (smoothRow k u)) v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jetColumn_ae (smoothRow_memLp k u)] with y hy
  change inner ℝ _ (v y)=inner ℝ (jetColumn (smoothRow k u) y) (v y)
  rw [hy]
  simp only [translatedKernel,smoothRow,convolution_lsmul_swap]

/-- The derivative of the translated test pairs with the weak derivative
of the second row. The convolution is moved using absolutely convergent integrals. -/
theorem kernel_gradient_pair (k : ℕ) (g t : Column n H) (dt : Fin n → Column n H)
    (weak : HasHilbertWeakGradientN t (fun j => dt j)) (i : Fin n) :
    let e := EuclideanSpace.single i (1:ℝ)
    let a := fun y => inner ℝ (∫ x, fderiv ℝ (translatedKernel k y) x e • g x) (t y)
    Integrable a ∧ (∫ y, a y) = inner ℝ (jetColumn (smoothRow k g)) (dt i) := by
  intro e a
  let K := energyKernel n k
  let d := reflectedDerivative k e
  have cd : Continuous d := (((energyKernel_smooth k).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=e))).neg
  have hd : HasCompactSupport d := ((energyKernel_compact k).fderiv_apply ℝ e).neg
  have rd (y : Euclid n) : a y = inner ℝ (∫ x, d (y-x) • g x) (t y) := by simp only [a,d,reflected]
  refine ⟨(integrable_inner_kernel cd hd g t).congr (ae_of_all _ fun y => (rd y).symm),?_⟩
  have ibp (x : Euclid n) : (∫ y, d (y-x) • t y) = ∫ y, K (y-x) • dt i y := by
    let φ := fun y : Euclid n => K (y-x)
    have s : ContDiff ℝ ∞ φ := (energyKernel_smooth k).comp (contDiff_id.sub contDiff_const)
    have c : HasCompactSupport φ := by
      simp only [φ,sub_eq_add_neg,K]
      exact (energyKernel_compact k).comp_homeomorph (Homeomorph.addRight (-x))
    have h := weak φ s c e
    have z (y : Euclid n) : fderiv ℝ φ y e = -d (y-x) := by
      rw [show fderiv ℝ φ y=fderiv ℝ K (y-x) from fderiv_comp_sub x]
      simp only [d,reflectedDerivative,neg_neg,K]
    simpa only [z,neg_smul,integral_neg,neg_inj,e,EuclideanSpace.single,PiLp.single_apply,
      ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,φ] using h
  calc
    _ = ∫ y, inner ℝ (∫ x, d (y-x) • g x) (t y) := integral_congr_ae (ae_of_all _ rd)
    _ = ∫ x, inner ℝ (g x) (∫ y, d (y-x) • t y) := kernel_pair_swap cd hd g t
    _ = ∫ x, inner ℝ (g x) (∫ y, K (y-x) • dt i y) := by simp only [ibp]
    _ = ∫ y, inner ℝ (∫ x, K (y-x) • g x) (dt i y) := (kernel_pair_swap (energyKernel_smooth k).continuous (energyKernel_compact k) g (dt i)).symm
    _ = _ := integral_inner_smoothRow k g (dt i)

end ThermalCrystals.Ground.LiftRegularity
