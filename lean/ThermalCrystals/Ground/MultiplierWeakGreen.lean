module

public import ThermalCrystals.Ground.ProductChartCore
public import ThermalCrystals.Ground.ProductChartMultiplier

/-! # Green identity for Hilbert-valued H¹ chart tests -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity
variable {n : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "X" => Euclid n
local notation "μ" => (volume : Measure X)

private theorem scalar_real_test {u : X → K} {g : Fin n → X → K}
    (hu : MemLp u 2 μ) (hg : ∀ j, MemLp (g j) 2 μ) (hw : HasHilbertWeakGradientN u g)
    (L : K →L[ℝ] ℂ) (φ : X → ℝ) (sm : ContDiff ℝ ∞ φ) (cs : HasCompactSupport φ) (j : Fin n) :
    (∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1):ℝ) • L (u x) ∂μ) =
      -∫ x, φ x • L (g j x) ∂μ := by
  let e := EuclideanSpace.single j (1:ℝ)
  have h := hw φ sm cs e
  have ev (x) : ∑ k, e k • g k x = g j x := by
    simp [e,PiLp.single_apply,Finset.sum_ite_eq']
  simp only [ev] at h
  have iu : Integrable (fun x => fderiv ℝ φ x e • u x) μ := (hu.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
    ((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp (sm.continuous_fderiv (by simp))) (cs.fderiv_apply ℝ e)
  have ig : Integrable (fun x => φ x • g j x) μ := ((hg j).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport sm.continuous cs
  have eq := congrArg L h
  rw [←L.integral_comp_comm iu,map_neg,←L.integral_comp_comm ig] at eq
  simpa only [map_smul] using eq

private theorem scalar_complex_test {u : X → K} {g : Fin n → X → K}
    (hu : MemLp u 2 μ) (hg : ∀ j, MemLp (g j) 2 μ) (hw : HasHilbertWeakGradientN u g)
    (L : K →L[ℝ] ℂ) (φ : X → ℂ) (sm : ContDiff ℝ ∞ φ) (cs : HasCompactSupport φ) (j : Fin n) :
    (∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1))*L (u x) ∂μ) =
      -∫ x, φ x*L (g j x) ∂μ := by
  let e := EuclideanSpace.single j (1:ℝ)
  let d := fun x => fderiv ℝ φ x e
  let σ (T : ℂ →L[ℝ] ℝ) := fun x => T (φ x)
  have dT (T : ℂ →L[ℝ] ℝ) (x) : fderiv ℝ (σ T) x e = T (d x) := by
    have h := T.hasFDerivAt.comp x ((sm.differentiable (by simp)) x).hasFDerivAt
    change fderiv ℝ (T ∘ φ) x e = _
    rw [h.fderiv]; rfl
  have idT (T : ℂ →L[ℝ] ℝ) : (∫ x, T (d x) • L (u x) ∂μ) = -∫ x, T (φ x) • L (g j x) ∂μ := by
    have h := scalar_real_test hu hg hw L (σ T) (T.contDiff.comp sm) (cs.comp_left T.map_zero) j
    change (∫ x, fderiv ℝ (σ T) x e • L (u x) ∂μ) = -∫ x, T (φ x) • L (g j x) ∂μ at h
    simpa only [dT] using h
  have SM : Continuous d := (ContinuousLinearMap.apply ℝ ℂ e).continuous.comp (sm.continuous_fderiv (by simp))
  have csd : HasCompactSupport d := cs.fderiv_apply ℝ e
  have i (T : ℂ →L[ℝ] ℝ) {a : X → ℂ} (ca : Continuous a) (ha : HasCompactSupport a)
      {v : X → K} (hv : MemLp v 2 μ) : Integrable (fun x => T (a x) • L (v x)) μ :=
    ((L.comp_memLp' hv).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (T.continuous.comp ca) (ha.comp_left T.map_zero)
  have split {a : X → ℂ} (ca : Continuous a) (ha : HasCompactSupport a) {v : X → K} (hv : MemLp v 2 μ) :
      (∫ x, a x*L (v x) ∂μ) = (∫ x, (a x).re • L (v x) ∂μ) + Complex.I * ∫ x, (a x).im • L (v x) ∂μ := by
    have ir : Integrable (fun x => (a x).re • L (v x)) μ := i Complex.reCLM ca ha hv
    have ii : Integrable (fun x => (a x).im • L (v x)) μ := i Complex.imCLM ca ha hv
    rw [←integral_const_mul,←integral_add ir (ii.const_mul Complex.I)]
    apply integral_congr_ae (.of_forall fun x => ?_)
    simp only [Complex.real_smul]
    rw [←mul_assoc,←add_mul]
    congr 1
    simpa [mul_comm] using (Complex.re_add_im (a x)).symm
  change (∫ x, d x*L (u x) ∂μ) = _
  rw [split SM csd hu,split sm.continuous cs (hg j)]
  have h1 := idT Complex.reCLM
  have h2 := idT Complex.imCLM
  change (∫ x, (d x).re • L (u x) ∂μ) = -∫ x, (φ x).re • L (g j x) ∂μ at h1
  change (∫ x, (d x).im • L (u x) ∂μ) = -∫ x, (φ x).im • L (g j x) ∂μ at h2
  rw [h1,h2]
  ring

/-- A compactly supported H¹ graph test can be paired directly with the weak
derivative of any global H¹ Hilbert-valued field, in every dimension. -/
theorem chart_integral_gradient_by_parts (u : Lp K 2 μ) (g : Fin n → Lp K 2 μ)
    (hw : HasHilbertWeakGradientN (⇑u) (fun j => g j))
    (p : ProductChartGraph n K K) (hp : HasHilbertWeakGradientN (⇑p.1) (fun j => p.2 j))
    {B : Set X} (compact : IsCompact B) (support : ∀ᵐ x ∂μ, x ∉ B → p.1 x=0) (j : Fin n) :
    inner ℂ u (p.2 j) = -inner ℂ (g j) p.1 := by
  let P (w : ProductChartGraph n K K) := inner ℂ u (w.2 j)+inner ℂ (g j) w.1
  let s : Submodule ℂ (ProductChartGraph n K K) := {
    carrier := {w | P w=0}
    zero_mem' := by simp [P]
    add_mem' := by intro w v hw hv; change P (w+v)=0; change P w=0 at hw; change P v=0 at hv
                   change inner ℂ u (w.2 j+v.2 j)+inner ℂ (g j) (w.1+v.1)=0
                   rw [inner_add_right,inner_add_right,add_add_add_comm]
                   exact (congrArg₂ (·+·) hw hv).trans (zero_add _)
    smul_mem' := by intro a w h; change P (a • w)=0; change P w=0 at h
                    change inner ℂ u (a • w.2 j)+inner ℂ (g j) (a • w.1)=0
                    rw [inner_smul_right,inner_smul_right,←mul_add]
                    exact (congrArg (a*·) h).trans (mul_zero _) }
  have hcP : Continuous P := by dsimp [P]; fun_prop
  have closed : IsClosed (s : Set (ProductChartGraph n K K)) := isClosed_eq hcP continuous_const
  have mem : p ∈ productChartCore (ContinuousLinearMap.id ℂ K) (Set.univ : Set X) (fun _ => True) :=
    productChartCore_of_weakGradient _ isOpen_univ (by simp) _ hp compact (subset_univ _) support
  have le : productChartCore (ContinuousLinearMap.id ℂ K) (Set.univ : Set X) (fun _ => True) ≤ s := by
    apply Submodule.topologicalClosure_minimal _ _ closed
    apply Submodule.span_le.mpr
    rintro w ⟨φ,sm,cs,_,v,_,val,grad⟩
    let L := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ v).restrictScalars ℝ)
    have act (y : K) : L y = inner ℂ y v := inner_conj_symm ..
    have h := scalar_complex_test (Lp.memLp u) (fun k => Lp.memLp (g k)) hw L φ sm cs j
    change (inner ℂ u (w.2 j))+(inner ℂ (g j) w.1)=0
    rw [L2.inner_def,L2.inner_def]
    have i1 : (∫ x, inner ℂ (u x) (w.2 j x) ∂μ) = ∫ x, (fderiv ℝ φ x (EuclideanSpace.single j 1))*L (u x) ∂μ := integral_congr_ae ((grad j).mono fun x e => by
      dsimp only
      rw [e,inner_smul_right,act]; rfl)
    have i2 : (∫ x, inner ℂ (g j x) (w.1 x) ∂μ) = ∫ x, φ x*L (g j x) ∂μ := integral_congr_ae (val.mono fun x e => by
      dsimp only
      rw [e,inner_smul_right,act])
    rw [i1,i2,h,neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (le mem)

end ThermalCrystals.Ground.ColumnRegularity
