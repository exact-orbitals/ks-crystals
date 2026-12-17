import ThermalCrystals.Ground.GenericConormalFlowEquation
import ThermalCrystals.Ground.GenericConormalFormTransport
import ThermalCrystals.Ground.GenericProductChartMultiplier

/-! # Native weak x derivatives of a finite-time moved Hilbert column -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal Topology
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private flow_test from ThermalCrystals.Ground.GenericConormalFlowEquation
local notation "μ" => (volume : Measure Phys)

def flowMap : ConormalGenerator → ℝ → Phys →L[ℝ] Phys
  | .dilation,t => Real.exp t • ContinuousLinearMap.id ℝ Phys
  | .rotation j,t => (rotationFlow j t).toContinuousLinearEquiv.toContinuousLinearMap

theorem flowMap_apply (V : ConormalGenerator) (t : ℝ) (x : Phys) : V.flowMap t x=V.flow t x := by cases V <;> rfl

theorem memLp_flow {B : Type*} [NormedAddCommGroup B] {f : Phys → B} {p : ℝ≥0∞} (V : ConormalGenerator) (t : ℝ)
    (hf : MemLp f p μ) : MemLp (f ∘ V.flow t) p μ := by
  cases V with
  | rotation j => exact hf.comp_measurePreserving (rotationFlow j t).measurePreserving
  | dilation =>
    apply MemLp.comp_of_map _ (continuous_const_smul (Real.exp t) : Continuous (fun x : Phys => Real.exp t • x)).aemeasurable
    change MemLp f p (Measure.map (fun x : Phys => Real.exp t • x) μ)
    rw [Measure.map_addHaar_smul μ (Real.exp_ne_zero t)]
    exact hf.smul_measure ENNReal.ofReal_ne_top

private theorem test_change {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (V : ConormalGenerator) (t : ℝ) (φ : Phys → ℝ) (f : Phys → H) :
    (∫ x : Phys, φ x • f (V.flow t x))=(V.scale t)⁻¹^3 • ∫ x : Phys, φ (V.flow (-t) x) • f x := by
  cases V with
  | rotation j => simpa [scale,flow] using rotation_test_change f j φ t
  | dilation =>
    simp only [scale,flow]
    rw [dilation_test_change f φ t,←integral_smul]
    apply integral_congr_ae (.of_forall fun x => ?_)
    rw [smul_smul,←Real.exp_neg,←Real.exp_nat_mul]
    congr 3;push_cast;ring

/-- Each original weak Cartesian derivative transforms by the exact full Jacobian
matrix of the x flow. No derivative of the Hilbert-valued column is taken
pointwise. -/
def flowGradient {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (V : ConormalGenerator) (t : ℝ)
    (g : Fin 3 → Phys → H) (j : Fin 3) (x : Phys) :=
  ∑ b : Fin 3, (V.flowMap t (EuclideanSpace.single j 1)) b • g b (V.flow t x)

private theorem gradient_pair {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (V : ConormalGenerator)
    (t : ℝ) (g : Fin 3 → Phys → H) (v x : Phys) :
    (∑ j, v j • V.flowGradient t g j x)=∑ b, (V.flowMap t v) b • g b (V.flow t x) := by
  have e : (∑ j, v j • EuclideanSpace.single j (1:ℝ))=v := by simpa using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have decomp := congrArg (V.flowMap t) e
  simp only [map_sum,map_smul] at decomp
  simp only [flowGradient,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.sum_smul]
  congr 1
  have val (w : Phys) : (EuclideanSpace.proj b : Phys →L[ℝ] ℝ) w=w b := rfl
  have co := congrArg (EuclideanSpace.proj b : Phys →L[ℝ] ℝ) decomp
  rw [map_sum] at co
  simpa only [map_smul,PiLp.smul_apply,smul_eq_mul,val] using co

theorem weakGradient_flow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : ConormalGenerator) (t : ℝ) {f : Phys → H} {g : Fin 3 → Phys → H}
    (weak : HasHilbertWeakGradient f g) :
    HasHilbertWeakGradient (f ∘ V.flow t) (V.flowGradient t g) := by
  intro φ hs hc v
  let ψ := φ ∘ V.flow (-t)
  obtain ⟨ss,cc,_⟩ := flow_test (U:=Set.univ) V t φ hs hc (subset_univ _)
  have chain (x : Phys) : fderiv ℝ ψ x (V.flowMap t v)=fderiv ℝ φ (V.flow (-t) x) v := by
    have ident : ψ=φ ∘ (V.flowMap (-t)) := by funext y;exact congrArg φ (V.flowMap_apply (-t) y).symm
    rw [ident,fderiv_comp x (hs.differentiable (by simp) _) (V.flowMap (-t)).differentiableAt,(V.flowMap (-t)).fderiv,
      ContinuousLinearMap.comp_apply,V.flowMap_apply,V.flowMap_apply,V.flowMap_apply]
    rw [show V.flow (-t) (V.flow t v)=v from by simpa using V.flow_inverse (-t) v]
  change (∫ x : Phys, fderiv ℝ φ x v • f (V.flow t x)) = _
  rw [test_change V t]
  simp_rw [←chain]
  rw [weak ψ ss cc (V.flowMap t v),smul_neg]
  apply congrArg Neg.neg
  dsimp only [ψ,Function.comp_apply]
  rw [←test_change V t φ (fun y => ∑ b, (V.flowMap t v) b • g b y)]
  apply integral_congr_ae (.of_forall fun x => ?_)
  rw [gradient_pair]

/-- Both value and all native weak derivatives of the actual transformed
representative lie in L², for every finite flow time. -/
theorem moved_column {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : ConormalGenerator) (t : ℝ) (E : Q →L[ℂ] H) (u : Lp Q 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient (fun x => E (u x)) (fun j => du j)) :
    ∃ v : Lp Q 2 μ, ∃ dv : Fin 3 → Lp H 2 μ, (⇑v =ᵐ[μ] fun x => u (V.flow t x)) ∧
      (∀ j, ⇑(dv j) =ᵐ[μ] V.flowGradient t (fun j => du j) j) ∧
      HasHilbertWeakGradient (fun x => E (v x)) (fun j => dv j) := by
  have mv := V.memLp_flow t (Lp.memLp u)
  have md (j : Fin 3) : MemLp (V.flowGradient t (fun i => du i) j) 2 μ :=
    memLp_finsetSum _ fun b _ => (V.memLp_flow t (Lp.memLp (du b))).const_smul _
  refine ⟨mv.toLp _,fun j => (md j).toLp _,mv.coeFn_toLp,fun j => (md j).coeFn_toLp,?_⟩
  apply chartWeakGradient_congr_ae (V.weakGradient_flow t weak) _ (fun j => (Filter.EventuallyEq.symm (md j).coeFn_toLp))
  exact (Filter.EventuallyEq.symm mv.coeFn_toLp).mono fun x h => congrArg E h

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
