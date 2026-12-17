import ThermalCrystals.Ground.GenericConormalFiniteFlow
import ThermalCrystals.Ground.GenericConormalFlowDomain

/-! # Weak derivatives of the finite-time L² orbit on a dense family of probes -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
open private probe_memLp inner_probe from ThermalCrystals.Ground.GenericConormalFlowDomain
open private gradient_pair from ThermalCrystals.Ground.GenericConormalMovedColumn
local instance : CompleteSpace (Phys →L[ℝ] Phys) := ContinuousLinearMap.instCompleteSpace
local instance : NormedAlgebra ℚ (Phys →L[ℝ] Phys) := .restrictScalars ℚ ℝ _
local notation "μ" => (volume : Measure Phys)

theorem flow_add_time (V : ConormalGenerator) (t s : ℝ) (x : Phys) : V.flow (t+s) x=V.flow t (V.flow s x) := by
  cases V with
  | dilation => simp only [flow,Real.exp_add,smul_smul]
  | rotation j =>
    change NormedSpace.exp ((t+s) • rotationGenerator j) x=(NormedSpace.exp (t • rotationGenerator j)*NormedSpace.exp (s • rotationGenerator j)) x
    have commute : Commute (t • rotationGenerator j) (s • rotationGenerator j) := by
      apply ContinuousLinearMap.ext
      intro y
      change t • rotationGenerator j (s • rotationGenerator j y)=s • rotationGenerator j (t • rotationGenerator j y)
      simp only [map_smul,smul_smul,mul_comm]
    rw [add_smul t s (rotationGenerator j),NormedSpace.exp_add_of_commute commute]

private theorem flow_generator (V : ConormalGenerator) (t : ℝ) (x : Phys) :
    V.flowMap t (V.generatorMap x)=V.generatorMap (V.flow t x) := by
  have h := ((V.flowMap t).hasFDerivAt.comp_hasDerivAt (0:ℝ) (V.flow_hasDerivAt x 0))
  have dz : HasDerivAt (fun s : ℝ => t+s) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add t
  have k := (V.flow_hasDerivAt x (t+0)).scomp (0:ℝ) dz
  have he : (fun s => V.flowMap t (V.flow s x))=fun s => V.flow (t+s) x := by
    funext s;rw [flowMap_apply,flow_add_time]
  change HasDerivAt (fun s => V.flowMap t (V.flow s x)) _ 0 at h
  rw [he] at h
  simpa only [flow_zero,add_zero,one_smul,Function.comp_def] using h.unique k

private theorem coeff_eq (V : ConormalGenerator) (x : Phys) (i : Fin 3) : V.coeff i x=(V.generatorMap x) i := by
  let p := (EuclideanSpace.proj i : Phys →L[ℝ] ℝ)
  have h := V.testDerivative_eq p x
  have val (z : Phys) : p z=z i := rfl
  simpa only [testDerivative,p.fderiv,val,PiLp.single_apply,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] using h

private theorem transported_generator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (V : ConormalGenerator) (t : ℝ)
    (g : Fin 3 → Phys → H) (x : Phys) : V.ofGradient (V.flowGradient t g) x=V.ofGradient g (V.flow t x) := by
  simp only [ofGradient,coeff_eq,gradient_pair,flow_generator]

private theorem nonsingular (V : ConormalGenerator) (t : ℝ) : QuasiMeasurePreserving (V.flow t) μ μ := by
  cases V with
  | rotation j => exact (rotationFlow j t).measurePreserving.quasiMeasurePreserving
  | dilation =>
    refine ⟨(continuous_const_smul (Real.exp t) : Continuous (fun z : Phys => Real.exp t • z)).aemeasurable,?_⟩
    change Measure.map (fun z : Phys => Real.exp t • z) μ ≪ μ
    rw [Measure.map_addHaar_smul μ (Real.exp_ne_zero t)]
    exact Measure.smul_absolutelyContinuous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normed-space representative of the orbit under the actual coordinate flow. -/
def pullColumn (V : ConormalGenerator) (t : ℝ) (u : Lp H 2 μ) : Lp H 2 μ := (V.memLp_flow t (Lp.memLp u)).toLp _

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem pullColumn_ae (V : ConormalGenerator) (t : ℝ) (u : Lp H 2 μ) :
    ⇑(V.pullColumn t u) =ᵐ[μ] fun x => u (V.flow t x) := (V.memLp_flow t (Lp.memLp u)).coeFn_toLp

def flowProbe {φ : Phys → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : H) : Lp H 2 μ :=
  (probe_memLp hs.continuous hc v).toLp _

/-- The full orbit has the actual transported weak generator as its derivative
when tested against each elementary real test and arbitrary Hilbert vector. -/
theorem flow_probe_deriv (V : ConormalGenerator) (t : ℝ) (u d : Lp H 2 μ) (du : Fin 3 → Lp H 2 μ)
    (weak : HasHilbertWeakGradient u (fun j => du j)) (gen : ⇑d =ᵐ[μ] V.ofGradient (fun j => du j))
    (φ : Phys → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v : H) :
    let probe := flowProbe hs hc v
    HasDerivAt (fun s => inner ℂ probe (V.pullColumn s u)) (inner ℂ probe (V.pullColumn t d)) t := by
  intro probe
  let T := fun s => ∫ x : Phys, φ x • u (V.flow s x)
  have mem := V.memLp_flow t (Lp.memLp u)
  have gd (j : Fin 3) : MemLp (V.flowGradient t (fun a => du a) j) 2 μ :=
    memLp_finsetSum _ fun b _ => (V.memLp_flow t (Lp.memLp (du b))).const_smul _
  have diff := V.tendsto_test_difference mem gd (V.weakGradient_flow t weak) φ hs hc
  let dT := ∫ x : Phys, φ x • d (V.flow t x)
  have read : (∫ x : Phys, φ x • V.ofGradient (V.flowGradient t (fun a => du a)) x)=dT := by
    apply integral_congr_ae
    filter_upwards [(V.nonsingular t).ae_eq_comp gen] with x hx
    exact congrArg (φ x • ·) ((transported_generator ..).trans hx.symm)
  have td : HasDerivAt T dT t := by
    apply hasDerivAt_iff_tendsto_slope_zero.mpr
    rw [←read]
    simpa only [T,flow_add_time,Function.comp_apply] using diff
  have pair (z : Lp H 2 μ) (s : ℝ) :
      inner ℂ probe (V.pullColumn s z) = inner ℂ v (∫ x : Phys, φ x • z (V.flow s x)) := by
    rw [show inner ℂ probe (V.pullColumn s z)=_ from inner_probe _ hs.continuous hc v]
    apply congrArg (inner ℂ v) (integral_congr_ae _)
    exact (V.pullColumn_ae s z).mono fun x hx => congrArg (φ x • ·) hx
  simp_rw [pair]
  exact ((innerSL ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t td

end ThermalCrystals.Ground.ColumnEngine.ConormalGenerator
