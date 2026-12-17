import ThermalCrystals.Ground.PhysicalFrozenGraphFubini

/-! # Product testing of the frozen graph in the original mode equation -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open LiftRegularity GroundCell
open private test_pair from ThermalCrystals.Ground.LiftPhysicalModeTrace
attribute [local instance] InnerProductSpace.complexToReal

local notation "ν" => (volume : Measure Phys)
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)

def NestedRep {H : Type*} [NormedAddCommGroup H] (w : Column 3 (Column 3 H)) (v : P → H) : Prop :=
  ∀ᵐ x ∂ν, ⇑(w x) =ᵐ[ν] fun y => v (x,y)

private theorem same_real_inner {E : Type*} [SeminormedAddCommGroup E]
    (a b : InnerProductSpace ℝ E) (x y : E) :
    @inner ℝ E a.toInner x y = @inner ℝ E b.toInner x y :=
  (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two E _ a x y).trans
    (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two E _ b x y).symm

private theorem kinetic_products {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : Phys → ℝ) (sφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (g : Fin 3 → Column 3 H) (v : H) :
    inner ℝ (modeKinetic φ (fun i => g i)) v=∑ i : Fin 3, inner ℝ (∫ x,
      fderiv ℝ φ x (EuclideanSpace.single i 1) • g i x) v := by
  let d := fun (i : Fin 3) x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  have integ (i : Fin 3) : Integrable (fun x => d i x • g i x) ν :=
    ((Lp.memLp (g i)).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      ((sφ.continuous_fderiv (by simp)).clm_apply continuous_const) (kφ.fderiv_apply ℝ _)
  change inner ℝ (∫ x, ∑ i : Fin 3, d i x • g i x) v=_
  rw [integral_finsetSum _ (fun i _ => integ i),sum_inner]

private theorem tested_dual {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (J : E →L[ℝ] H)
    (φ : Phys → ℝ) (cφ : Continuous φ) (kφ : HasCompactSupport φ) (θ : E)
    (s : Column 3 E) (r : Column 3 H) (rep : ∀ᵐ x ∂ν, inner ℝ (s x) θ = -inner ℝ (r x) (J θ)) :
    inner ℝ (∫ x, φ x • s x) θ = -inner ℝ (∫ x, φ x • r x) (J θ) := by
  rw [(test_pair φ cφ kφ s (Lp.memLp s) θ).2,(test_pair φ cφ kφ r (Lp.memLp r) (J θ)).2,←integral_neg]
  apply integral_congr_ae
  filter_upwards [rep] with x e
  rw [e,mul_neg]

section Graph
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (I : Q →L[ℝ] H) (B : Lp (Q →L[ℝ] Q) ∞ ν) (G : SecondTagDomainAt I B)
local notation "J" => ContinuousLinearMap.comp (energyValue (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "pr" => ContinuousLinearMap.comp (energyTransverse (n:=3) I) G.toGraph.toContinuousLinearMap
local notation "dy" => fun (j : Fin 3) => ContinuousLinearMap.comp (energyGradient I j) G.toGraph.toContinuousLinearMap

set_option maxHeartbeats 1700000 in
/-- The six physical product pairings on the joint chart imply the mode-test
equation on the actual y graph. The x-dependent form source is tested through
the negative adjoint, while every ambient term has the original L² pairing. -/
theorem frozen_tensor_to_mode (φ : Phys → ℝ) (sφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    (w : Column 3 G.Carrier) (gx : Fin 3 → Column 3 (Column 3 H)) (ambient : Column 3 (Column 3 H))
    (r : Column 3 (Column 3 Q)) (s : Column 3 G.Carrier) (θ : G.Carrier)
    (ux uy : Fin 3 → P → H) (frozen rem : P → Q) (src : P → H)
    (v : Phys → H) (dv : Fin 3 → Phys → H) (q : Phys → Q)
    (hx : ∀ i, NestedRep (gx i) (ux i)) (hy : ∀ i, NestedRep (frozenTensorYDerivative I B G i w) (uy i))
    (hf : NestedRep (frozenTensorFormRow I B G w) frozen) (hr : NestedRep r rem) (hs : NestedRep ambient src)
    (hv : ⇑(J θ) =ᵐ[ν] v) (hd : ∀ i, ⇑((dy) i θ) =ᵐ[ν] dv i) (hq : ⇑(pr θ) =ᵐ[ν] q)
    (dual : ∀ᵐ x ∂ν, inner ℝ (s x) θ = -inner ℝ (r x) (pr θ)) :
    let d := fun (i : Fin 3) x => fderiv ℝ φ x (EuclideanSpace.single i 1)
    let kx := fun i (z : P) => inner ℝ (d i z.1 • v z.2) (ux i z)
    let ky := fun i (z : P) => inner ℝ (φ z.1 • dv i z.2) (uy i z)
    let f := fun z : P => inner ℝ (φ z.1 • q z.2) (frozen z)
    let a := fun z : P => inner ℝ (φ z.1 • v z.2) (src z)
    let r₀ := fun z : P => inner ℝ (φ z.1 • q z.2) (rem z)
    (∀ i, Integrable (kx i) μ ∧ Integrable (ky i) μ) → Integrable f μ → Integrable a μ → Integrable r₀ μ →
    (1/2:ℝ)*(∑ i, ∫ z, kx i z)+(1/2:ℝ)*(∑ i, ∫ z, ky i z)+(∫ z, f z)=(∫ z, a z)-(∫ z, r₀ z) →
    inner ℝ (∫ x, φ x • w x) θ + (1/2:ℝ)*inner ℝ (modeKinetic φ (fun i => gx i)) (J θ) =
      inner ℝ (∫ x, φ x • ambient x) (J θ)+inner ℝ (∫ x, φ x • s x) θ := by
  intro d kx ky f a r₀ ik iff ia ir law
  have xx (i : Fin 3) := physical_tensor_pair (d i)
    ((sφ.continuous_fderiv (by simp)).clm_apply continuous_const) (kφ.fderiv_apply ℝ _)
    (gx i) (J θ) (ux i) v (hx i) hv (ik i).1
  have yy (i : Fin 3) := physical_tensor_pair φ sφ.continuous kφ (frozenTensorYDerivative I B G i w)
    ((dy) i θ) (uy i) (dv i) (hy i) (hd i) (ik i).2
  have ff := physical_tensor_pair φ sφ.continuous kφ (frozenTensorFormRow I B G w) (pr θ) frozen q hf hq iff
  have aa := physical_tensor_pair φ sφ.continuous kφ ambient (J θ) src v hs hv ia
  have rr := physical_tensor_pair φ sφ.continuous kφ r (pr θ) rem q hr hq ir
  let native : InnerProductSpace ℝ (Column 3 H) := MeasureTheory.L2.innerProductSpace
  let restricted : InnerProductSpace ℝ (Column 3 H) := InnerProductSpace.complexToReal
  have wx := kinetic_products φ sφ kφ gx (J θ)
  have wy := frozen_form_tensor_pair I B G φ sφ.continuous kφ w θ
  have xd : inner ℝ (modeKinetic φ (fun i => gx i)) (J θ)=∑ i, ∫ z, kx i z :=
    (same_real_inner native restricted _ _).trans (wx.trans (Finset.sum_congr rfl fun i _ =>
      (same_real_inner restricted native _ _).trans (xx i).symm))
  have yd : inner ℝ (∫ x, φ x • w x) θ = (∫ z, f z)+(1/2:ℝ)*(∑ i, ∫ z, ky i z) :=
    wy.trans (congrArg₂ (·+·) ff.symm (congrArg ((1/2:ℝ)*·) (Finset.sum_congr rfl fun i _ => (yy i).symm)))
  have dual' := tested_dual pr φ sφ.continuous kφ θ s r dual
  have aeq : (∫ z, a z)=inner ℝ (∫ x, φ x • ambient x) (J θ) :=
    aa
  rw [xd,yd,dual',←aeq,←rr]
  linarith only [law]
end Graph

end ThermalCrystals.Ground
