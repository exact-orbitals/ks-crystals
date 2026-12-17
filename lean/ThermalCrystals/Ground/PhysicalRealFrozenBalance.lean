import ThermalCrystals.Ground.PhysicalFrozenModeData

/-! # The unrestricted physical equation on real scalar test factors -/

noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped InnerProductSpace ComplexConjugate ContDiff ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine LiftRegularity GroundCell
attribute [local instance] InnerProductSpace.complexToReal
local notation "P" => Phys × Phys
local notation "μ" => (volume : Measure P)
local notation "ν" => (volume : Measure Phys)
variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The integrated signed physical identity before restriction to real
scalar tests. The ket in the overlap may be any equivalent representative. -/
def FrozenModeData.signedProducts (D : FrozenModeData Q H) (C : ℝ) (ψ : Phys → ℂ)
    (v : Phys → H) (dv : Fin 3 → Phys → H) (q : Phys → Q) (γ : P → H) : Prop :=
  let w := fun z : P => ψ z.1 • v z.2
  let wx := fun (i : Fin 3) (z : P) => fderiv ℝ ψ z.1 (EuclideanSpace.single i 1) • v z.2
  let wy := fun (i : Fin 3) (z : P) => ψ z.1 • dv i z.2
  let f := fun z : P => inner ℝ (D.frozen z) (ψ z.1 • q z.2)
  let r := fun z : P => inner ℝ (D.remainder z) (ψ z.1 • q z.2)
  let o := fun z : P => (inner ℂ (γ z) (w z)).re
  (∀ i, Integrable (fun z => ⟪wx i z,D.dx i z⟫_ℂ) μ ∧ Integrable (fun z => ⟪wy i z,D.dy i z⟫_ℂ) μ) ∧
  Integrable f μ ∧ Integrable r μ ∧ Integrable o μ ∧
  Integrable (fun z => ⟪w z,D.drift z⟫_ℂ) μ ∧ Integrable (fun z => ⟪w z,D.pole z⟫_ℂ) μ ∧
  Integrable (fun z => ⟪w z,D.mass z⟫_ℂ) μ ∧
  ((2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wx i z,D.dx i z⟫_ℂ)).re + ((2:ℂ)⁻¹*(∑ i, ∫ z, ⟪wy i z,D.dy i z⟫_ℂ)).re +
    (∫ z, f z)+(∫ z, r z)-C*(∫ z, o z)+(∫ z, ⟪w z,D.drift z⟫_ℂ).re-(∫ z, ⟪w z,D.pole z⟫_ℂ).re-
    (∫ z, ⟪w z,D.mass z⟫_ℂ).re=(∫ z, ⟪w z,D.commutator z⟫_ℂ).re

private theorem regroup {x y f r a d p m k c o : ℝ}
    (law : x+y+f+r-c*o+d-p-m=k) (rhs : a=p+m+c*o-d+k) : x+y+f=a-r := by linarith only [law,rhs]

theorem FrozenModeData.realTest_of_signed (D : FrozenModeData Q H) (C : ℝ) (φ : Phys → ℝ)
    (sφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (v : Phys → H) (dv : Fin 3 → Phys → H)
    (q : Phys → Q) (γ : P → H) (ev : γ =ᵐ[μ] D.value) (mv : MemLp v 2 ν)
    (hf : MemLp D.value 2 μ) (hp : MemLp D.pole 2 μ) (hm : MemLp D.mass 2 μ) (hd : MemLp D.drift 2 μ)
    (hk : MemLp D.commutator 2 μ) (p : D.signedProducts C (fun x => (φ x:ℂ)) v dv q γ) :
    D.realTest C φ v dv q := by
  let ψ := fun x => (φ x:ℂ)
  let d := fun (i : Fin 3) x => fderiv ℝ φ x (EuclideanSpace.single i 1)
  let w := fun z : P => φ z.1 • v z.2
  let wx := fun (i : Fin 3) (z : P) => d i z.1 • v z.2
  let wy := fun (i : Fin 3) (z : P) => φ z.1 • dv i z.2
  have ph := physical_ofReal_test φ sφ cφ
  have dw (i : Fin 3) (z : P) : fderiv ℝ ψ z.1 (EuclideanSpace.single i 1) • v z.2=wx i z := by
    rw [ph.2.2.2]
    exact Complex.coe_smul _ _
  have h := p
  unfold FrozenModeData.signedProducts at h
  dsimp only at h
  change D.signedProducts C ψ v dv q γ at p
  have hw (z : P) : (φ z.1:ℂ) • v z.2=w z := Complex.coe_smul _ _
  have hy (i : Fin 3) (z : P) : (φ z.1:ℂ) • dv i z.2=wy i z := Complex.coe_smul _ _
  have qp (z : P) (u : Q) : inner ℝ u ((φ z.1:ℂ) • q z.2)=inner ℝ (φ z.1 • q z.2) u := by
    rw [Complex.coe_smul,real_inner_comm]
  simp only [show (fun x => (φ x:ℂ))=ψ from rfl,dw,hw,hy,qp] at h
  have xx := real_product_test_kinetic wx D.dx (fun i => (h.1 i).1)
  have yy := real_product_test_kinetic wy D.dy (fun i => (h.1 i).2)
  have mw : MemLp w 2 μ := (jointTensor_memLp (ph.1.continuous.memLp_of_hasCompactSupport ph.2.1) mv).ae_eq (.of_forall hw)
  have source := physical_ambient_source_pair C hf hp hm hd hk mw
  have ov : (∫ z, (inner ℂ (D.value z) (w z)).re)=(∫ z, (inner ℂ (γ z) (w z)).re) :=
    integral_congr_ae (ev.symm.mono fun z e => congrArg (fun v => (inner ℂ v (w z)).re) e)
  have raw := h.2.2.2.2.2.2.2
  have su := source.2.2
  rw [ov] at su
  rw [xx.2,yy.2] at raw
  exact ⟨fun i => ⟨xx.1 i,yy.1 i⟩,h.2.1,source.2.1,h.2.2.1,regroup raw su⟩

end ThermalCrystals.Ground
