import ThermalCrystals.ContinuumTargetMass
import Mathlib.MeasureTheory.Function.Holder

/-! Real L² realization of the corrected continuum map on a potential ball.
The density floor makes the reciprocal continuous in the uniform topology.
Only the density needs uniform convergence here. Strong L² convergence
suffices for the spectral energy and kinetic densities. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget

private abbrev X := Lp ℝ 2 μcell

private def reciprocal (m : ℝ) (hm : 0 < m) : C(ℝ,ℝ) :=
  ⟨fun y => (max m y)⁻¹, (continuous_const.max continuous_id).inv₀
    (fun y => (hm.trans_le (le_max_left m y)).ne')⟩

private def physicalIntegral (L : Lattice) : C(Cell, ℝ) →L[ℝ] ℝ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 (cellMeasure L) ℝ)

private theorem physicalIntegral_apply (L : Lattice) (u : C(Cell, ℝ)) :
    physicalIntegral L u = ∫ x, u x ∂cellMeasure L := by
  change L1.integral ((ContinuousMap.toLp 1 (cellMeasure L) ℝ) u) = _
  rw [L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) _ u)

private def product := (ContinuousLinearMap.mul ℝ ℝ).holderL μcell ∞ 2 2

/-- On a ball with density floor m the cutoff agrees with the true
reciprocal. It defines a continuous extension to the full product space. -/
def correctedInLp (L : Lattice) (c m : ℝ) (hm : 0 < m)
    (r d : C(Cell, ℝ)) (g e τ : X) : X :=
  product ((ContinuousMap.toLp ∞ μcell ℝ) ((reciprocal m hm).comp r))
    ((1/4 : ℝ) • g + e - τ) +
  (c * physicalIntegral L (r - d)) • (ContinuousMap.toLp 2 μcell ℝ) (ContinuousMap.const Cell 1)

set_option maxHeartbeats 1000000 in
/-- Joint continuity promotes compact forward fields and a compact target path
to a compact set of corrected L² potentials by continuous image. -/
theorem continuous_correctedInLp {Z : Type*} [TopologicalSpace Z] (L : Lattice)
    (c m : ℝ) (hm : 0 < m) {r d : Z → C(Cell,ℝ)} {g e τ : Z → X}
    (hr : Continuous r) (hd : Continuous d) (hg : Continuous g)
    (he : Continuous e) (hτ : Continuous τ) :
    Continuous (fun z => correctedInLp L c m hm (r z) (d z) (g z) (e z) (τ z)) := by
  let q : Z → Lp ℝ ∞ μcell := fun z =>
    (ContinuousMap.toLp ∞ μcell ℝ) ((reciprocal m hm).comp (r z))
  let a : Z → X := fun z => (1 / 4 : ℝ) • g z + e z - τ z
  have hq : Continuous q := (ContinuousMap.toLp ∞ μcell ℝ).continuous.comp
    ((ContinuousMap.continuous_postcomp (reciprocal m hm)).comp hr)
  have hscalar : Continuous (fun _ : Z => (1 / 4 : ℝ)) := continuous_const
  have ha : Continuous a := ((hscalar.smul hg).add he).sub hτ
  have h₁ : Continuous (fun z => product (q z) (a z)) :=
    product.continuous₂.comp (hq.prodMk ha)
  have h₂ : Continuous (fun z => (c * physicalIntegral L (r z - d z)) •
      (ContinuousMap.toLp 2 μcell ℝ) (ContinuousMap.const Cell (1 : ℝ))) :=
    (continuous_const.mul ((physicalIntegral L).continuous.comp (hr.sub hd))).smul continuous_const
  exact h₁.add h₂

/-- The Banach-space map has precisely the physical pointwise formula in the
forward-density range, including the scalar correction on a non-unit cell. -/
theorem correctedInLp_ae (L : Lattice) (c m : ℝ) (hm : 0 < m) (r d : C(Cell,ℝ))
    (g e τ : X) (floor : ∀ᵐ x ∂μcell, m ≤ r x) :
    (correctedInLp L c m hm r d g e τ : Cell → ℝ) =ᵐ[μcell]
      correctedPotential L c d g r e τ := by
  let u := (ContinuousMap.toLp ∞ μcell ℝ) ((reciprocal m hm).comp r)
  let a := (1/4 : ℝ) • g + e - τ
  let one := (ContinuousMap.toLp 2 μcell ℝ) (ContinuousMap.const Cell (1 : ℝ))
  have hI : physicalIntegral L (r-d) = massError L r d := physicalIntegral_apply L (r-d)
  filter_upwards [Lp.coeFn_add (product u a) ((c * physicalIntegral L (r-d)) • one),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) u a,
    Lp.coeFn_sub ((1/4 : ℝ) • g + e) τ, Lp.coeFn_add ((1/4 : ℝ) • g) e,
    Lp.coeFn_smul (1/4 : ℝ) g, Lp.coeFn_smul (c * physicalIntegral L (r-d)) one,
    ContinuousMap.coeFn_toLp (p:=∞) (𝕜:=ℝ) μcell ((reciprocal m hm).comp r),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μcell (ContinuousMap.const Cell (1 : ℝ)), floor] with
    x hplus hmul hsub hadd hscale hconst hu hone hx
  change (product u a + (c * physicalIntegral L (r - d)) • one) x = _
  rw [hplus]
  change product u a x + ((c * physicalIntegral L (r - d)) • one) x = _
  change product u a x = u x * a x at hmul
  change a x = ((1/4 : ℝ) • g + e) x - τ x at hsub
  change ((1/4 : ℝ) • g + e) x = ((1/4 : ℝ) • g) x + e x at hadd
  change ((1/4 : ℝ) • g) x = (1/4) * g x at hscale
  change ((c * physicalIntegral L (r - d)) • one) x = (c * physicalIntegral L (r-d)) * one x at hconst
  change u x = (max m (r x))⁻¹ at hu
  change one x = 1 at hone
  rw [hmul,hsub,hadd,hscale,hconst,hu,hone,max_eq_right hx,hI]
  dsimp only [correctedPotential]
  ring

end ThermalCrystals.ContinuumTarget
