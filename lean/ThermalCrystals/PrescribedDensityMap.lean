module

public import ThermalCrystals.PrescribedDensityMass
public import Mathlib.MeasureTheory.Function.Holder

/-! The corrected potential as a continuous map into `L²`. The density must converge uniformly;
the energy and kinetic densities only in `L²`. -/

open MeasureTheory Filter
open scoped ENNReal
@[expose] public noncomputable section
namespace ThermalCrystals.PrescribedDensity

abbrev CellL2 := Lp ℝ 2 μcell

/-- The continuous function `1 / max m y`. -/
def reciprocalMax (m : ℝ) (hm : 0 < m) : C(ℝ,ℝ) :=
  ⟨fun y => (max m y)⁻¹, (continuous_const.max continuous_id).inv₀
    (fun y => (hm.trans_le (le_max_left m y)).ne')⟩

/-- The integral over the cell with respect to volume, as a continuous linear functional on
continuous functions. -/
def cartesianIntegral (L : Lattice) : C(Cell, ℝ) →L[ℝ] ℝ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 (cellMeasure L) ℝ)

private theorem cartesianIntegral_apply (L : Lattice) (u : C(Cell, ℝ)) :
    cartesianIntegral L u = ∫ x, u x ∂cellMeasure L := by
  rw [cartesianIntegral, ContinuousLinearMap.comp_apply, ← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) _ u)

/-- The product of a function in `L∞` and a function in `L²`. -/
def mulLinftyL2 := (ContinuousLinearMap.mul ℝ ℝ).holderL μcell ∞ 2 2

/-- The corrected potential in `L²`, with the denominator `r` replaced by `max m r`. -/
def correctedInLp (L : Lattice) (c m : ℝ) (hm : 0 < m)
    (r d : C(Cell, ℝ)) (g e τ : CellL2) : CellL2 :=
  mulLinftyL2 ((ContinuousMap.toLp ∞ μcell ℝ) ((reciprocalMax m hm).comp r))
    ((1/4 : ℝ) • g + e - τ) +
  (c * cartesianIntegral L (r - d)) • (ContinuousMap.toLp 2 μcell ℝ) (ContinuousMap.const Cell 1)

set_option maxHeartbeats 1000000 in
/-- The corrected potential depends continuously on the density in the uniform norm and on the
other fields in `L²`. -/
theorem continuous_correctedInLp {Z : Type*} [TopologicalSpace Z] (L : Lattice)
    (c m : ℝ) (hm : 0 < m) {r d : Z → C(Cell,ℝ)} {g e τ : Z → CellL2}
    (hr : Continuous r) (hd : Continuous d) (hg : Continuous g)
    (he : Continuous e) (hτ : Continuous τ) :
    Continuous (fun z => correctedInLp L c m hm (r z) (d z) (g z) (e z) (τ z)) := by
  let q : Z → Lp ℝ ∞ μcell := fun z =>
    (ContinuousMap.toLp ∞ μcell ℝ) ((reciprocalMax m hm).comp (r z))
  let a : Z → CellL2 := fun z => (1 / 4 : ℝ) • g z + e z - τ z
  have hq : Continuous q := (ContinuousMap.toLp ∞ μcell ℝ).continuous.comp
    ((ContinuousMap.continuous_postcomp (reciprocalMax m hm)).comp hr)
  have hscalar : Continuous (fun _ : Z => (1 / 4 : ℝ)) := continuous_const
  have ha : Continuous a := ((hscalar.smul hg).add he).sub hτ
  have h₁ : Continuous (fun z => mulLinftyL2 (q z) (a z)) :=
    mulLinftyL2.continuous₂.comp (hq.prodMk ha)
  have h₂ : Continuous (fun z => (c * cartesianIntegral L (r z - d z)) •
      (ContinuousMap.toLp 2 μcell ℝ) (ContinuousMap.const Cell (1 : ℝ))) :=
    (continuous_const.mul ((cartesianIntegral L).continuous.comp (hr.sub hd))).smul continuous_const
  exact h₁.add h₂

/-- Where `r ≥ m` the map is the corrected potential `(g/4 + e - τ)/r + c ∫ (r - d)`. -/
theorem correctedInLp_ae (L : Lattice) (c m : ℝ) (hm : 0 < m) (r d : C(Cell,ℝ))
    (g e τ : CellL2) (floor : ∀ᵐ x ∂μcell, m ≤ r x) :
    (correctedInLp L c m hm r d g e τ : Cell → ℝ) =ᵐ[μcell]
      correctedPotential L c d g r e τ := by
  let u := (ContinuousMap.toLp ∞ μcell ℝ) ((reciprocalMax m hm).comp r)
  let a := (1/4 : ℝ) • g + e - τ
  let one := (ContinuousMap.toLp 2 μcell ℝ) (ContinuousMap.const Cell (1 : ℝ))
  have hI : cartesianIntegral L (r-d) = massError L r d := cartesianIntegral_apply L (r-d)
  filter_upwards [Lp.coeFn_add (mulLinftyL2 u a) ((c * cartesianIntegral L (r-d)) • one),
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) u a,
    Lp.coeFn_sub ((1/4 : ℝ) • g + e) τ, Lp.coeFn_add ((1/4 : ℝ) • g) e,
    Lp.coeFn_smul (1/4 : ℝ) g, Lp.coeFn_smul (c * cartesianIntegral L (r-d)) one,
    ContinuousMap.coeFn_toLp (p:=∞) (𝕜:=ℝ) μcell ((reciprocalMax m hm).comp r),
    ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μcell (ContinuousMap.const Cell (1 : ℝ)), floor] with
    x hplus hmul hsub hadd hscale hconst hu hone hx
  change (mulLinftyL2 u a + (c * cartesianIntegral L (r - d)) • one) x = _
  rw [hplus]
  change mulLinftyL2 u a x + ((c * cartesianIntegral L (r - d)) • one) x = _
  change mulLinftyL2 u a x = u x * a x at hmul
  change a x = ((1/4 : ℝ) • g + e) x - τ x at hsub
  change ((1/4 : ℝ) • g + e) x = ((1/4 : ℝ) • g) x + e x at hadd
  change ((1/4 : ℝ) • g) x = (1/4) * g x at hscale
  change ((c * cartesianIntegral L (r - d)) • one) x = (c * cartesianIntegral L (r-d)) * one x at hconst
  change u x = (max m (r x))⁻¹ at hu
  change one x = 1 at hone
  rw [hmul,hsub,hadd,hscale,hconst,hu,hone,max_eq_right hx,hI]
  dsimp only [correctedPotential]
  ring

end ThermalCrystals.PrescribedDensity
