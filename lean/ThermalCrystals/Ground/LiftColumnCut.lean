module

public import ThermalCrystals.Ground.LiftChartCutoff

/-! # A compact cutoff as a bounded linear map on L² -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
variable {m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real multiplication by a compact transverse cutoff on an ambient column. -/
def tagCutMap (χ : Cutoff m) : Column m H →L[ℝ] Column m H := LinearMap.mkContinuous
  { toFun := cutColumn χ
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [cutColumn_ae χ (u+v),cutColumn_ae χ u,cutColumn_ae χ v,Lp.coeFn_add u v,
        Lp.coeFn_add (cutColumn χ u) (cutColumn χ v)] with y e a b c s
      simp only [e,c,s,Pi.add_apply,a,b,smul_add]
    map_smul' := fun t u => by
      apply Lp.ext
      filter_upwards [cutColumn_ae χ (t • u),cutColumn_ae χ u,Lp.coeFn_smul t u,Lp.coeFn_smul t (cutColumn χ u)]
        with y e c a b
      simp only [RingHom.id_apply,e,b,a,c,Pi.smul_apply]
      exact smul_comm .. } ‖(χ : Euclid m →ᵇ ℝ)‖ (cutColumn_norm χ)

omit [CompleteSpace H] in
/-- The continuous cutoff operator acts by scalar multiplication on the lifted column. -/
theorem tagCutMap_apply (χ : Cutoff m) (u : Column m H) : tagCutMap χ u=cutColumn χ u := rfl

end ThermalCrystals.Ground.LiftRegularity
