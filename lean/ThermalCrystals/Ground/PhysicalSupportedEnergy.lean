import ThermalCrystals.Ground.GenericAngularGaugedChart
import ThermalCrystals.Ground.PhysicalSecondTagSourceControls

/-! # The supported physical transverse graph in the frozen varying form -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open ColumnEngine TransverseDomain LiftRegularity

private theorem graph_sq {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] (L : E →L[ℝ] K) (z : energyGraph 3 L) :
    ‖z‖^2=‖energyTransverse L z‖^2+(1/2:ℝ)*(∑ i,‖energyGradient L i z‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using energy_inner L z z

private def mapOfValue {U E K : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (L : E →L[ℝ] K) (inj : Function.Injective L) (V : U →L[ℝ] K) (f : U → E)
    (val : ∀ u, L (f u)=V u) (bound : ∀ u, ‖f u‖≤‖u‖) : U →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := f
      map_add' u v := inj (by rw [val,map_add,map_add,val,val])
      map_smul' t u := inj (by simp only [val,map_smul,RingHom.id_apply]) }
    1 (fun u => (one_mul ‖u‖).symm ▸ bound u)

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [local instance] InnerProductSpace.complexToReal
attribute [local irreducible] graph supported energyGraph
set_option maxHeartbeats 800000
variable (I : Q →L[ℂ] H) {Y : Set Phys} (mY : MeasurableSet Y)

private def supportedRows (w : graph (embed I mY)) : energyGraph 3 (I.restrictScalars ℝ) :=
  energyOf (I.restrictScalars ℝ) w.val.fst.val (fun i => w.val.snd i)
    (hasHilbertWeakGradientN_three_iff.mpr ((mem_graph_iff (embed I mY) w.val).mp w.property))

private theorem rows_value (w : graph (embed I mY)) :
    energyValue (I.restrictScalars ℝ) (supportedRows I mY w)=embed I mY w.val.fst := rfl

open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy

private theorem rows_gradient (w : graph (embed I mY)) (i : Fin 3) :
    energyGradient (I.restrictScalars ℝ) i (supportedRows I mY w)=w.val.snd i :=
  gradient_rowsOf _ _ i

private theorem rows_bound (w : graph (embed I mY)) : ‖supportedRows I mY w‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have e := graph_sq (I.restrictScalars ℝ) (supportedRows I mY w)
  simp only [rows_gradient] at e
  change ‖supportedRows I mY w‖^2=‖w.val.fst.val‖^2+(1/2:ℝ)*(∑ i, ‖w.val.snd i‖^2) at e
  change _ ≤ ‖w.val‖^2
  rw [e,WithLp.prod_norm_sq_eq_of_L2 w.val,PiLp.norm_sq_eq_of_L2 _ w.val.snd]
  have h : 0≤∑ i, ‖w.val.snd i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖w.val.fst.val‖^2+_ ≤ ‖w.val.fst.val‖^2+_
  linarith only [h]

/-- Insert the three actual y derivatives into the physical half-kinetic
norm. The supported graph map is contractive for the reference graph. -/
def supportedEnergyMap (inj : Function.Injective I) :
    graph (embed I mY) →L[ℝ] energyGraph 3 (I.restrictScalars ℝ) :=
  mapOfValue (energyValue (n:=3) (I.restrictScalars ℝ)) (energyValue_injective _ inj)
    ((supportedChart I inj mY).kinetic.restrictScalars ℝ) (supportedRows I mY)
    (rows_value I mY) (rows_bound I mY)

theorem supportedEnergyMap_value (inj : Function.Injective I) (w : graph (embed I mY)) :
    energyValue (I.restrictScalars ℝ) (supportedEnergyMap I mY inj w)=embed I mY w.val.fst :=
  rows_value I mY w

theorem supportedEnergyMap_transverse (inj : Function.Injective I) (w : graph (embed I mY)) :
    energyTransverse (I.restrictScalars ℝ) (supportedEnergyMap I mY inj w)=w.val.fst.val := rfl

theorem supportedEnergyMap_gradient (inj : Function.Injective I) (w : graph (embed I mY)) (i : Fin 3) :
    energyGradient (I.restrictScalars ℝ) i (supportedEnergyMap I mY inj w)=w.val.snd i :=
  rows_gradient I mY w i

end ThermalCrystals.Ground
