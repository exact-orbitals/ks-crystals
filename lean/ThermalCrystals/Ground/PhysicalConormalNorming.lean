import ThermalCrystals.Ground.PhysicalConormalGate

/-! # The exact graph norm required by the physical conormal induction -/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground.ColumnEngine.TransverseDomain
variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "μ" => (volume : Measure Phys)

omit [CompleteSpace Q] in
/-- The closed transverse graph inherits the Hilbert product norm, including
every ambient Cartesian derivative and the physical spectator form coordinate. -/
theorem supportedChart_norming (E : Q →L[ℂ] K) (inj : Function.Injective E) {Y : Set Phys} (mY : MeasurableSet Y)
    (w : graph (embed E mY)) :
    ‖w‖^2=‖(supportedChart E inj mY).spectator w‖^2+∑ i, ‖(supportedChart E inj mY).dy i w‖^2 := by
  change ‖w.val‖^2=‖w.val.fst‖^2+∑ i, ‖w.val.snd i‖^2
  exact (WithLp.prod_norm_sq_eq_of_L2 w.val).trans (congrArg (fun s : ℝ => ‖w.val.fst‖^2+s)
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => Lp K 2 μ) w.val.snd))

end ThermalCrystals.Ground.ColumnEngine.TransverseDomain
