import ThermalCrystals.Ground.TwoHoleTheoremMForcingCompatibility
import ThermalCrystals.Ground.MixedChartJet
import ThermalCrystals.Ground.TwoHoleFirstLiftStatements
import ThermalCrystals.Ground.TwoHoleTheoremMWeights
import ThermalCrystals.Ground.TheoremJSecondTraceMask
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
import ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart
import ThermalCrystals.Ground.PhysicalVaryingTagCutGround

/-! # Shrinking a common chart and identifying both orders of weak differentiation -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology

namespace ThermalCrystals.Ground
open AxisBootstrap LiftRegularity
open private GroundCell.m3_base_on_common_ball from ThermalCrystals.Ground.TwoHoleTheoremMPhysicalSameChart
open private mixed_weakX_congr_on from ThermalCrystals.Ground.TwoHoleTheoremMForcingCompatibility
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
open private LiftRegularity.swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices

variable {d p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem topZero_chart_jet_ball {C r s L : ℝ}
    {f : Chart d → H} {U : List (Fin (2*d+3)) → List (Fin 3) → Chart d → H}
    (h : TopZeroChartJet (d := d) p C r s f U) (hr : L ≤ r) (hs : L ≤ s) :
    U [] [] =ᵐ[volume.restrict (ball (0 : Chart d) L)] f :=
  GroundCell.m3_base_on_common_ball hr hs h.2.2.2

/-- Agreement at the empty word identifies every shared mixed derivative
on the open set. First differentiate the receiver in swapped coordinates,
then use X uniqueness at that receiver word. -/
theorem topZero_chart_words {n a a' : ℕ}
    {U V : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (u : IsMixedSobolevJet a p U) (v : IsMixedSobolevJet a' q V)
    {O : Set (Space n × Phys)} (ho : IsOpen O)
    (eq : U [] [] =ᵐ[volume.restrict O] V [] [])
    (w : List (Fin n)) (i : List (Fin 3))
    (hw : w.length ≤ a) (hw' : w.length ≤ a') (hi : i.length ≤ p) (hi' : i.length ≤ q) :
    U w i =ᵐ[volume.restrict O] V w i := by
  refine mixed_jet_X_congr_on u v ho i hi hi' ?_ w hw hw'
  let O' : Set (Phys × Space n) := Prod.swap ⁻¹' O
  have op : IsOpen O' := ho.preimage continuous_swap
  have sw : MeasurePreserving Prod.swap
      (volume : Measure (Phys × Space n)) (volume : Measure (Space n × Phys)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have back : MeasurePreserving Prod.swap
      (volume : Measure (Space n × Phys)) (volume : Measure (Phys × Space n)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  clear hw hw' w
  induction i with
  | nil => exact eq
  | cons j i ih =>
    have ai : i.length < p := by simpa using hi
    have bi : i.length < q := by simpa using hi'
    have e := ih ai.le bi.le
    have es : (fun z : Phys × Space n => U [] i z.swap) =ᵐ[volume.restrict O']
        (fun z => V [] i z.swap) := by
      rw [EventuallyEq, ae_restrict_iff' op.measurableSet]
      exact sw.quasiMeasurePreserving.ae ((ae_restrict_iff' ho.measurableSet).mp e)
    have derv := mixed_weakX_congr_on op
      (mixedWeakY_swap (u.weakY [] i (by simp) ai))
      (mixedWeakY_swap (v.weakY [] i (by simp) bi))
      (fun k => (LiftRegularity.swap_lp (u.memLp [] (k :: i) (by simp) (by simpa using hi))).locallyIntegrable
        (by norm_num))
      (fun k => (LiftRegularity.swap_lp (v.memLp [] (k :: i) (by simp) (by simpa using hi'))).locallyIntegrable
        (by norm_num)) es j
    rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
    exact back.quasiMeasurePreserving.ae ((ae_restrict_iff' op.measurableSet).mp derv)

end ThermalCrystals.Ground
