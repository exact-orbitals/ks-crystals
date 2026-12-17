import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Principal
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Drift
import ThermalCrystals.Ground.TheoremJTestedScalar
import ThermalCrystals.Ground.LiftWeightedLocalized

/-! # Kinetic source of the once-weighted empty receiver row -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace ThermalCrystals.Ground.LiftRegularity
open private principal_mask from ThermalCrystals.Ground.LiftPrincipalSecondTag

variable {n p : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

set_option maxHeartbeats 500000 in
private theorem tower_mask_drift (hn : 2 < n) (J : F →L[ℝ] H)
    (A : F →L[ℝ] F) (P : H →L[ℝ] H) (cmp : J.comp A = P.comp J)
    (κ : ℝ) (w : energyGraph n J) :
    originalDriftForcing J κ (fun _ => 0) (transverseMask J A P cmp w) =
      P.compLpL 2 volume (originalDriftForcing J κ (fun _ => 0) w) := by
  have zero : jetColumn (fun _ : Space n => (0 : H)) = 0 := by
    apply Lp.ext
    exact (jetColumn_ae (MemLp.zero (ε := H) (μ := volume) (p := 2))).trans
      (Lp.coeFn_zero H 2 volume).symm
  have step (i : Fin n) (u : Column n H) :
      jetColumn (fun x => liftDriftComponent κ i x • P.compLpL 2 volume u x) =
        P.compLpL 2 volume (jetColumn (fun x => liftDriftComponent κ i x • u x)) := by
    have m := liftDriftComponent_memLp_top hn κ i
    let v := jetColumn (fun x => liftDriftComponent κ i x • u x)
    apply Lp.ext
    filter_upwards [jetColumn_ae (m.smul (Lp.memLp (P.compLpL 2 volume u))),
      P.coeFn_compLpL u,P.coeFn_compLpL v,jetColumn_ae (m.smul (Lp.memLp u))] with x h e a b
    change v x = liftDriftComponent κ i x • u x at b
    change jetColumn (fun t => liftDriftComponent κ i t • P.compLpL 2 volume u t) x =
      liftDriftComponent κ i x • P.compLpL 2 volume u x at h
    change jetColumn (fun t => liftDriftComponent κ i t • P.compLpL 2 volume u t) x =
      P.compLpL 2 volume v x
    rw [h,e,a,b,map_smul]
  simp only [originalDriftForcing,zero,zero_add,transverseMask_gradient,transverseMask_value,
    step,map_add,map_smul,map_sum]

end ThermalCrystals.Ground.LiftRegularity
