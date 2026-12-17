import ThermalCrystals.Ground.TwoHoleTheoremMReceiverSeedChart
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroDifference

/-! # Move the interior receiver test to the state inside the X graph -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem transverse_pair_cut (J : F →L[ℝ] H) (C : F →L[ℝ] F) (E : F →L[ℝ] H)
    (comm : ∀ u v, inner ℝ (C u) v = inner ℝ u (C v) - inner ℝ (E u) (J v))
    (u v : Column n F) :
    inner ℝ (C.compLpL 2 volume u) v =
      inner ℝ u (C.compLpL 2 volume v) - inner ℝ (E.compLpL 2 volume u) (J.compLpL 2 volume v) := by
  have i := L2.integrable_inner (𝕜 := ℝ) u (C.compLpL 2 volume v)
  have j := L2.integrable_inner (𝕜 := ℝ) (E.compLpL 2 volume u) (J.compLpL 2 volume v)
  simp only [L2.inner_def]
  rw [← integral_sub i j]
  apply integral_congr_ae
  filter_upwards [C.coeFn_compLpL u, C.coeFn_compLpL v, E.coeFn_compLpL u,
    J.coeFn_compLpL v] with x cu cv eu jv
  rw [cu, cv, eu, jv, comm]

set_option maxHeartbeats 650000 in
private theorem outer_pair_cut (J : F →L[ℝ] H) (C : F →L[ℝ] F) (Y : H →L[ℝ] H)
    (cmp : J.comp C = Y.comp J) (sym : Y.toLinearMap.IsSymmetric) (E : F →L[ℝ] H)
    (comm : ∀ u v, inner ℝ (C u) v = inner ℝ u (C v) - inner ℝ (E u) (J v))
    (w t : energyGraph n J) :
    inner ℝ (transverseMask J C Y cmp w) t =
      inner ℝ w (transverseMask J C Y cmp t) -
        inner ℝ (E.compLpL 2 volume (energyTransverse J w)) (energyValue J t) := by
  rw [energy_inner J (transverseMask J C Y cmp w) t, energy_inner J w (transverseMask J C Y cmp t),
    transverseMask_transverse, transverseMask_transverse, transverse_pair_cut J C E comm]
  simp only [transverseMask_gradient, symmetric_column_pair Y sym]
  have hval : energyValue J t = J.compLpL 2 volume (energyTransverse J t) := rfl
  rw [hval]
  exact sub_add_eq_add_sub _ _ _

set_option maxHeartbeats 500000 in
private theorem outer_once_gated (J : F →L[ℝ] H)
    (A : F →L[ℝ] F) (P : H →L[ℝ] H) (cp : J.comp A = P.comp J)
    (sp : P.toLinearMap.IsSymmetric)
    (C : F →L[ℝ] F) (Y : H →L[ℝ] H) (cy : J.comp C = Y.comp J)
    (sy : Y.toLinearMap.IsSymmetric) (E : F →L[ℝ] H)
    (comm : ∀ u v, inner ℝ (C u) v = inner ℝ u (C v) - inner ℝ (E u) (J v))
    (w t : energyGraph n J) (G : Column n H)
    (law : inner ℝ w (transverseMask J C Y cy (transverseMask J A P cp t)) =
      inner ℝ G (energyValue J (transverseMask J C Y cy t))) :
    inner ℝ (transverseMask J C Y cy w) (transverseMask J A P cp t) =
      inner ℝ (Y.compLpL 2 volume G - P.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w)))
        (energyValue J t) := by
  rw [outer_pair_cut J C Y cy sy E comm, law, inner_sub_left,
    transverseMask_value J C Y cy, transverseMask_value J A P cp,
    symmetric_column_pair Y sy, symmetric_column_pair P sp]

set_option maxHeartbeats 500000 in
/-- Only test the unlocalized law on compact X tests after a single
receiver cutoff and the squared spectator mask. The input G is already
gated once. Moving the receiver and X cutoffs to the state produces
exactly two ambient errors, each gated once. -/
theorem topZero_two_cut_once_gated (J : F →L[ℝ] H)
    (A : F →L[ℝ] F) (P : H →L[ℝ] H) (cp : J.comp A = P.comp J)
    (sp : P.toLinearMap.IsSymmetric)
    (C : F →L[ℝ] F) (Y : H →L[ℝ] H) (cy : J.comp C = Y.comp J)
    (sy : Y.toLinearMap.IsSymmetric) (E : F →L[ℝ] H)
    (comm : ∀ u v, inner ℝ (C u) v = inner ℝ u (C v) - inner ℝ (E u) (J v))
    (Ω : Set (Space n)) (χ : Cutoff n) (inside : tsupport (⇑χ) ⊆ Ω)
    (w : energyGraph n J) (G : Column n H) :
    let gate := transverseMask (n := n) J A P cp
    let recCut := transverseMask (n := n) J C Y cy
    (∀ t : energyGraph n J, InteriorEnergyTest J Ω t →
      inner ℝ w (recCut (gate (gate t))) = inner ℝ G (energyValue J (recCut (gate t)))) →
    let Gy := Y.compLpL 2 volume G - P.compLpL 2 volume (E.compLpL 2 volume (energyTransverse J w))
    ∀ t : energyGraph n J, inner ℝ (cutEnergy J χ (recCut w)) (gate (gate t)) =
      inner ℝ (cutColumn χ Gy - P.compLpL 2 volume (chartError J χ (recCut w)))
        (energyValue J (gate t)) := by
  intro gate recCut law Gy t
  refine topZero_localized_once_gated J A P cp sp χ (recCut w) Gy ?_ t
  intro z
  have hc (u : energyGraph n J) : gate (cutEnergy J χ u) = cutEnergy J χ (gate u) :=
    transverseMask_cutEnergy J A P cp χ u
  have first : gate (cutEnergy J χ z) = cutEnergy J χ (gate z) := hc z
  have second : gate (gate (cutEnergy J χ z)) = cutEnergy J χ (gate (gate z)) :=
    (congrArg gate first).trans (hc (gate z))
  have test := law (cutEnergy J χ z) (cutEnergy_interior J Ω χ inside z)
  have moved : inner ℝ (recCut w) (gate (gate (cutEnergy J χ z))) =
      inner ℝ Gy (energyValue J (gate (cutEnergy J χ z))) :=
    outer_once_gated J A P cp sp C Y cy sy E comm w (gate (cutEnergy J χ z)) G test
  rw [second, first] at moved
  exact moved

end ThermalCrystals.Ground.LiftRegularity
