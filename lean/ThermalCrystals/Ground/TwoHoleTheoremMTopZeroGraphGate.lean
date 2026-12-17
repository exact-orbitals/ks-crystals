import ThermalCrystals.Ground.PhysicalSecondTagIMS
import ThermalCrystals.Ground.GenericTwoTagExteriorEnergy
import ThermalCrystals.Ground.TwoHoleTheoremMTopCoulombFlux
import ThermalCrystals.Ground.TheoremJSecondTraceMask

/-! # The J₁ IMS column reads the wider first-lift witness exactly -/

noncomputable section

open ContinuousLinearMap
namespace ThermalCrystals.Ground
open PhysicalBoundary

open private derivativeMask_padded from ThermalCrystals.Ground.GenericTwoTagExteriorEnergy

/-- Every multiplier in the physical IMS map of the mask at width `2δ`
is unchanged by first applying the wider mask at width `δ`. This is
an equality of observations, so the wider kinetic jet can be mapped
through the IMS operator before taking any X differences. -/
theorem m2_top_zero_ims_reads_wider (S : Lattice) (n : ℕ) (X Y : Cell)
    {δ : ℝ} (hδ : 0 < δ) :
    let W := (twoHoleSmoothMask S n X Y δ).restrictScalars ℝ
    let E := spectatorIMSMap S (twoHoleSmoothFirstDerivatives S n X Y (2 * δ))
    E.comp W = E := by
  intro W E
  ext1 v
  change E (W v) = E v
  let F := twoHoleSmoothFirstDerivatives S n X Y (2 * δ)
  let M := ContinuousLinearMap.pi
    (fun ij : Fin n × Fin 3 => (twoHoleColumnMult S (F.d ij.1 ij.2)).restrictScalars ℝ)
  have point : M (W v) = M v := by
    funext ij
    exact derivativeMask_padded S n X Y hδ ij.1 ij.2 v
  change Real.sqrt (1 / 2) • (PiLp.continuousLinearEquiv 2 ℝ _).symm (M (W v)) =
    Real.sqrt (1 / 2) • (PiLp.continuousLinearEquiv 2 ℝ _).symm (M v)
  rw [point]

end ThermalCrystals.Ground
end

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace ThermalCrystals.Ground.GroundCell
open LiftRegularity PhysicalBoundary GateKinetic
-- Realify the physical fibres only. Nested columns use the real L² inner product.
attribute [local instance] physicalFluxCarrierReal physicalFluxColumnReal

variable {Λ : Lattice} {M : NeutralMotif Λ} {l n : ℕ} {hl : 1 ≤ l} {E : GroundCell M l hl}
    {hN : M.q * l ^ 3 = n + 2}
    {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
    {X Y : Cell} {pad wide C a D : ℝ} {B : ℕ → ℝ}
    {Qw : E.NormingExteriorForm hN g X Y wide C}
local notation "S" => Λ.supercell l hl
local notation "K" => ColumnSpace' S n

private theorem gate_column_absorbs {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (R : U →L[ℝ] U) (G : U →L[ℝ] V)
    (act : G.comp R = G) :
    (G.compLpL 2 (volume : Measure Phys)).comp (R.compLpL 2 volume) =
      G.compLpL 2 volume := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [G.coeFn_compLpL (R.compLpL 2 volume u), R.coeFn_compLpL u,
    G.coeFn_compLpL u] with y h k e
  rw [ContinuousLinearMap.comp_apply, h, k, e]
  exact DFunLike.congr_fun act (u y)

private theorem gate_loss_absorbs (S₀ : Lattice) (n₀ : ℕ) (X₀ Y₀ : Cell)
    {r t : ℝ} (hr : 0 < r) (ht : t = 2*r) :
    (spectatorIMSMap S₀ (twoHoleSmoothFirstDerivatives S₀ n₀ X₀ Y₀ t)).comp
      ((twoHoleSmoothMask S₀ n₀ X₀ Y₀ r).restrictScalars ℝ) =
    spectatorIMSMap S₀ (twoHoleSmoothFirstDerivatives S₀ n₀ X₀ Y₀ t) := by
  subst t
  exact m2_top_zero_ims_reads_wider S₀ n₀ X₀ Y₀ hr

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 1400000 in
/-- The same smooth form map supplies the energy mask and the IMS
bound. The two observations on the kinetic fibre are unchanged after
insertion of the wider mask. -/
theorem m2_top_zero_varying_gate (F : PhysicalSecondTagFields Qw a D B)
    (ha : 0 < a) (hD : 1 ≤ D) {δ : ℝ} (hδ : 0 < δ) :
    let width := 2 * δ / (l : ℝ)
    let I := Qw.evaluation.restrictScalars ℝ
    let T := F.varyingDomain ha hD
    let J := (energyValue I).comp T.toGraph.toContinuousLinearMap
    let P := (twoHoleSmoothMask S n X Y width).restrictScalars ℝ
    let A := (m2_exists_smooth_flux_gate (Q := Qw) width).choose
    let cmp : I.comp A = P.comp I := (m2_exists_smooth_flux_gate (Q := Qw) width).choose_spec
    let M₁ := T.toGraph.symm.toContinuousLinearMap.comp
      ((energyMaskMap (m := 3) I (physicalEvaluation_injective Qw) A P cmp).comp
        T.toGraph.toContinuousLinearMap)
    let L := P.compLpL 2 (volume : Measure Phys)
    let N := (spectatorIMSMap S (twoHoleSmoothFirstDerivatives S n X Y width)).compLpL 2
      (volume : Measure Phys)
    let R := ((twoHoleSmoothMask S n X Y (δ / (l : ℝ))).restrictScalars ℝ).compLpL 2
      (volume : Measure Phys)
    J.comp M₁ = L.comp J ∧ L.toLinearMap.IsSymmetric ∧
      (∀ z : T.Carrier, ‖M₁ z‖ ^ 2 ≤ inner ℝ z (M₁ (M₁ z)) + ‖N (J z)‖ ^ 2) ∧
      L.comp R = L ∧ N.comp R = N := by
  intro width I T J P A cmp M₁ L N R
  let Z := twoHoleSmoothFirstDerivatives S n X Y width
  let Loss := spectatorIMSMap S Z
  let W := (twoHoleSmoothMask S n X Y (δ / (l : ℝ))).restrictScalars ℝ
  have rep : twoHoleColumnMult S (twoHoleSmoothRep n X Y width) =
      twoHoleSmoothMask S n X Y width :=
    ContinuousLinearMap.ext (twoHoleColumnMult_smoothRep S n X Y width)
  have compat : I.comp A =
      ((twoHoleColumnMult S (twoHoleSmoothRep n X Y width)).restrictScalars ℝ).comp I := by
    rw [rep]
    exact cmp
  have sym : P.toLinearMap.IsSymmetric := fun x y =>
    congrArg Complex.re ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_twoHoleSmoothMask S n X Y width)) x y)
  have ims := F.lp_mask_ims ha Z (twoHoleSmoothRep_perm n X Y width) A compat
  have gate := secondTagVaryingDomain_mask I (physicalEvaluation_injective Qw) A P Loss cmp sym
    (F.lp 0 Fin.elim0) T (ims.mono fun _ h u => (h u).le)
  have hr : 0 < δ / (l : ℝ) := by positivity
  have scale : width = 2 * (δ / (l : ℝ)) := mul_div_assoc _ _ _
  have active : P.comp W = P := ContinuousLinearMap.ext fun v =>
    twoHoleSmoothMask_comp_of_two_le S n X Y hr scale.symm.le v
  have loss_active : Loss.comp W = Loss := gate_loss_absorbs S n X Y hr scale
  have lp_active : L.comp R = L := gate_column_absorbs W P active
  have lp_loss : N.comp R = N := gate_column_absorbs W Loss loss_active
  have lsym : L.toLinearMap.IsSymmetric := fun u v => symmetric_column_pair (n := 3) P sym u v
  exact ⟨gate.1, lsym, gate.2.2, lp_active, lp_loss⟩

end ThermalCrystals.Ground.GroundCell
