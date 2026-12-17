import ThermalCrystals.Ground.ColdLowerExternal
import ThermalCrystals.Ground.ColdColumnProbe
import ThermalCrystals.Ground.LiftReceiverProbe
import ThermalCrystals.Ground.LiftRowBounds
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut

/-! # Read localized source columns in X order -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n p q : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "Joint" => Column 3 (Column n H)
local notation:max "obsX" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure (Space n)) B
local notation:max "obs" B:max => ContinuousLinearMap.compLpL 2 (volume : Measure Phys) B

private theorem orderProbe {φ : Space n → ℝ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (a : MemLp φ 2 volume) (u : Joint) :
    probe a (SliceTransport.inXOrder u) = (obs (probe (H := H) a)) u :=
  xProbeTranspose φ hs hc u

/-- Make linearity available without choosing representatives for a sum. -/
def sourceOrder : Joint →ₗ[ℝ] Column n (Column 3 H) where
  toFun := SliceTransport.inXOrder
  map_add' u v := by
    apply topZero_probe_ext (m := n) (H := Column 3 H)
    intro φ hs hc a
    let L := obs (probe (H := H) a)
    exact (orderProbe hs hc a (u + v)).trans ((map_add L u v).trans
      ((congrArg₂ (· + ·) (orderProbe hs hc a u) (orderProbe hs hc a v)).symm.trans
        (map_add (probe (H := Column 3 H) a) _ _).symm))
  map_smul' t u := by
    apply topZero_probe_ext (m := n) (H := Column 3 H)
    intro φ hs hc a
    let L := obs (probe (H := H) a)
    exact (orderProbe hs hc a (t • u)).trans ((map_smul L t u).trans
      ((congrArg (t • ·) (orderProbe hs hc a u)).symm.trans
        (map_smul (probe (H := Column 3 H) a) t _).symm))

theorem sourceOrder_map (B : H →L[ℝ] H) (u : Joint) :
    (obs B).compLpL 2 (volume : Measure (Space n)) (sourceOrder u) =
      sourceOrder ((obsX B).compLpL 2 (volume : Measure Phys) u) := by
  have data := (SliceTransport.inXOrder_spec (m := 3) (n := n) u).choose_spec
  have mapped := (congrArg (obs (obsX B)) data.2.1).trans (SliceTransport.map_outer B data.1)
  exact ((congrArg (obsX (obs B)) data.2.2).trans (SliceTransport.map_slices B data.1)).trans
    (SliceTransport.inXOrder_eq (B.comp_memLp' data.1) mapped).symm

theorem sourceOrder_cutY (η : Cutoff 3) (u : Joint) :
    sourceOrder (cutColumn η u) =
      (tagCutMap (H := H) η).compLpL 2 (volume : Measure (Space n)) (sourceOrder u) := by
  refine topZero_probe_ext (m := n) (H := Column 3 H) ?_
  intro φ hs hc a
  let P : Column n H →L[ℝ] H := probe a
  let K : Column 3 H →L[ℝ] Column 3 H := tagCutMap η
  calc
    probe (H := Column 3 H) a (sourceOrder (cutColumn η u)) = (obs P) (cutColumn η u) :=
      orderProbe hs hc a (cutColumn η u)
    _ = cutColumn η ((obs P) u) := cutColumn_compLp P η u
    _ = K ((obs P) u) := (tagCutMap_apply η ((obs P) u)).symm
    _ = K (probe (H := Column 3 H) a (sourceOrder u)) := congrArg K (orderProbe hs hc a u).symm
    _ = probe (H := Column 3 H) a ((obsX K) (sourceOrder u)) :=
      (ColumnTransport.probe_map K a (sourceOrder u)).symm

theorem sourceOrder_cutX (ξ : Cutoff n) (u : Joint) :
    sourceOrder ((tagCutMap (H := H) ξ).compLpL 2 (volume : Measure Phys) u) =
      cutColumn ξ (sourceOrder u) := by
  refine topZero_probe_ext (m := n) (H := Column 3 H) ?_
  intro φ hs hc a
  have c : MemLp (φ * ⇑ξ) 2 volume :=
    (hs.continuous.mul ξ.continuous).memLp_of_hasCompactSupport hc.mul_right
  let P : Column n H →L[ℝ] H := probe a
  let Q : Column n H →L[ℝ] H := probe c
  let K : Column n H →L[ℝ] Column n H := tagCutMap ξ
  have move : P.comp K = Q := ColumnTransport.probe_cut_comp (H := H) ξ a c
  calc
    probe (H := Column 3 H) a (sourceOrder ((obs K) u)) = (obs P) ((obs K) u) :=
      orderProbe hs hc a ((obs K) u)
    _ = (obs (P.comp K)) u := fiber_comp K P u
    _ = (obs Q) u := congrArg (fun L : Column n H →L[ℝ] H => (obs L) u) move
    _ = probe (H := Column 3 H) c (sourceOrder u) := (orderProbe (hs.mul ξ.contDiff) hc.mul_right c u).symm
    _ = probe (H := Column 3 H) a (cutColumn ξ (sourceOrder u)) :=
      (ColumnTransport.probe_cut ξ a c (sourceOrder u)).symm

theorem sourceOrder_box (ξ : Cutoff n) (η : Cutoff 3) {f : Space n × Phys → H} (mf : MemLp f 2 volume) :
    sourceOrder (topZeroBox ξ η f) = m1_box ξ η f := by
  have inner : sourceOrder (topZeroOuter f) = topZeroSlices f :=
    SliceTransport.inXOrder_eq mf rfl
  let K : Column 3 H →L[ℝ] Column 3 H := tagCutMap η
  exact (sourceOrder_cutX ξ (cutColumn η (topZeroOuter f))).trans
    (congrArg (cutColumn ξ) ((sourceOrder_cutY η (topZeroOuter f)).trans
      (congrArg (obsX K) inner)))

local notation "Word" => List (Fin 3)
local notation "Sheet" => List (Fin n) → Word → Space n × Phys → H

/-- Only the observed jet pays for X derivatives. Matching the two roots
on the product window identifies all thirteen receiver rows before
applying the ordered X estimates. -/
theorem externalSourceRows (B : H →L[ℝ] H) (ξ : Cutoff n) (η : Cutoff 3) {Y T : Sheet} {D : ℝ}
    (src : IsMixedSobolevJet q 2 Y) (jet : IsMixedSobolevJet p 2 T)
    (cap : mixedJetNormSq T p 2 ≤ D^2) {O : Set (Space n × Phys)} (meas : MeasurableSet O)
    (sub : tsupport (⇑ξ) ×ˢ tsupport (⇑η) ⊆ O)
    (eq : (fun z => B (Y [] [] z)) =ᵐ[volume.restrict O] T [] [])
    (v : Word) (hv : v.length ≤ 2) :
    TopZeroHasRows p ((obs B).compLpL 2 (volume : Measure (Space n)) (sourceOrder (topZeroBox ξ η (Y [] v))))
      (topZeroBoxCost ξ η |D|) := by
  rw [sourceOrder_map, externalBoxAgreement B ξ η src jet meas sub eq v hv,
    sourceOrder_box ξ η (jet.memLp [] v (by simp) hv)]
  exact topZero_mixed_rows_budget ξ η jet v hv (abs_nonneg D) (by rw [sq_abs]; exact cap)

end ThermalCrystals.Ground.ColdGain
