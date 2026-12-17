import ThermalCrystals.Ground.ColdMixedGain
import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.LiftRowBounds
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal

/-! # Last X edges from the observed product window

Match the old X words by local weak uniqueness with the Y cutoff in
place. Remove that cutoff only when testing on the product ball.
The new X derivatives keep their global column bounds.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set Filter

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity M1Tight

variable {n p q : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
local notation "Z" => Space n × Phys

/-- A bound only at the new words suffices. The mixed jet provides every
shorter word on the plateau, including all prescribed Y derivatives. -/
theorem orderedLastEdges {L C : ℝ} (χ : Cutoff n) (η : Cutoff 3)
    (px : ∀ x ∈ ball (0 : Space n) L, χ x = 1) (py : ∀ y ∈ ball (0 : Phys) L, η y = 1)
    {U : List (Fin n) → List (Fin 3) → Z → K} (jet : IsMixedSobolevJet p q U)
    (rows : ∀ v : List (Fin 3), v.length ≤ q → ∃ b : List (Fin n) → ℝ,
      TopZeroHasRows (p+1) (m1_box χ η (U [] v)) b ∧
      ∀ w : List (Fin n), w.length = p → ∀ i, b (i::w) ≤ C) :
    LastEdges (ball 0 L) p q C U := by
  intro v hv w hw
  obtain ⟨b, ⟨R, root, grad, size⟩, cap⟩ := rows v hv
  let Y := tagCutMap (H := K) η
  let S := fun a => topZeroSlices (U a v)
  let T := fun a => Y.compLpL 2 (volume : Measure (Space n)) (S a)
  have base : ⇑(R []) =ᵐ[volume.restrict (ball 0 L)] ⇑(T []) := by
    rw [root, EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [cutColumn_ae χ (T [])] with x hx h
    exact hx.trans (by rw [px x h, one_smul])
  have weak (a : List (Fin n)) (ha : a.length < w.length) :
      HasHilbertWeakGradientN (T a) (fun j => T (j::a)) := by
    have lt := ha.trans_le hw.le
    exact weakGradient_fiber Y (S a) (fun j => S (j::a))
      (SliceTransport.gradient (g := fun j => U (j::a) v) (jet.memLp a v lt.le hv)
        (fun j => jet.memLp (j::a) v (by simpa using lt) hv) (jet.weakX a v lt hv))
  have last := weak_word_on_open isOpen_ball R T w
    (fun a ha => grad a (by omega)) weak base
  obtain ⟨f, mf, ef, _⟩ := SliceRecovery.realizeWithNorm (R w)
  have same : U w v =ᵐ[volume.restrict (ball 0 L)] f := by
    have rep := topZeroSlices_ae mf
    rw [ef] at rep
    apply joint_match (jet.memLp w v hw.le hv) mf
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp last, rep, Y.coeFn_compLpL (S w),
      topZeroSlices_ae (jet.memLp w v hw.le hv)] with x hx fx tx ux
    filter_upwards [fx, ux, cutColumn_ae η (S w x)] with y fy uy cy bx by'
    have read : R w x = cutColumn η (S w x) := (hx bx).trans tx
    rw [read, cy, py y by', one_smul] at fy
    exact uy.symm.trans fy
  choose h mh eh nh using fun i : Fin n => SliceRecovery.realizeWithNorm (R (i::w))
  have finalGrad : HasHilbertWeakGradientN (topZeroSlices f) (fun i => topZeroSlices (h i)) := by
    simp_rw [ef, eh]
    exact grad w (by omega)
  refine ⟨h, fun i => ⟨mh i, (nh i).trans_le ((size (i::w) (by simp [hw])).trans (cap w hw i)), ?_⟩⟩
  intro φ hs hc sub
  have inside := (tsupport_fderiv_apply_subset (f := φ) ℝ (ex i)).trans sub
  exact (integral_congr_ae (supported_smul measurableSet_ball inside same)).trans
    (SliceTransport.joint_coordinate mf mh finalGrad hs hc i)

end ThermalCrystals.Ground.ColdGain
