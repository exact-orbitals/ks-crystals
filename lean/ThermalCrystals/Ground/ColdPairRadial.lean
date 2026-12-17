import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Drift
import ThermalCrystals.Ground.ColdPairDrift
import ThermalCrystals.Ground.ColdPairScalarRead
import ThermalCrystals.Ground.ColdXProbe

/-! # The signed Y drift on an ordered pair

The outer X test fixes a single observation of each kinetic graph.
Its value on the padded Y window suffices. Only the k derivative moves
onto the radial product, leaving the j derivative on the whole test.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {Q H : Type*}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "IdH" => ContinuousLinearMap.id ℝ H

/-- The scalar X probe and the count observation may be composed as A.
No commutation or symmetry assumption on A is needed here. -/
theorem pairRadialObservation (A : Q →L[ℝ] H) (padY : Cutoff 3) (ζ : ℝ)
    (v : Fin 3 → Column 3 Q) :
    A.compLpL 2 volume (cutColumn padY (∑ t, secondTagDriftMap ζ t [] (v t))) =
      cutColumn padY (∑ t, secondTagDriftMap ζ t [] (A.compLpL 2 volume (v t))) := by
  rw [cutColumn_compLp, map_sum]
  apply congrArg (cutColumn padY)
  apply Finset.sum_congr rfl
  intro t _
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (secondTagDriftMap ζ t [] (v t)),
    secondTagDriftMap_ae ζ t [] (v t), secondTagDriftMap_ae ζ t [] (A.compLpL 2 volume (v t)),
    A.coeFn_compLpL (v t)] with y a e h r
  rw [a, e, h, r, map_smul]

/-- Evaluate a scalar tensor by the adjoint identity for its insertion. -/
theorem graphTestPair (I : Q →L[ℝ] H) {τ : Phys → ℝ}
    (st : ContDiff ℝ ∞ τ) (ct : HasCompactSupport τ) (θ : Q) (v : Column 3 H) :
    inner ℝ v (energyValue I (yGraphTest I τ st ct θ)) = inner ℝ (yProbe τ v) (I θ) := by
  have ht : energyValue I (yGraphTest I τ st ct θ) = (scalarTest τ st ct).adjoint (I θ) := by
    rw [← xInsert_eq]
    exact DFunLike.congr_fun (xInsertValue I τ st ct) θ
  rw [ht, ContinuousLinearMap.adjoint_inner_right, scalarTest, probe_apply, yProbe]

private theorem radialValuePair (I : Q →L[ℝ] H) (padY : Cutoff 3)
    {τ : Phys → ℝ} (st : ContDiff ℝ ∞ τ) (ct : HasCompactSupport τ)
    (flat : ∀ y ∈ tsupport τ, padY y = 1) (θ : Q)
    (ζ : ℝ) (t : Fin 3) (a v : Column 3 H)
    (same : cutColumn padY a = cutColumn padY v) :
    inner ℝ (cutColumn padY (secondTagDriftMap ζ t [] a))
      (energyValue I (yGraphTest I τ st ct θ)) =
      inner ℝ (yProbe τ (fun y => liftDriftComponent ζ t y • v y)) (I θ) := by
  let r := cutColumn padY (secondTagDriftMap ζ t [] a)
  have eq : (fun y => τ y • r y) =ᵐ[volume]
      fun y => τ y • liftDriftComponent ζ t y • v y := by
    have m := cutColumn_ae padY a
    rw [same] at m
    filter_upwards [m, cutColumn_ae padY v, cutColumn_ae padY (secondTagDriftMap ζ t [] a),
      secondTagDriftMap_ae ζ t [] a] with y x z h e
    by_cases hy : y ∈ tsupport τ
    · have av := x.symm.trans z
      rw [flat y hy, one_smul, one_smul] at av
      change r y = _ at h
      simp only [h, e, flat y hy, one_smul, List.length_nil, pow_zero,
        mul_one, hardyCartesianDerivative, av]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  rw [graphTestPair]
  exact congrArg (fun w => inner ℝ w (I θ)) (integral_congr_ae eq)

/-- The two graph tests have the same value, hence the same gradient.
No injectivity assumption on the form evaluation is needed. -/
private theorem radialTestGradient (I : Q →L[ℝ] H) (η : Cutoff 3) (j : Fin 3)
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    energyGradient I j (cutEnergy I η (yGraphTest I ψ hs hc θ)) =
      energyGradient I j (yGraphTest I (⇑η * ψ) (η.contDiff.mul hs) hc.mul_left θ) := by
  have val : energyValue I (cutEnergy I η (yGraphTest I ψ hs hc θ)) =
      energyValue I (yGraphTest I (⇑η * ψ) (η.contDiff.mul hs) hc.mul_left θ) := by
    rw [cutEnergy_value]
    apply Lp.ext
    filter_upwards [cutColumn_ae η (energyValue I (yGraphTest I ψ hs hc θ)),
      yGraphTest_value I ψ hs hc θ,
      yGraphTest_value I (⇑η * ψ) (η.contDiff.mul hs) hc.mul_left θ] with y h e p
    rw [h, e, p, Pi.mul_apply, smul_smul]
  exact GraphTransport.gradient_eq (energyValue_gradient I _)
    (energyValue_gradient I _) val j

/-- One radial product on the Y graph. Move only the k derivative. -/
private theorem radialTerm (I : Q →L[ℝ] H) (padY η : Cutoff 3)
    (flat : ∀ y ∈ tsupport (⇑η), padY y = 1) (ζ : ℝ) (j k : Fin 3)
    (p : PairTest η j k) (θ : Q) (t : Fin 3) (a : Column 3 H) (z : energyGraph 3 IdH)
    (hit : cutColumn padY a = cutColumn padY (energyValue IdH z)) :
    -inner ℝ (cutColumn padY (secondTagDriftMap ζ t [] a))
      (energyValue I (yGraphTest I p.τ p.smooth₂ p.compact₂ θ)) =
      inner ℝ (m1DriftStep IdH ζ t k z)
        (energyGradient I j (cutEnergy I η (yGraphTest I p.ψ p.smooth p.compact θ))) := by
  have value := radialValuePair I padY p.smooth₂ p.compact₂
    (fun y hy => flat y (p.support hy)) θ ζ t a (energyValue IdH z) hit
  have step := m1_drift_test I ζ t j k z (⇑η * p.ψ)
    (η.contDiff.mul p.smooth) p.compact.mul_left θ
  have grad := radialTestGradient I η j p.smooth p.compact θ
  exact (congrArg Neg.neg value).trans
    (step.trans (congrArg (inner ℝ (m1DriftStep IdH ζ t k z)) grad.symm))

/-- Sum the three scalar identities before specializing the probe to a graph. -/
private theorem radialPairSum {n : ℕ} (T : H →L[ℝ] H) (f : Fin 3 → H) (v w : H)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume) (M : Fin 3 → Q →L[ℝ] H)
    (g : Fin 3 → Column n Q)
    (term : ∀ t, -inner ℝ (T (f t)) v = inner ℝ (M t (probe b (g t))) w) :
    -inner ℝ (T (∑ t, f t)) v =
      inner ℝ (probe b (∑ t, (M t).compLpL 2 (volume : Measure (Space n)) (g t))) w := by
  simp only [map_sum, sum_inner, ← Finset.sum_neg_distrib, ColumnTransport.probe_map]
  exact Finset.sum_congr rfl fun t _ => term t

attribute [local instance] GraphTransport.graphInner

/-- Use the value read of the witnesses from pairDriftRows. The columns
f t can be the X cuts of the measured slices at the single letters [t].
No weak derivative of the sum d is required. -/
theorem pairRadialProbe {n : ℕ} (I : Q →L[ℝ] H) (padY η : Cutoff 3)
    (flat : ∀ y ∈ tsupport (⇑η), padY y = 1) (ζ : ℝ) (j k : Fin 3)
    {φ : Space n → ℝ} (b : MemLp φ 2 volume)
    (a : Fin 3 → Column 3 H) (f : Fin 3 → Column n (Column 3 H))
    (g : Fin 3 → Column n (energyGraph 3 IdH))
    (read : ∀ t, (energyValue (n := 3) IdH).compLpL 2 (volume : Measure (Space n)) (g t) = f t)
    (same : ∀ t, cutColumn padY (a t) = cutColumn padY (probe b (f t)))
    {ψ : Phys → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (θ : Q) :
    let τ := yTestDerivative k (yTestDerivative j (⇑η * ψ))
    let st := yTestDerivative_smooth k (yTestDerivative_smooth j (η.contDiff.mul hs))
    let ct : HasCompactSupport τ :=
      ((show HasCompactSupport (⇑η * ψ) from hc.mul_left).fderiv_apply ℝ (yAxis j)).fderiv_apply ℝ (yAxis k)
    let d := pairDriftColumn ζ k g;
    -inner ℝ (cutColumn padY (∑ t, secondTagDriftMap ζ t [] (a t)))
      (energyValue I (yGraphTest I τ st ct θ)) =
      inner ℝ (probe b d) (energyGradient I j (cutEnergy I η (yGraphTest I ψ hs hc θ))) := by
  intro τ st ct d
  let p : PairTest η j k := ⟨ψ, hs, hc⟩
  let V := energyValue (n := 3) IdH
  let v := energyValue I (yGraphTest I τ st ct θ)
  let w := energyGradient I j (cutEnergy I η (yGraphTest I ψ hs hc θ))
  refine radialPairSum (n := n) (Q := energyGraph 3 IdH) (H := Column 3 H)
    (tagCutMap (H := H) padY) (fun t => secondTagDriftMap ζ t [] (a t)) v w b
    (fun t => m1DriftStep IdH ζ t k) g ?_
  intro t
  have value : probe (H := Column 3 H) b (f t) = V (probe b (g t)) :=
    (congrArg (probe (H := Column 3 H) b) (read t).symm).trans
      (ColumnTransport.probe_map (n := n) V b (g t))
  exact radialTerm I padY η flat ζ j k p θ t (a t) (probe b (g t))
    ((same t).trans (congrArg (cutColumn (H := H) padY) value))

end ThermalCrystals.Ground.ColdGain
