import ThermalCrystals.Ground.TwoHoleTheoremMReceiverJ0Drift
import ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1Pair

/-! # Critical drift read from the same χ and ω on every receiver word -/

noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped BoundedContinuousFunction
namespace ThermalCrystals.Ground.LiftRegularity
open private x_component from ThermalCrystals.Ground.TwoHoleTheoremMReceiverW1BaseSource
open private weak_on_open from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphLocal
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private sobolevMixedReflect sobolevMixedReflect_apply sobolevMixedReflect_measurePreserving from
  ThermalCrystals.Ground.SobolevTraceMixed

variable {n d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
local notation "N" => 2*d+3

private theorem local_component (hn : 2 < n) (κ : ℝ) (χ : Cutoff n)
    {u v : Column n H} {D E : Fin n → Column n H}
    (gu : HasHilbertWeakGradientN u (fun i => D i)) (gv : HasHilbertWeakGradientN v (fun i => E i))
    (e : cutColumn χ u = cutColumn χ v) (i : Fin n) :
    cutColumn χ (x_component hn κ i (D i)) = cutColumn χ (x_component hn κ i (E i)) := by
  let O := {x | χ x ≠ 0}
  have ho : IsOpen O := isOpen_ne_fun χ.continuous continuous_const
  have eq : ⇑u =ᵐ[volume.restrict O] ⇑v := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [cutColumn_ae χ u,cutColumn_ae χ v] with x a b h
    rw [e] at a
    exact smul_right_injective H (show χ x ≠ 0 from h) (a.symm.trans b)
  have grad := weak_on_open ho gu gv eq i
  let m := liftDriftComponent_memLp_top hn κ i
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H)
  apply Lp.ext
  filter_upwards [cutColumn_ae χ (x_component hn κ i (D i)),cutColumn_ae χ (x_component hn κ i (E i)),
    (ae_restrict_iff' ho.measurableSet).mp grad,L.coeFn_holder (r := 2) (m.toLp _) (D i),
    L.coeFn_holder (r := 2) (m.toLp _) (E i)] with x a b g p q
  refine a.trans (Eq.trans ?_ b.symm)
  by_cases hx : χ x = 0
  · rw [hx,zero_smul,zero_smul]
  · exact congrArg (χ x • ·) (p.trans ((congrArg (L (m.toLp _ x)) (g hx)).trans q.symm))

set_option maxHeartbeats 1350000 in
/-- The kinetic read is only required behind the two given cutoffs.
Evenness is used before χ, so χ need not be radial. The observation
K may be the actual 8δ contraction. -/
theorem m2_receiver_box_drift (hn : 2 < N) (κ : ℝ) (χ : Cutoff N) (ω : Cutoff 3)
    {X : List (Fin N) → List (Fin 3) → Space N × Phys → H}
    (jet : IsMixedSobolevJet (d+3) 2 X)
    {C : ℝ} (cap : mixedJetNormSq X (d+3) 2 ≤ C^2)
    (rad : ∃ t : ℝ × Phys → H, ∀ᵐ z ∂(volume : Measure (Space N × Phys)),
      X [] [] z = t (‖z.1‖,z.2))
    (y : List (Fin 3)) (hy : y.length ≤ 2)
    (K : Column 3 H →L[ℝ] Column 3 H) (nk : ‖K‖ ≤ 1)
    (v : Column N (Column 3 H)) (DX : Fin N → Column N (Column 3 H))
    (weak : HasHilbertWeakGradientN v (fun i => DX i))
    (hit : cutColumn χ v = K.compLpL 2 volume (m1_box χ ω (X [] y))) :
    let b := fun _ : List (Fin N) => ‖(ω : Phys →ᵇ ℝ)‖ * |C|
    TopZeroHasRows (d+2) (cutColumn χ ((κ^2/2) • v - ∑ i, x_component hn κ i (DX i)))
      (fun a => topZeroCutCost χ a * topZeroDriftBudget N (d+2) κ (topZeroWordSum (d+3) b)) := by
  intro b
  let Y := K.comp (tagCutMap ω)
  let U := fun a => topZeroSlices (X a y)
  let R := fun a => Y.compLpL 2 volume (U a)
  have jetU := (mixed_curry X jet y hy).1
  have price : ‖Y‖ ≤ ‖(ω : Phys →ᵇ ℝ)‖ := by
    have t : ‖tagCutMap (H := H) ω‖ ≤ ‖(ω : Phys →ᵇ ℝ)‖ :=
      LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (cutColumn_norm ω)
    exact (K.opNorm_comp_le (tagCutMap ω)).trans ((mul_le_of_le_one_left (norm_nonneg _) nk).trans t)
  have gr (a : List (Fin N)) (ha : a.length < d+3) :
      HasHilbertWeakGradientN (R a) (fun i => R (i::a)) :=
    weakGradient_fiber Y (U a) (fun i => U (i::a)) (jetColumn_gradient jetU a ha)
  have rows : TopZeroHasRows (d+3) (R []) b := by
    refine ⟨R,rfl,gr,?_⟩
    intro a ha
    have m := jet.memLp a y ha hy
    have pay : ‖jetColumn (mixedSlice (X a y))‖ ≤ |C| := by
      apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      rw [column_norm_sq (memLp_mixedSlice m),integral_norm_sq_mixedSlice m,sq_abs]
      exact (mixedJetWord_normSq_le X a y ha hy).trans cap
    exact (Y.norm_compLp_le (U a)).trans (mul_le_mul price pay (norm_nonneg _) (norm_nonneg _))
  have reflX : ∀ᵐ z ∂(volume : Measure (Space N × Phys)), X [] [] (-z.1,z.2) = X [] [] z := by
    obtain ⟨t,e⟩ := rad
    have h := (sobolevMixedReflect_measurePreserving (n := N) (m := 3)).quasiMeasurePreserving.ae e
    filter_upwards [e,h] with z hz hn'
    rw [sobolevMixedReflect_apply] at hn'
    rw [hn',hz,norm_neg]
  have read : ⇑(R []) =ᵐ[volume] fun x => Y (mixedSlice (X [] y) x) :=
    (Y.coeFn_compLpL (U [])).trans ((jetColumn_ae (jetU.memLp [] (by simp))).mono
      fun x e => congrArg Y e)
  have even : ∀ᵐ x ∂volume, R [] (-x) = R [] x := by
    have neg := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp read
    filter_upwards [read,neg,mixed_even_slices X jet reflX y hy] with x a c e
    exact c.trans ((congrArg Y e).trans a.symm)
  have eq : cutColumn χ v = cutColumn χ (R []) := by
    rw [hit,m1_box,cutColumn_compLp,fiber_comp] <;> rfl
  have same (i) := local_component hn κ χ weak (gr [] (by simp)) eq i
  have move : cutColumn χ ((κ^2/2) • v - ∑ i, x_component hn κ i (DX i)) =
      cutColumn χ ((κ^2/2) • R [] - ∑ i, x_component hn κ i (R [i])) := by
    change tagCutMap χ ((κ^2/2) • v - ∑ i, x_component hn κ i (DX i)) =
      tagCutMap χ ((κ^2/2) • R [] - ∑ i, x_component hn κ i (R [i]))
    refine ((tagCutMap χ).map_sub _ _).trans (Eq.trans ?_ ((tagCutMap χ).map_sub _ _).symm)
    refine congrArg₂ (· - ·) ?_ ?_
    · exact ((tagCutMap χ).map_smul _ _).trans
        ((congrArg ((κ^2/2) • ·) eq).trans ((tagCutMap χ).map_smul _ _).symm)
    · exact ((map_sum (tagCutMap χ) _ _).trans
        ((Finset.sum_congr rfl fun i _ => same i).trans (map_sum (tagCutMap χ) _ _).symm))
  rw [move]
  exact m2_receiver_ordered_drift hn κ χ (fun i => R [i]) rows (gr [] (by simp)) even

end ThermalCrystals.Ground.LiftRegularity
