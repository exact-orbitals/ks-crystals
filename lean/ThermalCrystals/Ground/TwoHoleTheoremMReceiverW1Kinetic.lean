import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Cut
import ThermalCrystals.Ground.TwoHoleTheoremMTopZeroG1Combine
import ThermalCrystals.Ground.LiftChartCommutator

/-! # Kinetic receiver graph for the differentiated radial drift -/

noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff

namespace ThermalCrystals.Ground.LiftRegularity
open private graphColumn graphColumn_test from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraph
open private probe_fiber from ThermalCrystals.Ground.LiftTransverseMask
open private swap_lp from ThermalCrystals.Ground.TwoHoleTheoremMTopZeroGraphSlices
open private mixedWeakY_swap from ThermalCrystals.Ground.TwoHoleLogShellTrace
open private gradient_rowsOf from ThermalCrystals.Ground.LiftChartEnergy
open private column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget

variable {n p : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local instance kineticGraphInner (I : H →L[ℝ] H) : InnerProductSpace ℝ (energyGraph 3 I) :=
  Submodule.innerProductSpace (energyGraph 3 I)

/-- A single ordered word in the kinetic rectangle. -/
theorem slicesBound {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 U) {C : ℝ} (cap : mixedJetNormSq U p 2 ≤ C^2)
    {w : List (Fin n)} {v : List (Fin 3)} (hw : w.length ≤ p) (hv : v.length ≤ 2) :
    ‖topZeroSlices (U w v)‖ ≤ |C| := by
  have m := jet.memLp w v hw hv
  apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg C)).mp
  rw [sq_abs, topZeroSlices, column_norm_sq (memLp_mixedSlice m), integral_norm_sq_mixedSlice m]
  exact (mixedJetWord_normSq_le U w v hw hv).trans cap

/-- Cut one measured Y word without rebuilding its kinetic graph. -/
theorem x_cut_rows (χ : Cutoff n)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 U) (v : List (Fin 3)) (hv : v.length ≤ 2)
    {C : ℝ} (cap : mixedJetNormSq U p 2 ≤ C^2) :
    TopZeroHasRows p (cutColumn χ (topZeroSlices (U [] v))) (fun b => topZeroCutCost χ b * |C|) := by
  refine topZero_cut_rows_budget χ (mixed_curry U jet v hv).1 (C := |C|) ?_
  exact fun _ hb => slicesBound jet cap hb hv

private theorem probe_x (χ : Cutoff n) {φ : Space n → ℝ}
    (hφ : Continuous φ) (cφ : HasCompactSupport φ) (u : Column n (Column 3 H)) :
    let b : MemLp φ 2 volume := hφ.memLp_of_hasCompactSupport cφ
    let c : MemLp (φ * ⇑χ) 2 volume :=
      (hφ.mul χ.continuous).memLp_of_hasCompactSupport cφ.mul_right
    probe b (cutColumn χ u) = probe c u := by
  intro b c
  rw [probe_apply, probe_apply]
  apply integral_congr_ae
  filter_upwards [cutColumn_ae χ u] with x hx
  rw [hx, smul_smul, Pi.mul_apply]

def m1KineticCost (χ : Cutoff n) (C : ℝ) (b : List (Fin n)) : ℝ :=
  1 * (topZeroCutCost χ b * |C|) +
    |(1 / 2 : ℝ)| * ∑ _ : Fin 3, Real.sqrt 2 * (topZeroCutCost χ b * |C|)

private theorem kinetic_rows_add {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {u : Column n K} {g : Fin 3 → Column n K} {c : List (Fin n) → ℝ}
    (h : TopZeroHasRows p u (fun b => 1 * c b))
    (hg : ∀ j, TopZeroHasRows p (g j) (fun b => Real.sqrt 2 * c b)) :
    TopZeroHasRows p (u + (1 / 2 : ℝ) • ∑ j, g j)
      (fun b => 1 * c b + |(1 / 2 : ℝ)| * ∑ _ : Fin 3, Real.sqrt 2 * c b) :=
  topZero_rows_add h (topZero_rows_smul (1 / 2) (topZero_rows_sum g _ hg))

set_option maxHeartbeats 950000 in
private theorem kinetic_rows (χ : Cutoff n) {C : ℝ} (u : Column n (Column 3 H))
    (g : Fin 3 → Column n (Column 3 H))
    (h : TopZeroHasRows p u (fun b => topZeroCutCost χ b * |C|))
    (hg : ∀ i, TopZeroHasRows p (g i) (fun b => topZeroCutCost χ b * |C|)) :
    TopZeroHasRows p (graphColumn (ContinuousLinearMap.id ℝ H) u g) (m1KineticCost χ C) := by
  let I := ContinuousLinearMap.id ℝ H
  let R : Column 3 H →L[ℝ] energyGraph 3 I := (energyTransverse (n := 3) I).adjoint
  let P (i : Fin 3) : Column 3 H →L[ℝ] energyGraph 3 I := (energyGradient (n := 3) I i).adjoint
  have tr : ‖R‖ ≤ 1 :=
    (LinearIsometryEquiv.norm_map _ _).le.trans (energyTransverse_norm_le (n := 3) I)
  have dx (i : Fin 3) : ‖P i‖ ≤ Real.sqrt 2 :=
    (LinearIsometryEquiv.norm_map _ _).le.trans (energyGradient_norm_le I i)
  have hr := topZero_rows_fiber R tr h
  have hp (i : Fin 3) := topZero_rows_fiber (P i) (dx i) (hg i)
  exact kinetic_rows_add hr hp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The input to one Hardy estimate is the kinetic first receiver derivative.
It uses only the two lower kinetic orders. The y cutoff is placed on the
test after the radial derivative is taken. -/
theorem m1_kinetic_drift_input (χ : Cutoff n) (t : Fin 3)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p 2 U) {C : ℝ} (cap : mixedJetNormSq U p 2 ≤ C^2) :
    let I := ContinuousLinearMap.id ℝ H
    ∃ u : Column n (energyGraph 3 I), TopZeroHasRows p u (m1KineticCost χ C) ∧
      (energyValue (n := 3) I).compLpL 2 (volume : Measure (Space n)) u = cutColumn χ (topZeroSlices (U [] [t])) ∧
      ∀ k : Fin 3, (energyGradient (n := 3) I k).compLpL 2 (volume : Measure (Space n)) u =
        cutColumn χ (topZeroSlices (U [] [k,t])) := by
  intro I
  let V := cutColumn χ (topZeroSlices (U [] [t]))
  let G := fun k => cutColumn χ (topZeroSlices (U [] [k,t]))
  let u := graphColumn I V G
  have val (x : Column 3 H) : I.compLpL 2 volume x = x := Lp.ext (I.coeFn_compLpL x)
  have test (φ : Space n → ℝ) (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) :
      let b : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport cφ
      HasHilbertWeakGradientN (n := 3) (H := H)
        (⇑(I.compLpL 2 (volume : Measure Phys) (probe (H := Column 3 H) b V)))
        (fun k => ⇑(probe (H := Column 3 H) b (G k))) := by
    intro b
    have w := topZero_outer_weakX (swap_lp (jet.memLp [] [t] (by simp) (by simp)))
      (fun k => swap_lp (jet.memLp [] [k,t] (by simp) (by simp)))
      (mixedWeakY_swap (jet.weakY [] [t] (by simp) (by simp)))
      (hφ.continuous.mul χ.continuous) cφ.mul_right
    simp only [val, V, G, probe_x χ hφ.continuous cφ]
    exact w
  refine ⟨u, kinetic_rows χ V G (x_cut_rows χ jet [t] (by simp) cap)
    (fun k => x_cut_rows χ jet [k,t] (by simp) cap), ?_, ?_⟩
  · apply topZero_probe_ext
    intro φ hφ cφ b
    rw [probe_fiber]
    exact (congrArg (energyValue (n := 3) I) (graphColumn_test I V G b (test φ hφ cφ))).trans
      (val (probe b V))
  · intro k
    apply topZero_probe_ext
    intro φ hφ cφ b
    rw [probe_fiber]
    exact (congrArg (energyGradient (n := 3) I k) (graphColumn_test I V G b (test φ hφ cφ))).trans
      (gradient_rowsOf (probe b V) (fun j => probe b (G j)) k)

end ThermalCrystals.Ground.LiftRegularity
