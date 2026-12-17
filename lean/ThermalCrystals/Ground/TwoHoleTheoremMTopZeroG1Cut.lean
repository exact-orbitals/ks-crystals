import ThermalCrystals.Ground.LiftBoxCut
import ThermalCrystals.Ground.MixedJetWord
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # Ordered X rows of an already gated source after both spatial cutoffs -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace BoundedContinuousFunction

namespace ThermalCrystals.Ground.LiftRegularity
open private splits splits_length term mul_memLp from ThermalCrystals.Ground.HilbertSobolevCutoff
open private bounded_sum column_norm_sq from ThermalCrystals.Ground.LiftPhysicalDriftBudget
open private jetColumn_gradient from ThermalCrystals.Ground.LiftPhysicalDriftSource

section
variable {n p q : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def cutWord (χ : Cutoff n) (w : List (Fin n)) : Cutoff n :=
  ⟨hardyCartesianDerivative χ w, hardyCartesianDerivative_smooth χ.contDiff w,
    hardyCartesianDerivative_compact χ.hasCompactSupport w, fun _ _ => trivial⟩

/-- Sum of the multiplier norms in the ordered Leibniz expansion.
Repeated letters retain their multiplicities. -/
def topZeroCutCost (χ : Cutoff n) (w : List (Fin n)) : ℝ :=
  ((splits w).map fun t => ‖(cutWord χ t.1 : Space n →ᵇ ℝ)‖).sum

/-- Localize a family of columns on the X chart. The bound uses the
given row cap only up to the specified order. -/
theorem topZero_cut_rows_budget (χ : Cutoff n)
    {J : List (Fin n) → Space n → H} (jet : IsHilbertSobolevJet p J)
    {C : ℝ} (cap : ∀ b : List (Fin n), b.length ≤ p → ‖jetColumn (J b)‖ ≤ C) :
    ∃ V : List (Fin n) → Column n H,
      V [] = cutColumn χ (jetColumn (J [])) ∧
      (∀ b, b.length < p → HasHilbertWeakGradientN (V b) (fun j => V (j :: b))) ∧
      ∀ b, b.length ≤ p → ‖V b‖ ≤ topZeroCutCost χ b * C := by
  let Q := chartCutoffJet χ J
  have cut : IsHilbertSobolevJet p Q := jet.chartCutoff χ.contDiff χ.hasCompactSupport
  refine ⟨fun b => jetColumn (Q b), ?_, fun b hb => jetColumn_gradient cut b hb, ?_⟩
  · apply Lp.ext
    filter_upwards [jetColumn_ae (cut.memLp [] (by simp)), cutColumn_ae χ (jetColumn (J [])),
      jetColumn_ae (jet.memLp [] (by simp))] with x hx cx jx
    exact hx.trans ((chartCutoffJet_nil χ J x).trans (cx.trans (congrArg (χ x • ·) jx)).symm)
  · intro b hb
    refine (bounded_sum (splits b) (term χ J)
      (fun t => ‖(cutWord χ t.1 : Space n →ᵇ ℝ)‖) C ?_).2
    intro t ht
    have len : t.2.length ≤ p := by have := splits_length ht; omega
    let A := cutWord χ t.1
    have m : MemLp (term χ J t) 2 volume :=
      mul_memLp A.continuous A.hasCompactSupport (jet.memLp t.2 len)
    have eq : jetColumn (term χ J t) = cutColumn A (jetColumn (J t.2)) := by
      apply Lp.ext
      filter_upwards [jetColumn_ae m, cutColumn_ae A (jetColumn (J t.2)),
        jetColumn_ae (jet.memLp t.2 len)] with x hx ax jx
      exact hx.trans (ax.trans (congrArg (A x • ·) jx)).symm
    refine ⟨m, ?_⟩
    rw [eq]
    exact (cutColumn_norm A _).trans (mul_le_mul_of_nonneg_left (cap _ len) (norm_nonneg _))

set_option maxHeartbeats 850000 in
/-- Read one receiver word of a physical mixed jet, then take the full
ordered derivatives of the spatially localized X row. The receiver
cut acts on the chosen row, so it costs only its own supremum. -/
theorem topZero_mixed_rows_budget (χ : Cutoff n) (η : Cutoff 3)
    {U : List (Fin n) → List (Fin 3) → Space n × Phys → H}
    (jet : IsMixedSobolevJet p q U) (v : List (Fin 3)) (hv : v.length ≤ q)
    {C : ℝ} (hC : 0 ≤ C) (cap : mixedJetNormSq U p q ≤ C^2) :
    let Y := tagCutMap (H := H) η
    ∃ V : List (Fin n) → Column n (Column 3 H),
      V [] = cutColumn χ (Y.compLpL 2 volume (topZeroSlices (U [] v))) ∧
      (∀ b, b.length < p → HasHilbertWeakGradientN (V b) (fun j => V (j :: b))) ∧
      ∀ b, b.length ≤ p → ‖V b‖ ≤ ‖(η : Phys →ᵇ ℝ)‖ * (topZeroCutCost χ b * C) := by
  intro Y
  have bd (b : List (Fin n)) (hb : b.length ≤ p) :
      ‖jetColumn (mixedSlice (U b v))‖ ≤ C := by
    have m := jet.memLp b v hb hv
    apply (sq_le_sq₀ (norm_nonneg _) hC).mp
    rw [column_norm_sq (memLp_mixedSlice m), integral_norm_sq_mixedSlice m]
    exact (mixedJetWord_normSq_le U b v hb hv).trans cap
  obtain ⟨V, bottom, weak, size⟩ := topZero_cut_rows_budget χ (mixed_curry U jet v hv).1 bd
  refine ⟨fun b => Y.compLpL 2 volume (V b), ?_, fun b hb =>
    weakGradient_fiber Y (V b) (fun j => V (j :: b)) (weak b hb), ?_⟩
  · change Y.compLpL 2 volume (V []) = _
    rw [bottom, cutColumn_compLp]
    rfl
  · intro b hb
    have hY : ‖Y‖ ≤ ‖(η : Phys →ᵇ ℝ)‖ := LinearMap.mkContinuous_norm_le
      _ (norm_nonneg _) (cutColumn_norm η)
    exact (Y.norm_compLp_le (V b)).trans
      (mul_le_mul hY (size b hb) (norm_nonneg _) (norm_nonneg _))

/-- The price of the two spatial cutoffs on an individual row. -/
def topZeroBoxCost (χ : Cutoff n) (η : Cutoff 3) (C : ℝ) (b : List (Fin n)) : ℝ :=
  ‖(η : Phys →ᵇ ℝ)‖ * (topZeroCutCost χ b * C)

end

end ThermalCrystals.Ground.LiftRegularity
