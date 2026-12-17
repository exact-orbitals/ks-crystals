import ThermalCrystals.Ground.TwoHoleTailYWordStep
import ThermalCrystals.Ground.TwoHoleTailWordSource
import ThermalCrystals.Ground.TwoHoleTailYQuotientPair

/-!
# A constant added to the y-difference form is one more graph source (TL 2B physical)

The physical y-form is the y-quotient of the frozen chart form plus the constant drift form
`(c ζ) • driftForm`. Only the y-quotient part moves the mask exactly, so the constant is split off
the y-sources as one extra continuous source `Lc` on the energy graph, the extra source of
the extra source of `ConormalChartColumns.angular_energy_word_step`. On tests vanishing off the chart, `Lc` is the difference of the
two y-source graph sums.
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.ColumnEngine

local notation "μ" => (volume : Measure Phys)

/-- The constant chart form `B`: all jets of order `≥ 1` vanish and the zeroth is bounded by `‖B‖`. -/
def constChartForm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (U : Set Phys)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) : ConormalChartForm F U where
  val _ := B
  smooth _ _ := contDiffOn_const
  bound _ := by
    have hB : 0 ≤ ‖B‖ := norm_nonneg B
    refine ⟨‖B‖, hB, fun j _ x _ f h => ?_⟩
    change ‖iteratedFDeriv ℝ j (fun _ : Phys => B f h) x‖ ≤ ‖B‖ * ‖f‖ * ‖h‖
    have rest : ‖B f h‖ ≤ ‖B‖ * ‖f‖ * ‖h‖ :=
      ((B f).le_opNorm h).trans (mul_le_mul_of_nonneg_right (B.le_opNorm f) (norm_nonneg h))
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using rest
    | succ j =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity

namespace ConormalChartColumns

/-- **Term-level split of a constant off the y-sources.** Every y-source is a coefficient source:
the order-0 ones see `Gy + B` as `Gy` plus `B` (both paired integrably with the test), the higher
ones see neither the constant in `Gy + B` nor the constant form. -/
theorem ySources_term_addConstant {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} (ho : IsOpen U) (Gy : ConormalChartForm F U)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ) (word : List ConormalGenerator)
    (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hu : tsupport φ⊆U) (a : F) :
    ((ySources word).map (fun s => C.term (Gy.addConstant ho B) Z s φ a)).sum =
      ((ySources word).map (fun s => C.term Gy Z s φ a)).sum +
        ((ySources word).map (fun s => C.term (constChartForm U B) Z s φ a)).sum := by
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  obtain ⟨_, w, hk, _⟩ := ySources_shape word s hs
  rcases s with ⟨c, k, col⟩
  simp only at hk
  subst hk
  cases w with
  | nil =>
    have i1 := chartForm_test_integrable Gy ho.measurableSet φ hφ hc hu a (C.column col)
    have i2 := chartForm_test_integrable (constChartForm U B) ho.measurableSet φ hφ hc hu a (C.column col)
    have e : (∫ x : Phys, φ x • (Gy.addConstant ho B).val x a (C.column col x)) =
        (∫ x : Phys, φ x • Gy.val x a (C.column col x)) +
          ∫ x : Phys, φ x • (constChartForm U B).val x a (C.column col x) := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (.of_forall fun x => ?_)
      show φ x • (Gy.val x a (C.column col x) + B a (C.column col x)) =
        φ x • Gy.val x a (C.column col x) + φ x • B a (C.column col x)
      rw [smul_add]
    change c • (∫ x : Phys, φ x • (Gy.addConstant ho B).val x a (C.column col x)) =
      c • (∫ x : Phys, φ x • Gy.val x a (C.column col x)) +
        c • ∫ x : Phys, φ x • (constChartForm U B).val x a (C.column col x)
    rw [e, smul_add]
  | cons g v =>
    have e1 : C.term (Gy.addConstant ho B) Z ⟨c, .coefficient (g::v), col⟩ φ a =
        C.term Gy Z ⟨c, .coefficient (g::v), col⟩ φ a := by
      change c • (∫ x : Phys, φ x • conormalScalarWord (g::v)
        (fun y => Gy.val y a (C.column col x)+B a (C.column col x)) x)=_
      apply congrArg (c • ·) (integral_congr_ae _)
      exact .of_forall fun x => by dsimp only; rw [conormalScalarWord_nonempty_add_const]
    have e2 : C.term (constChartForm U B) Z ⟨c, .coefficient (g::v), col⟩ φ a = 0 := by
      change c • (∫ x : Phys, φ x • conormalScalarWord (g::v) (fun _ => B a (C.column col x)) x) = 0
      have z : ∀ x, conormalScalarWord (g::v) (fun _ : Phys => B a (C.column col x)) =
          fun _ => 0 := fun x => by
        have h := conormalScalarWord_nonempty_add_const g v (fun _ => (0:ℂ)) (B a (C.column col x))
        simp only [zero_add] at h
        rw [h, conormalScalarWord_zero_fun]
      simp only [z, smul_zero, integral_zero]
    show C.term (Gy.addConstant ho B) Z ⟨c, .coefficient (g::v), col⟩ φ a =
      C.term Gy Z ⟨c, .coefficient (g::v), col⟩ φ a + C.term (constChartForm U B) Z ⟨c, .coefficient (g::v), col⟩ φ a
    rw [e1, e2, add_zero]

/-- **The constant form on the energy graph.** At a graph point the y-sources of the constant form
are the order-0 pairings `∫ B (p.1 x) (u x)` with the root columns; the higher ones vanish. -/
theorem ySources_graphTerm_const {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N)
    (U : Set Phys) (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ) (word : List ConormalGenerator)
    (p : ProductChartGraph 3 F H) :
    ((ySources word).map (fun s => C.graphTerm (constChartForm U B) Z s p)).sum =
      ((ySources word).map (fun s => s.factor • (if sourceFormWord s = [] then
        ∫ x : Phys, B (p.1 x) (C.column s.column x) else 0))).sum := by
  refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
  obtain ⟨_, w, hk, _⟩ := ySources_shape word s hs
  rcases s with ⟨c, k, col⟩
  simp only at hk
  subst hk
  cases w with
  | nil =>
    change c • (∫ x : Phys, conormalScalarWord [] (fun _ => B (p.1 x) (C.column col x)) x) =
      c • (if ([] : List ConormalGenerator) = [] then ∫ x : Phys, B (p.1 x) (C.column col x) else 0)
    rw [if_pos rfl]
    rfl
  | cons g v =>
    change c • (∫ x : Phys, conormalScalarWord (g::v) (fun _ => B (p.1 x) (C.column col x)) x) =
      c • (if (g::v : List ConormalGenerator) = [] then ∫ x : Phys, B (p.1 x) (C.column col x) else 0)
    have z : ∀ x, conormalScalarWord (g::v) (fun _ : Phys => B (p.1 x) (C.column col x)) =
        fun _ => 0 := fun x => by
      have h := conormalScalarWord_nonempty_add_const g v (fun _ => (0:ℂ)) (B (p.1 x) (C.column col x))
      simp only [zero_add] at h
      rw [h, conormalScalarWord_zero_fun]
    rw [if_neg (List.cons_ne_nil g v)]
    simp only [z, integral_zero]

/-- **The constant part of the y-sources as one graph source.** For the y-difference form
`Gy + B`, the y-sources are those of `Gy` plus one continuous graph source `Lc`, whose value at a
graph point supported in the chart is the sum of the order-0 pairings of `B` with the root
columns. -/
theorem ySource_constant_graph {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {E : F →L[ℂ] H} {N : ℕ} (C : ConormalChartColumns E N)
    {U : Set Phys} {R : ℝ} (ho : IsOpen U) (ball : ∀ x∈U, ‖x‖≤R) (Gy : ConormalChartForm F U)
    (B : F →L⋆[ℂ] F →L[ℂ] ℂ) (Z : ℝ) (word : List ConormalGenerator) (legal : word.length<N) :
    ∃ Lc : ProductChartGraph 3 F H →L⋆[ℂ] ℂ,
      (∀ p : ProductChartGraph 3 F H, (∀ᵐ x ∂μ, x∉U → p.1 x=0) →
        Lc p = ((ySources word).map (fun s => s.factor • (if sourceFormWord s = [] then
          ∫ x : Phys, B (p.1 x) (C.column s.column x) else 0))).sum) ∧
      ∀ (φ : Phys → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ), tsupport φ⊆U → ∀ a : F,
        ((ySources word).map (fun s => C.term (Gy.addConstant ho B) Z s φ a)).sum =
          ((ySources word).map (fun s => C.term Gy Z s φ a)).sum + Lc (realChartTensor E hφ hc a) := by
  obtain ⟨Lc, g, t⟩ := ySource_graph C ho ball (constChartForm U B) Z word legal
  refine ⟨Lc, fun p hp => ?_, fun φ hφ hc hu a => ?_⟩
  · rw [g p hp, ySources_graphTerm_const]
  · rw [t φ hφ hc hu a]
    exact ySources_term_addConstant C ho Gy B Z word φ hφ hc hu a

end ConormalChartColumns

namespace ConormalChartColumns

end ConormalChartColumns

end ThermalCrystals.Ground.ColumnEngine
