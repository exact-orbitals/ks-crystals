import ThermalCrystals.Ground.G1RungTwoSlicedAssemblyStatements
import ThermalCrystals.Ground.TwoHoleShellRatesDyadicAssembly
import ThermalCrystals.Ground.TwoHoleShellRatesChartCutoff
import ThermalCrystals.Ground.MixedJetSlice

/-! # Use the same finite Cartesian readout for both weak directions -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology ENNReal

universe u

namespace ThermalCrystals.Ground

open private splits splits_length term from ThermalCrystals.Ground.HilbertSobolevCutoff

private theorem g1_list_measurable {A B I : Type*} [MeasurableSpace A]
    [NormedAddCommGroup B] (l : List I) (f : I → A → B)
    (h : ∀ a ∈ l, StronglyMeasurable (f a)) :
    StronglyMeasurable (fun x => (l.map fun a => f a x).sum) := by
  induction l with
  | nil => simpa using (stronglyMeasurable_const : StronglyMeasurable (fun _ : A => (0 : B)))
  | cons a l ih =>
      simpa only [List.map_cons, List.sum_cons] using
        (h a (.head _)).fun_add (ih (fun b hb => h b (.tail _ hb)))

private theorem g1_euler_symbol_measurable {n p : ℕ} (A : DyadicAssembly.Symbol n p) :
    Measurable A.val := by
  classical
  let S : Set (DyadicAssembly.Space n) := {0}ᶜ
  have hm : Measurable (S.piecewise A.val (fun _ => A.val 0)) :=
    A.smooth.continuousOn.measurable_piecewise continuousOn_const
      (measurableSet_singleton 0).compl
  have he : S.piecewise A.val (fun _ => A.val 0) = A.val := by
    funext x
    by_cases hx : x = 0
    · subst x
      simp [S]
    · simp [S, hx]
  exact he ▸ hm

private theorem g1_slicedJet_measurable {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (k : ℕ) (R : ℝ) {χ : PartialWaveSpace k → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (U : ℕ → List (Fin 3) → ℝ → Phys → K)
    (hM : ∀ j ≤ k+1, ∀ v : List (Fin 3), v.length ≤ 2 →
      StronglyMeasurable (fun z : ℝ × Phys => U j v z.1 z.2))
    (w : List (Fin (2 * k + 3))) (v : List (Fin 3)) (hw : w.length ≤ k+1) (hv : v.length ≤ 2) :
    StronglyMeasurable (g1RungTwoSlicedJet k R χ U w v) := by
  classical
  unfold g1RungTwoSlicedJet chartCutoffJet
  apply g1_list_measurable (splits w)
  intro a ha
  have ha₂ : a.2.length ≤ k+1 := by have := splits_length ha; omega
  have hm : StronglyMeasurable (fun z : PartialWaveSpace k × Phys =>
      DyadicAssembly.jet (fun j s => U j v s z.2) (2*k+3) a.2 z.1) := by
    let C (L : List (DyadicAssembly.Term (2*k+3) a.2.length)) :=
      fun z : PartialWaveSpace k × Phys => DyadicAssembly.termSum (fun j s => U j v s z.2) L z.1
    change StronglyMeasurable (C (DyadicAssembly.terms (2*k+3) a.2))
    have hmTerm (t : DyadicAssembly.Term (2*k+3) a.2.length) :
        StronglyMeasurable (fun z : PartialWaveSpace k × Phys =>
          t.factor.val z.1 • U t.order v (Real.log ‖z.1‖) z.2) :=
      ((g1_euler_symbol_measurable t.factor).comp measurable_fst).stronglyMeasurable.smul
        ((hM t.order (t.bounded.trans ha₂) v hv).comp_measurable
          ((Real.measurable_log.comp measurable_fst.norm).prodMk measurable_snd))
    generalize DyadicAssembly.terms (2*k+3) a.2 = L
    induction L with
    | nil => simpa [C, DyadicAssembly.termSum] using
        (stronglyMeasurable_const : StronglyMeasurable (fun _ : PartialWaveSpace k × Phys => (0 : K)))
    | cons t L ih =>
        simpa [C, DyadicAssembly.termSum, DyadicAssembly.Term.val] using (hmTerm t).fun_add ih
  have hm' : StronglyMeasurable (fun z : PartialWaveSpace k × Phys => (ball (0 : PartialWaveSpace k) R).indicator
      (DyadicAssembly.jet (fun j s => U j v s z.2) (2*k+3) a.2) z.1) := by
    let s : Set (PartialWaveSpace k × Phys) := Prod.fst ⁻¹' ball (0 : PartialWaveSpace k) R
    have hs : MeasurableSet s := measurable_fst measurableSet_ball
    have hEq : s.indicator (fun z : PartialWaveSpace k × Phys =>
        DyadicAssembly.jet (fun j s => U j v s z.2) (2*k+3) a.2 z.1) =
        (fun z : PartialWaveSpace k × Phys => (ball (0 : PartialWaveSpace k) R).indicator
          (DyadicAssembly.jet (fun j s => U j v s z.2) (2*k+3) a.2) z.1) := by
      funext z
      by_cases hz : z.1 ∈ ball (0 : PartialWaveSpace k) R
      · have hzs : z ∈ s := hz
        simp only [indicator_of_mem hzs, indicator_of_mem hz]
      · have hzs : z ∉ s := hz
        simp only [indicator_of_notMem hzs, indicator_of_notMem hz]
    exact hEq ▸ hm.indicator hs
  exact (((hardyCartesianDerivative_smooth hχ a.1).continuous.comp continuous_fst).stronglyMeasurable).smul hm'

private def g1SlotSum {n : ℕ} (A : List (Fin n) → ℝ) :
    ℕ → ℕ → List (Fin n) → ℝ
  | 0, 0, w => A w
  | 0, l+1, w => ∑ _ : Fin 3, g1SlotSum A 0 l w
  | i+1, l, w => ∑ j, g1SlotSum A i l (j :: w)

private theorem g1SlotSum_nonneg {n : ℕ} {A : List (Fin n) → ℝ}
    (hA : ∀ w, 0 ≤ A w) : ∀ i l w, 0 ≤ g1SlotSum A i l w
  | 0, 0, w => by
      rw [g1SlotSum]
      exact hA w
  | 0, l+1, w => by
      rw [g1SlotSum]
      exact Finset.sum_nonneg fun _ _ => g1SlotSum_nonneg hA 0 l w
  | i+1, l, w => by
      rw [g1SlotSum]
      exact Finset.sum_nonneg fun j _ => g1SlotSum_nonneg hA i l (j :: w)

private theorem g1_mixedSlotIntegral_le {n p : ℕ} {K : Type u}
    [NormedAddCommGroup K] (A : List (Fin n) → ℝ)
    (J : List (Fin n) → List (Fin 3) → DyadicAssembly.Space n × Phys → K)
    (F : ℝ) (hJ : ∀ w v, w.length ≤ p → v.length ≤ 2 → mixedJetIntegral J 0 0 w v ≤ A w * F) :
    ∀ i l w v, i + w.length ≤ p → l + v.length ≤ 2 →
      mixedJetIntegral J i l w v ≤ g1SlotSum A i l w * F
  | 0, 0, w, v, hw, hv => by
      rw [g1SlotSum]
      exact hJ w v (by simpa using hw) (by simpa using hv)
  | 0, l+1, w, v, hw, hv => by
      rw [mixedJetIntegral, g1SlotSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => g1_mixedSlotIntegral_le A J F hJ 0 l w (j :: v) hw
        (by simp only [List.length_cons]; omega)
  | i+1, l, w, v, hw, hv => by
      rw [mixedJetIntegral, g1SlotSum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => g1_mixedSlotIntegral_le A J F hJ i l (j :: w) v
        (by simp only [List.length_cons]; omega) hv

end ThermalCrystals.Ground
