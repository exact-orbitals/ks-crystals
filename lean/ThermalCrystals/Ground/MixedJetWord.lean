import ThermalCrystals.Ground.SobolevTraceMixed

/-! # Bound an ordered derivative by the mixed Sobolev norm -/

noncomputable section
open MeasureTheory

namespace ThermalCrystals.Ground

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

private theorem mixed_level_word_le {n m : ℕ} {K : Type*} [NormedAddCommGroup K]
    (U : List (Fin n) → List (Fin m) → Euc n × Euc m → K) :
    ∀ (w x : List (Fin n)) (v y : List (Fin m)),
      (∫ z, ‖U (w ++ x) (v ++ y) z‖ ^ 2) ≤ mixedJetIntegral U w.length v.length x y := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro x v
    induction v using List.reverseRecOn with
    | nil => intro y; simp only [List.nil_append, List.length_nil, mixedJetIntegral, le_refl]
    | append_singleton v j ih =>
      intro y
      simp only [List.nil_append, List.length_nil, List.length_append, List.length_singleton,
        List.append_assoc, List.singleton_append, mixedJetIntegral]
      exact (ih (j :: y)).trans (Finset.single_le_sum
        (f := fun k => mixedJetIntegral U 0 v.length x (k :: y))
        (fun k _ => mixedJetIntegral_nonneg U 0 v.length x (k :: y)) (Finset.mem_univ j))
  | append_singleton w i ih =>
    intro x v y
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append,
      mixedJetIntegral]
    exact (ih (i :: x) v y).trans (Finset.single_le_sum
      (f := fun j => mixedJetIntegral U w.length v.length (j :: x) y)
      (fun j _ => mixedJetIntegral_nonneg U w.length v.length (j :: x) y) (Finset.mem_univ i))

/-- Every individual ordered derivative is paid by the full mixed squared
norm of a rectangle containing it. -/
theorem mixedJetWord_normSq_le {n m a b : ℕ} {K : Type*} [NormedAddCommGroup K]
    (J : List (Fin n) → List (Fin m) → Euc n × Euc m → K)
    (w : List (Fin n)) (v : List (Fin m)) (hw : w.length ≤ a) (hv : v.length ≤ b) :
    (∫ z, ‖J w v z‖ ^ 2) ≤ mixedJetNormSq J a b := by
  have h : (∫ z, ‖J w v z‖ ^ 2) ≤ mixedJetIntegral J w.length v.length [] [] := by
    simpa only [List.append_nil] using mixed_level_word_le J w [] v []
  exact h.trans (mixedJetIntegral_le_mixedJetNormSq J hw hv)

end ThermalCrystals.Ground
