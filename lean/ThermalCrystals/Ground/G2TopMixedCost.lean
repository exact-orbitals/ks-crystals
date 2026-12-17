import ThermalCrystals.Ground.G2TopMixedCutoff
import ThermalCrystals.Ground.G1MixedShellSuccessor

/-! # Cell-independent energy of the mixed chart cutoff -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground
open DyadicAssembly ColumnEngine
open private g1_l2_add_mass from ThermalCrystals.Ground.G1MixedShellSuccessor
open private G2Top.evaluate G2Top.mul_mem G2Top.TestOn G2Top.TestOn.dir
  from ThermalCrystals.Ground.G2TopMixedCutoff

namespace G2Top

variable {n : ℕ} {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K]
private abbrev D (n : ℕ) := Space n × Phys

private def Paid (f : D n → K) (B A : ℝ) :=
  MemLp f 2 volume ∧ (∫ z, ‖f z‖^2) ≤ B * A

private theorem Paid.plus {f g : D n → K} {B C A : ℝ} (hf : Paid f B A) (hg : Paid g C A) :
    Paid (fun z => f z + g z) (2*(B+C)) A := by
  refine ⟨hf.1.add hg.1, (g1_l2_add_mass hf.1 hg.1).trans ?_⟩
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hf.2 hg.2) (by norm_num)

private def wordCost (χ : D n → ℝ) : List (Fin n) → List (Fin 3) → ((D n → ℝ) → ℝ) → ℝ
  | [], [], B => B χ
  | [], j::v, B => wordCost χ [] v (fun d => 2*(B (dy j d)+B d))
  | i::w, v, B => wordCost χ w v (fun d => 2*(B (dx i d)+B d))

private theorem eval_cost {χ : D n → ℝ} (hχ : G2Top.TestOn univ χ) {A : ℝ} :
    ∀ (w : List (Fin n)) (v : List (Fin 3))
      (F : (D n → ℝ) → List (Fin n) → List (Fin 3) → D n → K) (B : (D n → ℝ) → ℝ),
      (∀ d, G2Top.TestOn univ d → ∀ u b, List.length u ≤ w.length → List.length b ≤ v.length →
        Paid (F d u b) (B d) A) →
      Paid (G2Top.evaluate χ w v F) (wordCost χ w v B) A
  | [], [], F, B, h => by
    rw [G2Top.evaluate,wordCost]
    exact h χ hχ [] [] le_rfl le_rfl
  | [], j::v, F, B, h => by
    rw [G2Top.evaluate,wordCost]
    apply eval_cost hχ [] v
    intro d hd u b hu hb
    exact (h (dy j d) (G2Top.TestOn.dir hd _) u b hu (hb.trans (Nat.le_succ _))).plus
      (h d hd u (j::b) hu (Nat.succ_le_succ hb))
  | i::w, v, F, B, h => by
    rw [G2Top.evaluate,wordCost]
    apply eval_cost hχ w v
    intro d hd u b hu hb
    exact (h (dx i d) (G2Top.TestOn.dir hd _) u b (hu.trans (Nat.le_succ _)) hb).plus
      (h d hd (i::u) b (Nat.succ_le_succ hu) hb)

private def total (L : List (Fin n) → List (Fin 3) → ℝ) :
    ℕ → ℕ → List (Fin n) → List (Fin 3) → ℝ
  | 0, 0, w, v => L w v
  | 0, l+1, w, v => ∑ j, total L 0 l w (j::v)
  | i+1, l, w, v => ∑ j, total L i l (j::w) v

private theorem total_le {p q : ℕ} (L : List (Fin n) → List (Fin 3) → ℝ)
    (J : List (Fin n) → List (Fin 3) → D n → K) (A : ℝ)
    (h : ∀ w v, List.length w ≤ p → List.length v ≤ q → (∫ z, ‖J w v z‖^2) ≤ L w v * A) :
    ∀ i l w v, i + List.length w ≤ p → l + List.length v ≤ q →
      mixedJetIntegral J i l w v ≤ total L i l w v * A
  | 0, 0, w, v, hw, hv => by
    rw [mixedJetIntegral,total]
    exact h w v (by simpa using hw) (by simpa using hv)
  | 0, l+1, w, v, hw, hv => by
    simp only [mixedJetIntegral,total,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => total_le L J A h 0 l w (j::v) hw
      (by simp only [List.length_cons]; omega)
  | i+1, l, w, v, hw, hv => by
    simp only [mixedJetIntegral,total,Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => total_le L J A h i l (j::w) v
      (by simp only [List.length_cons]; omega) hv

/-- The constant only sees the dimension, order and chart cutoff.
The input is one common squared cost per word, including the highest row. -/
theorem cutJet_cost (p q : ℕ) {χ : Space n × Phys → ℝ}
    (hd : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : Type u) [NormedAddCommGroup K] [NormedSpace ℝ K]
      (J : List (Fin n) → List (Fin 3) → Space n × Phys → K) (A : ℝ), 0 ≤ A →
      (∀ w v, List.length w ≤ p → List.length v ≤ q →
        MemLp (J w v) 2 volume ∧ (∫ z, ‖J w v z‖^2) ≤ A) →
      mixedJetNormSq (cutJet χ J) p q ≤ C * A := by
  classical
  have bound (d : D n → ℝ) : ∃ M : ℝ, G2Top.TestOn univ d → ∀ z, ‖d z‖ ≤ M := by
    by_cases h : G2Top.TestOn univ d
    · obtain ⟨M,hM⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
      exact ⟨M,fun _ => hM⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose M hM using bound
  let L := fun w v => wordCost χ w v (fun d => (M d)^2)
  let C := ∑ i ∈ Finset.range (p+1), ∑ l ∈ Finset.range (q+1), total L i l [] []
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro K _ _ J A hA hJ
  have cost (w : List (Fin n)) (v : List (Fin 3)) (hw : w.length ≤ p) (hv : v.length ≤ q) :
      Paid (cutJet χ J w v) (L w v) A := by
    unfold cutJet L
    apply eval_cost (show G2Top.TestOn univ χ from ⟨hd,hc,subset_univ _⟩)
    intro d ht u b hu hb
    obtain ⟨hm,hl⟩ := hJ u b (hu.trans hw) (hb.trans hv)
    have hm' := G2Top.mul_mem ht.1.continuous ht.2.1 hm
    refine ⟨hm',?_⟩
    calc
      _ ≤ ∫ z, (M d)^2 * ‖J u b z‖^2 := by
        apply integral_mono (hm'.integrable_norm_pow two_ne_zero)
          ((hm.integrable_norm_pow two_ne_zero).const_mul _)
        intro z
        change ‖d z • J u b z‖ ^ 2 ≤ (M d)^2 * ‖J u b z‖^2
        rw [norm_smul,mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hM d ht z) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 0 C) hA)
  unfold C mixedJetNormSq
  simp only [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl =>
    total_le (p := p) (q := q) L (cutJet χ J) A (fun w v hw hv => (cost w v hw hv).2)
      i l [] [] (by have := Finset.mem_range.mp hi; simp only [List.length_nil]; omega)
        (by have := Finset.mem_range.mp hl; simp only [List.length_nil]; omega)

end G2Top
end ThermalCrystals.Ground
