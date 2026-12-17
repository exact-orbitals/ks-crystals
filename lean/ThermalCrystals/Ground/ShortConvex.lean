import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Approximate minimum squared norms directly in the tail convex hulls.
Each approximant is a finite mean, so pointwise convex caps pass to it. -/
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
attribute [local instance] InnerProductSpace.complexToReal

theorem tail_means {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (x : ℕ → V) (B : ℝ) (bound : ∀ n, ‖x n‖ ≤ B) :
    ∃ v : V, ∃ y : ℕ → V, Tendsto y atTop (𝓝 v) ∧
      ∀ n, y n ∈ convexHull ℝ (x '' Ici n) := by
  let K := fun n => convexHull ℝ (x '' Ici n)
  have hx (n : ℕ) : x n ∈ K n := subset_convexHull ℝ (x '' Ici n) ⟨n,Set.self_mem_Ici,rfl⟩
  have nested {m n : ℕ} (h : m ≤ n) : K n ⊆ K m :=
    convexHull_mono (image_mono (Ici_subset_Ici.mpr h))
  let d := fun n => ⨅ z : K n, ‖(z : V)‖^2
  have lower (n : ℕ) {z : V} (hz : z ∈ K n) : d n ≤ ‖z‖^2 :=
    ciInf_le (f := fun w : K n => ‖(w : V)‖^2)
      ⟨0,forall_mem_range.mpr fun _ => sq_nonneg _⟩ ⟨z,hz⟩
  have cap : BddAbove (range d) :=
    ⟨B^2,forall_mem_range.mpr fun n => (lower n (hx n)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (bound n) 2)⟩
  let D := ⨆ n, d n
  have near (n : ℕ) : ∃ z : K n, ‖(z : V)‖^2 < D + 1/((n:ℝ)+1) := by
    letI : Nonempty (K n) := ⟨⟨x n,hx n⟩⟩
    exact exists_lt_of_ciInf_lt (f := fun z : K n => ‖(z : V)‖^2)
      (show d n < D + 1/((n:ℝ)+1) from
        lt_add_of_le_of_pos (le_ciSup cap n) Nat.one_div_pos_of_nat)
  let y := fun n => ((near n).choose : V)
  have hy (n : ℕ) : y n ∈ K n := (near n).choose.property
  have cy : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hδ : 0 < ε^2/8 := div_pos (pow_pos hε 2) (by norm_num)
    obtain ⟨N,hN⟩ := exists_lt_of_lt_ciSup (f := d) (sub_lt_self D hδ)
    change D - ε^2/8 < d N at hN
    obtain ⟨M,hM⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ))
    have small (n : ℕ) (hn : M ≤ n) : ‖y n‖^2 < D + ε^2/8 :=
      (near n).choose_spec.trans (add_lt_add_right (hM n hn) D)
    refine ⟨max N M,?_⟩
    intro i hi j hj
    obtain ⟨Ni,Mi⟩ := max_le_iff.mp hi
    obtain ⟨Nj,Mj⟩ := max_le_iff.mp hj
    have mid : (1/2:ℝ) • (y i + y j) ∈ K N := by
      rw [smul_add]
      exact convex_convexHull ℝ (x '' Ici N) (nested Ni (hy i)) (nested Nj (hy j))
        one_half_pos.le one_half_pos.le (add_halves 1)
    have hm := lower N mid
    rw [norm_smul,Real.norm_of_nonneg one_half_pos.le] at hm
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    linarith only [hm,hN,small i Mi,small j Mj,parallelogram_law_with_norm ℂ (y i) (y j)]
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete cy
  exact ⟨v,y,hv,hy⟩

end ThermalCrystals.Ground.JOrigin
