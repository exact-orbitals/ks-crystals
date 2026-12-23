module

public import ThermalCrystals.Ground.WeakExtraction
public import ThermalCrystals.Ground.ConormalWeak

/-! # Recovering the finite chart form domain from bounded difference quotients -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.ColumnRegularity

/-- At fixed volume an energy bound on difference quotients suffices to put
their distributional limit in the chart energy domain, even when the initial candidate
is known only in ambient L². The test family need only separate ambient vectors.
The energy norm of the realized derivative is no larger than the quotients' bound. -/
theorem energy_domain_of_weak_differences {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : V →L[ℂ] H) (q : ℕ → V) (v : H) (tests : Set H)
    (separates : ∀ a b : H, (∀ z ∈ tests, inner ℂ a z = inner ℂ b z) → a=b)
    {C : ℝ} (hb : ∀ n, ‖q n‖ ≤ C)
    (hw : ∀ z ∈ tests, Tendsto (fun n => inner ℂ (E (q n)) z) atTop (𝓝 (inner ℂ v z))) :
    ∃ d : V, E d = v ∧ ‖d‖ ≤ C := by
  obtain ⟨n,hn,d,hd⟩ := exists_common_weak_subseq (fun _ : Unit => q) (fun _ => C) (fun _ => hb)
  let a := d ()
  refine ⟨a,separates _ v (fun z hz => ?_),?_⟩
  · have h := hd () (E.adjoint z)
    simp only [ContinuousLinearMap.adjoint_inner_right] at h
    exact tendsto_nhds_unique h ((hw z hz).comp hn.tendsto_atTop)
  · have h : Tendsto (fun j => ‖inner ℂ (q (n j)) a‖) atTop (𝓝 ‖inner ℂ a a‖) :=
      (hd () a).norm
    have hbound (j : ℕ) : ‖inner ℂ (q (n j)) a‖ ≤ C*‖a‖ :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))
    have hy := le_of_tendsto h (.of_forall hbound)
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hy
    have hC := (norm_nonneg _).trans (hb 0)
    nlinarith [norm_nonneg a]

end ThermalCrystals.Ground.ColumnRegularity
