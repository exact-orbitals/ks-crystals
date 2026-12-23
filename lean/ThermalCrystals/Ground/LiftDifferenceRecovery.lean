module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Ultrafilter

/-! # Recovering a form vector from bounded approximants without a separability hypothesis -/

@[expose] public noncomputable section
open Filter Set Metric InnerProductSpace
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- A bounded family in the form Hilbert space has a common weak cluster point that
recovers the limit of every converging scalar continuous linear observation. -/
theorem bounded_tested_limit {α : Type*} {F : Filter α} [F.NeBot] (x : α → Q) (C : ℝ)
    (bound : ∀ᶠ a in F, ‖x a‖ ≤ C) :
    ∃ y : Q, ‖y‖ ≤ C ∧ ∀ (P : Q →L[ℝ] ℝ) (t : ℝ),
      Tendsto (fun a => P (x a)) F (𝓝 t) → P y = t := by
  let v (a : α) : WeakDual ℝ Q := StrongDual.toWeakDual (toDual ℝ Q (x a))
  have inside : ∀ᶠ a in F, v a ∈ WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ Q) C := by
    filter_upwards [bound] with a ha
    simpa [v,Metric.mem_closedBall,dist_zero_right] using ha
  obtain ⟨p,hp,cluster⟩ := (WeakDual.isCompact_closedBall (𝕜 := ℝ) (E := Q) 0 C).exists_mapClusterPt_of_frequently inside.frequently
  obtain ⟨U,le,limit⟩ := mapClusterPt_iff_ultrafilter.mp cluster
  let y := (toDual ℝ Q).symm (WeakDual.toStrongDual p)
  refine ⟨y,?_,fun P t ht => ?_⟩
  · simpa [y,Metric.mem_closedBall,dist_zero_right] using hp
  · let z := (toDual ℝ Q).symm P
    have eq (a : Q) : P a = inner ℝ a z := by
      rw [real_inner_comm, toDual_symm_apply]
    have h1 : Tendsto (fun a => v a z) U (𝓝 (p z)) :=
      ((WeakDual.eval_continuous z).tendsto p).comp limit
    have h2 : Tendsto (fun a => v a z) U (𝓝 t) := by
      change Tendsto (fun a => inner ℝ (x a) z) (U : Filter α) (𝓝 t)
      simpa only [eq] using ht.mono_left le
    have fin := tendsto_nhds_unique h1 h2
    rw [eq]
    exact (toDual_symm_apply (y := WeakDual.toStrongDual p) (x := z)).trans fin

omit [CompleteSpace K] in
/-- Every continuous image with a known weak limit agrees with the image of one form vector,
including its norm estimate. No compact embedding is required. -/
theorem bounded_form_lift {α : Type*} {F : Filter α} [F.NeBot] (x : α → Q) (C : ℝ)
    (bound : ∀ᶠ a in F, ‖x a‖ ≤ C) (ι : Q →L[ℝ] K) (w : K)
    (known : ∀ k, Tendsto (fun a => inner ℝ k (ι (x a))) F (𝓝 (inner ℝ k w))) :
    ∃ y : Q, ‖y‖ ≤ C ∧ ι y = w := by
  obtain ⟨y,hy,read⟩ := bounded_tested_limit x C bound
  refine ⟨y,hy,?_⟩
  apply ext_inner_left ℝ
  intro k
  exact read ((innerSL ℝ k).comp ι) _ (known k)

end ThermalCrystals.Ground.LiftRegularity
