import ThermalCrystals.Ground.WeakExtraction

/-! # One weak subsequence for scalar rows in different Hilbert spaces -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
namespace ThermalCrystals.Ground.MixedSobolev

/-- Dependent-space version of the common weak extraction, with the norm bound retained.
A countable index allows finitely many observables on countably many interior patches. -/
theorem common_weak_rows {ι : Type*} [Countable ι] (E : ι → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, TopologicalSpace.SeparableSpace (E i)]
    (x : (i : ι) → ℕ → E i) (C : ι → ℝ) (hx : ∀ i j, ‖x i j‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ∀ i, E i, ∀ i, ‖y i‖ ≤ C i ∧
      ∀ z, Tendsto (fun j => inner ℂ (x i (φ j)) z) atTop (𝓝 (inner ℂ (y i) z)) := by
  let K (i : ι) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℂ (E i)) (C i)
  have hK i : IsCompact (K i) := WeakDual.isCompact_closedBall (𝕜 := ℂ) (E := E i) 0 (C i)
  have (i : ι) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
  have (i : ι) : TopologicalSpace.MetrizableSpace (K i) :=
    WeakDual.metrizable_of_isCompact ℂ (E i) (K i) (hK i)
  let s (j : ℕ) (i : ι) : K i :=
    ⟨WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℂ (E i) (x i j)), by
      change WeakDual.toStrongDual (WeakDual.toStrongDual.symm
        (InnerProductSpace.toDual ℂ (E i) (x i j))) ∈ closedBall 0 (C i)
      rw [LinearEquiv.apply_symm_apply, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact hx i j⟩
  obtain ⟨p,φ,hφ,hl⟩ := CompactSpace.tendsto_subseq s
  let y (i : ι) := (InnerProductSpace.toDual ℂ (E i)).symm (WeakDual.toStrongDual (p i).val)
  refine ⟨φ,hφ,y,fun i => ⟨?_,?_⟩⟩
  · have hb : WeakDual.toStrongDual (p i).val ∈ closedBall 0 (C i) := (p i).property
    simpa only [y, LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp hb
  · intro z
    have h1 := ((WeakDual.eval_continuous z).tendsto _).comp
      ((continuous_subtype_val.tendsto (p i)).comp (((continuous_apply i).tendsto _).comp hl))
    have hy : inner ℂ (y i) z = (p i).val z := by
      rw [← InnerProductSpace.toDual_apply_apply]
      simp [y]
    rw [hy]
    exact h1

/-- Uniform convergence of weak scalar evaluations on any norm-compact set of test
vectors. This controls every compact subchart with the same extracted subsequence. -/
theorem uniform_inner_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : ℕ → E} {y : E} {C : ℝ} (hx : ∀ j, ‖x j‖ ≤ C) (hy : ‖y‖ ≤ C)
    (hw : ∀ z, Tendsto (fun j => inner ℂ z (x j)) atTop (𝓝 (inner ℂ z y)))
    {S : Set E} (hS : IsCompact S) :
    TendstoUniformlyOn (fun j z => inner ℂ z (x j)) (fun z => inner ℂ z y) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC := (norm_nonneg y).trans hy
  let δ := ε / (4 * (C+1))
  have hd : 0<δ := div_pos hε (by positivity)
  obtain ⟨T,_,hT,hcover⟩ := hS.finite_cover_balls hd
  have small := (eventually_all_finite hT).2 (fun z _ => Metric.tendsto_nhds.mp (hw z) (ε/2) (by positivity))
  filter_upwards [small] with j hj
  intro z hz
  obtain ⟨a,ha,hza⟩ := mem_iUnion₂.mp (hcover hz)
  have hclose : ‖z-a‖ < δ := by simpa [mem_ball,dist_eq_norm] using hza
  have diff (v : E) (hv : ‖v‖≤C) : dist (inner ℂ z v) (inner ℂ a v) ≤ δ*C := by
    rw [dist_eq_norm,←inner_sub_left]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hclose.le hv (norm_nonneg _) hd.le)
  have hj' := hj a ha
  calc dist (inner ℂ z y) (inner ℂ z (x j))
      ≤ dist (inner ℂ z y) (inner ℂ a y) + dist (inner ℂ a y) (inner ℂ a (x j)) +
          dist (inner ℂ a (x j)) (inner ℂ z (x j)) := by
            have h₁ := dist_triangle (inner ℂ z y) (inner ℂ a y) (inner ℂ z (x j))
            have h₂ := dist_triangle (inner ℂ a y) (inner ℂ a (x j)) (inner ℂ z (x j))
            linarith
    _ < δ*C + ε/2 + δ*C := by
      rw [dist_comm (inner ℂ a (x j)) (inner ℂ z (x j)), dist_comm (inner ℂ a y) (inner ℂ a (x j))]
      linarith [diff y hy,diff (x j) (hx j)]
    _ ≤ ε := by
      have hden : 4*(C+1) ≠ 0 := by positivity
      have hkey : δ*(4*(C+1))=ε := div_mul_cancel₀ ε hden
      nlinarith

end ThermalCrystals.Ground.MixedSobolev
