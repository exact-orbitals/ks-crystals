import ThermalCrystals.ContinuumTargetBrouwer.Ball
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-! The finite-dimensional fixed-point step and compactness passage used in
the direct continuum inverse. The cutoff acts on the homotopy parameter,
so the a priori estimate is needed only on genuine homotopy solutions. -/

open Filter Topology Set
noncomputable section
namespace ThermalCrystals.ContinuumTarget

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Finite-dimensional Brouwer on a closed ball, stated on its ambient space. -/
def BallFixedPoint (V : Type*) [NormedAddCommGroup V] : Prop :=
  ∀ (f : V → V) (r : ℝ), 0 ≤ r → Continuous f →
    (∀ z, ‖z‖ ≤ r → ‖f z‖ ≤ r) → ∃ z, ‖z‖ ≤ r ∧ f z = z

/-- A compact-image map has a fixed point from the finite-dimensional ball
theorem and convergent contractive finite sections. Contractivity allows the
Fourier cutoff to vary along the convergent subsequence. -/
theorem fixedPoint_of_finite_sections (F : X → X) (hF : Continuous F)
    (K : Set X) (hK : IsCompact K) (hFK : ∀ x, F x ∈ K)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (P : ∀ n, X →L[ℝ] V n) (hP : ∀ n, ‖P n‖ ≤ 1)
    (hlim : ∀ y ∈ K, Tendsto (fun n => ((P n y : V n) : X)) atTop (𝓝 y))
    (brouwer : ∀ n, BallFixedPoint (V n)) :
    ∃ y, F y = y := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have Bnonneg := (norm_nonneg (F 0)).trans (hB _ (hFK 0))
  have step (n : ℕ) : ∃ z : V n, P n (F z) = z := by
    obtain ⟨z, _, hz⟩ := brouwer n (fun z : V n => P n (F z)) B Bnonneg
      ((P n).continuous.comp (hF.comp continuous_subtype_val)) (fun z _ =>
        (by simpa using (P n).le_of_opNorm_le (hP n) (F z) : ‖P n (F z)‖ ≤ ‖F z‖).trans
          (hB _ (hFK z)))
    exact ⟨z, hz⟩
  choose z hz using step
  let u (n : ℕ) : X := z n
  obtain ⟨y, hyK, j, hj, hy⟩ := hK.tendsto_subseq (fun n => hFK (u n))
  have hy' : Tendsto (fun n => F (u (j n))) atTop (𝓝 y) := hy
  have hPy := (hlim y hyK).comp hj.tendsto_atTop
  have hu : Tendsto (fun n => u (j n)) atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n =>
      calc
        dist (u (j n)) y = dist ((P (j n) (F (u (j n))) : V (j n)) : X) y := by rw [hz]
        _ ≤ dist ((P (j n) (F (u (j n))) : V (j n)) : X) (P (j n) y) +
              dist ((P (j n) y : V (j n)) : X) y := dist_triangle _ _ _
        _ ≤ dist (F (u (j n))) y + dist ((P (j n) y : V (j n)) : X) y := by
          apply add_le_add_left
          change dist (P (j n) (F (u (j n)))) (P (j n) y) ≤ _
          rw [dist_eq_norm, dist_eq_norm, ← map_sub]
          simpa using (P (j n)).le_of_opNorm_le (hP (j n)) (F (u (j n)) - y))
    simpa using (tendsto_iff_dist_tendsto_zero.mp hy').add (tendsto_iff_dist_tendsto_zero.mp hPy)
  exact ⟨y, tendsto_nhds_unique (hF.continuousAt.tendsto.comp hu) hy'⟩

/-- Solve the last map of a joined homotopy. At the outer boundary the
parameter is zero. On any exact fixed point the a priori bound makes it one. -/
theorem endpoint_of_bounded_homotopy (H : ℝ × X → X) (hH : Continuous H)
    (hstart : ∀ x, H (0, x) = 0) (R : ℝ)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, H (t, x) = x → ‖x‖ ≤ R)
    (K : Set X) (hK : IsCompact K) (hzero : (0:X) ∈ K)
    (hHK : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ R + 1 → H (t,x) ∈ K)
    (V : ℕ → Submodule ℝ X) [∀ n, FiniteDimensional ℝ (V n)]
    (P : ∀ n, X →L[ℝ] V n) (hP : ∀ n, ‖P n‖ ≤ 1)
    (hlim : ∀ y ∈ K, Tendsto (fun n => ((P n y : V n) : X)) atTop (𝓝 y))
    (brouwer : ∀ n, BallFixedPoint (V n)) :
    ∃ x, H (1, x) = x := by
  let t (x : X) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))
  have ht : Continuous t := continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have htI (x) : t x ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let F (x : X) := H (t x, x)
  have hF : Continuous F := hH.comp (ht.prodMk continuous_id)
  have hFK (x : X) : F x ∈ K := by
    by_cases hx : ‖x‖ ≤ R + 1
    · exact hHK _ (htI x) _ hx
    · have ht0 : t x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      simpa [F, ht0, hstart] using hzero
  obtain ⟨x, hx⟩ := fixedPoint_of_finite_sections F hF K hK hFK V P hP hlim brouwer
  have hRx := hbound _ (htI x) x hx
  have ht1 : t x = 1 := by simp [t, min_eq_left (show 1 ≤ R + 1 - ‖x‖ by linarith)]
  exact ⟨x, by simpa [F, ht1] using hx⟩

/-- On real Hilbert space compactness itself supplies the finite sections.
Take spans of finite nets of the compact range and project orthogonally.
This version needs only Brouwer on finite-dimensional subspaces. -/
theorem hilbert_homotopy_endpoint {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (H : ℝ × Y → Y) (hH : Continuous H) (hstart : ∀ x, H (0, x) = 0) (R : ℝ)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, H (t, x) = x → ‖x‖ ≤ R)
    (K : Set Y) (hK : IsCompact K) (hzero : (0:Y) ∈ K)
    (hHK : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖x‖ ≤ R + 1 → H (t,x) ∈ K) :
    ∃ x, H (1, x) = x := by
  have net (n : ℕ) := Metric.totallyBounded_iff.mp hK.totallyBounded
    (1 / ((n : ℝ) + 1)) (by positivity)
  choose centers finite cover using net
  let V (n : ℕ) := Submodule.span ℝ (centers n)
  let (n : ℕ) : FiniteDimensional ℝ (V n) := FiniteDimensional.span_of_finite ℝ (finite n)
  have brouwer (n : ℕ) : BallFixedPoint (V n) := by
    intro f r hr hf hmaps
    simpa only [mem_closedBall_zero_iff] using
      Brouwer.exists_fixedPoint_closedBall (c := (0 : V n)) hr
        (fun z hz => mem_closedBall_zero_iff.mpr (hmaps z (mem_closedBall_zero_iff.mp hz)))
        hf.continuousOn
  apply endpoint_of_bounded_homotopy H hH hstart R hbound K hK hzero hHK V
    (fun n => (V n).orthogonalProjectionOnto) (fun n => (V n).orthogonalProjectionOnto_norm_le)
    _ brouwer
  intro y hy
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  obtain ⟨z, hz⟩ := mem_iUnion.mp (cover n hy)
  obtain ⟨hzn, hzy⟩ := mem_iUnion.mp hz
  change dist ((V n).starProjection y) y ≤ _
  rw [dist_comm, (V n).dist_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (Submodule.subset_span hzn : z ∈ V n)).trans hzy.le

end ThermalCrystals.ContinuumTarget
