module

public import ThermalCrystals.Ground.CellChart
public import ThermalCrystals.Ground.RetainedVector

/-! # Existence of the two-tag chart

`exists_testedChart` chooses the scale of the masks, extracts a sequence of cells whose norming
vectors stay away from zero while the traces of low degree vanish, and puts the charts of these
cells together. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff InnerProductSpace

namespace ThermalCrystals.Ground.RetainedSequence
open Interacting Transport GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (U : RetainedSequence M c)

/-- **The charts of all large cells at a small scale**, with common bounds. -/
theorem exists_cellCharts :
    ∃ s₁ > (0 : ℝ), ∀ s, 0 < s → s ≤ s₁ → ∀ r₂ > (0 : ℝ), ∀ (b : Fin (2 * U.q + 1)), ∀ ε > (0 : ℝ),
      ∃ B : ChartBounds, (0 < B.r ∧ B.r ≤ r₂ ∧ 0 ≤ B.C ∧ 0 < B.width ∧ 0 < B.lowerBound ∧
        0 ≤ B.potential) ∧ ∃ L : ℕ, ∀ j, L ≤ U.seq.size j →
          ∀ (green : GreenLocalRepresentative (U.cell j) (U.seq.ensemble j).cell.green) (i : Fin 3),
          ε ≤ ‖(U.seq.ensemble j).twoHoleSmoothMask c U.nucleus (32 * s)
            ((U.seq.ensemble j).twoHoleNormingVector (U.two j) green c U.nucleus (centreCharge M c)
              (centreCharge M U.nucleus) s U.q b i)‖ →
          Nonempty (U.CellChart j green s b i B) := by
  obtain ⟨s₁, h₁, cells⟩ := exists_tag_cells M c U.p U.ne_centre.symm (U.q + 2) (U.q + 4)
  refine ⟨s₁, h₁, fun s hs hs₁ r₂ hr₂ b ε hε => ?_⟩
  obtain ⟨last, deep, shift, η, ρ, hη, r_obs, r, hr, le, C, hC, P, hP, ⟨L₁, cells⟩, mult⟩ :=
    cells s hs hs₁ r₂ hr₂
  obtain ⟨H, hH, L₂, hess⟩ := exists_pairHessian_bound Λ U.ne_centre.symm
  obtain ⟨K, hK, V, hV, test⟩ := exists_cell_test Λ U.q b hs hr hC hP hH hε
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨L₃, B, hB, mult⟩ := mult K
  choose avg average using fun d ψ => TagCell.exists_average_bound (d₀ := U.q + 2) M c U.nucleus d hs
    hr hC hP hK0 shift η hη r_obs deep ψ
  refine ⟨cellBounds s r C last shift ε K B V avg, ⟨hr, le, hC.trans (le_max_left _ _), ?_, ?_, ?_⟩,
    max L₁ (max L₂ L₃), fun j hj green i large => ?_⟩
  · exact div_pos (by positivity) (by positivity)
  · exact div_pos (by positivity) two_pos
  · exact mul_nonneg (mul_nonneg hC (sq_nonneg _)) (by positivity)
  · simp only [max_le_iff] at hj
    obtain ⟨T⟩ := cells _ hj.1 (U.seq.size_pos j) (U.seq.ensemble j) (U.two j) green
    refine U.exists_cellChart T hs hr hC deep hK0 hB
      (mult _ hj.2.2 (U.seq.size_pos j) (U.seq.ensemble j) green)
      (test T i (hess _ hj.2.1 (U.seq.size_pos j) (U.seq.ensemble j) green i) large) ?_
    intro d ψ hψ cψ supp
    obtain ⟨h₀, h⟩ := average d ψ hψ cψ supp
    exact ⟨h₀, h T⟩

/-- The charts of a sequence of cells, with common bounds, whose traces of low degree vanish. -/
def testedChart {s : ℝ} {b : Fin (2 * U.q + 1)} {i : Fin 3} {B : ChartBounds} (hr : 0 < B.r)
    (hC : 0 ≤ B.C) (hw : 0 < B.width) (low : 0 < B.lowerBound) (hW : 0 ≤ B.potential) (φ : ℕ → ℕ)
    (mono : StrictMono φ)
    (green : ∀ j, GreenLocalRepresentative (U.cell j) (U.seq.ensemble j).cell.green)
    (Q : ∀ n, U.CellChart (φ n) (green (φ n)) s b i B)
    (vanish : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ d ≤ U.q, ∀ a, ∀ y ∈ ball (0 : Phys) B.r,
      ‖mixedPointValue ((Q n).mode d a) 0 y‖ ≤ ε) : U.TestedChart where
  index := φ
  index_mono := mono
  green n := green (φ n)
  r := B.r
  r_pos := hr
  C := B.C
  C_nonneg := hC
  width := B.width
  width_pos := hw
  shift := B.shift
  space n := (Q n).space
  mask n := (Q n).mask
  mode n := (Q n).mode
  source n := (Q n).source
  form n := (Q n).form
  jets n := (Q n).jets
  axis_equation n := (Q n).axis_equation
  chart_equation n := (Q n).chart_equation
  high_degree n := (Q n).high_degree
  chartSet n := (Q n).chartSet
  chartSet_exterior n := (Q n).chartSet_exterior
  potential_contDiff n := (Q n).potential_contDiff
  potential_le n := (Q n).potential_le
  test n := (Q n).test
  test_bound τ := ⟨B.test τ, fun n => (Q n).test_bound τ⟩
  test_mem_chartSet n := (Q n).test_mem_chartSet
  test_mask n := (Q n).test_mask
  test_cons n := (Q n).test_cons
  test_image n := (Q n).test_image
  component := b
  direction := i
  lowerBound := B.lowerBound
  lowerBound_pos := low
  norming n := (Q n).norming
  test_potential := ⟨B.potential, hW, fun n => (Q n).test_potential⟩
  trace_tendsto d hd a := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [vanish (ε / 2) (by positivity)] with n hn y hy
    have h := hn d hd a y hy
    rw [Pi.zero_apply, dist_zero_left, norm_norm]
    exact h.trans_lt (by linarith)
  average_tendsto d hd a τ ψ hψ cψ supp := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have cont : Continuous fun e : ℝ =>
        B.test τ ^ 2 * (B.average d ψ * e + B.average d ψ * e ^ 2) := by fun_prop
    have lim := (cont.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (pow_pos hε 2))
    obtain ⟨e, small, he⟩ := ((lim.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    filter_upwards [vanish e he] with n hn
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le
      (((Q n).average_le d (by omega) a τ ψ hψ cψ supp e (hn d hd a)).trans_lt small)

/-- **The two-tag chart exists.** -/
theorem exists_testedChart : Nonempty U.TestedChart := by
  obtain ⟨s₁, h₁, charts⟩ := U.exists_cellCharts
  obtain ⟨s₂, h₂, extraction⟩ := U.retained_extraction
  have hs : 0 < min s₁ s₂ := lt_min h₁ h₂
  set s := min s₁ s₂
  choose green _ using fun j => (U.seq.ensemble j).exists_greenLocalRepresentative
  obtain ⟨ρ, hρ, b, i, ε, hε, φ, mono, large, small⟩ :=
    extraction s hs (min_le_right _ _) green
  have charge : M.charge U.p.1 = centreCharge M U.nucleus :=
    (centreCharge_eq_charge M (rfl : crystalNucleus M ⟨U.p.1, U.p.2⟩ = _)).symm
  rw [charge] at large small
  obtain ⟨B, ⟨hr, le, hC, hw, low, hW⟩, L, charts⟩ := charts s hs (min_le_left _ _) ρ hρ b ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((U.seq.size_tendsto.comp mono.tendsto_atTop).eventually_ge_atTop L)
  have shift : StrictMono fun n => φ (n + N) := mono.comp fun _ _ h => Nat.add_lt_add_right h N
  have Q := fun n => Classical.choice
    (charts (φ (n + N)) (hN _ (Nat.le_add_left _ _)) (green _) i (large (n + N)))
  refine ⟨U.testedChart hr hC hw low hW _ shift green Q fun δ hδ => ?_⟩
  set E := Real.exp (|centreCharge M U.nucleus| * B.r)
  have hE : 0 < E := Real.exp_pos _
  filter_upwards [(tendsto_add_atTop_nat N).eventually (small (δ / E) (by positivity))] with n hn
  intro d hd a y hy
  refine ((Q n).trace_le d (by omega) a y hy).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (hn d hd a y ((mem_ball_zero_iff.mp hy).trans_le le)).1 hE.le).trans_eq ?_
  exact mul_div_cancel₀ δ hE.ne'

end ThermalCrystals.Ground.RetainedSequence
