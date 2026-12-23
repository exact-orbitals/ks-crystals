module

public import ThermalCrystals.Ground.MonomialProjection
public import ThermalCrystals.Ground.RetainedMaskedColumn
public import ThermalCrystals.Ground.RetainedPairIncrement
public import ThermalCrystals.Ground.FirstTagSourceSphere

/-! # The first-tag source as a finite sum of modes

The increment `B(x, y)` of the potential in the first tag is expanded in `x` up to the order
`q + 4`. Each term is a monomial in `x`, times a coefficient that depends on `y`, times a test
vector of the chart: for the pair interaction the coefficient is a Taylor coefficient of the Green
function and the test is unchanged, for the spectators the coefficient is `1` and the test is
multiplied by a derivative of the tag potential. After the projection on degree `d ≤ q` each term
is a combination of the modes of degree at most `q + 2`; what is left is `O(r ^ 5)` in all large
cells at once (`firstTag_expansion`).
-/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ComplexConjugate
namespace ThermalCrystals.Ground.RetainedSequence
open Interacting Transport GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} {U : RetainedSequence M c}

/-- A term of the expansion in the first tag: of the pair interaction (`true`) or of the potential
of the spectators (`false`), with the directions of its derivative. -/
abbrev Word (U : RetainedSequence M c) := Bool × Σ k : Fin (U.q + 4), Fin (k + 1) → Fin 3

/-- The order of a term in `x`. -/
def Word.order (w : U.Word) : ℕ := w.2.1 + 1

/-- The directions of the derivative. -/
def Word.directions (w : U.Word) : Fin w.order → Fin 3 := w.2.2

/-- The test vector of a term. -/
def Word.test (w : U.Word) (τ : TestIndex) : TestIndex :=
  if w.1 then τ else ((false, ⟨w.order, w.directions⟩) :: τ.1, τ.2)

/-- The limit of the coefficient of a term. -/
def Word.limit (w : U.Word) (y : Phys) : ℝ := if w.1 then U.pairLimit w.directions y else 1

namespace RetainedChart

variable (P : U.RetainedChart)

/-- The coefficient of a term in the cell `n`. -/
def wordCoeff (n : ℕ) (w : U.Word) (y : Phys) : ℝ :=
  if w.1 then pairCoeff (P.greenLift n) U.separation y w.order w.directions else 1

theorem wordCoeff_tendsto (w : U.Word) {y : Phys} (hy : ‖y‖ < ‖U.separation‖ / 2) :
    Tendsto (fun n => P.wordCoeff n w y) atTop (𝓝 (w.limit y)) := by
  obtain ⟨b, w⟩ := w
  cases b
  · exact tendsto_const_nhds
  · exact P.pairCoeff_tendsto (Nat.succ_ne_zero _) _ hy

theorem wordCoeff_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (w : U.Word) (y : Phys),
    ‖y‖ < ‖U.separation‖ / 2 → |P.wordCoeff n w y| ≤ C := by
  choose C hC bound using fun k : Fin (U.q + 4) => P.pairCoeff_bounded (Nat.succ_ne_zero k)
  refine ⟨1 + ∑ k, C k, add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hC k), ?_⟩
  filter_upwards [eventually_all.mpr bound] with n hn w y hy
  obtain ⟨b, k, ι⟩ := w
  have sum := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hC k
  cases b
  · change |(1 : ℝ)| ≤ _
    rw [abs_one]
    linarith
  · have single := Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ k)
    exact (hn k ι y hy).trans (by linarith)

private theorem split_words {f : U.Word → ℂ} : ∑ w, f w =
    ∑ k ∈ Finset.range (U.q + 4), ∑ ι : Fin (k + 1) → Fin 3,
      ((if h : k < U.q + 4 then f (true, ⟨⟨k, h⟩, ι⟩) else 0) +
        if h : k < U.q + 4 then f (false, ⟨⟨k, h⟩, ι⟩) else 0) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sigma, Fintype.sum_sigma,
    ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun k => ∑ ι : Fin (k + 1) → Fin 3,
      ((if h : k < U.q + 4 then f (true, ⟨⟨k, h⟩, ι⟩) else 0) +
        if h : k < U.q + 4 then f (false, ⟨⟨k, h⟩, ι⟩) else 0))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [k.isLt, dite_true]

/-- The expansion of the increment in the first tag, on the tests of the chart. -/
theorem multiplier_expansion : ∃ L > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (τ : TestIndex)
    (x y : Phys), x ≠ 0 → ‖x‖ < L → ‖y‖ < L → ∀ v : U.Column (P.index n),
      ‖inner ℂ (P.testColumn n τ) ((U.seq.ensemble (P.index n)).twoHoleBMultiplier
          (U.two (P.index n)) (P.green n) c U.nucleus P.width x y v) -
        ∑ w : U.Word, (((Nat.factorial w.order : ℝ)⁻¹ * (∏ t, x (w.directions t)) *
          P.wordCoeff n w y : ℝ) : ℂ) * inner ℂ (P.testColumn n (w.test τ)) v‖ ≤
        C * ‖x‖ ^ (U.q + 5) * (‖P.testColumn n τ‖ * ‖v‖) := by
  obtain ⟨L, hL, N, geo⟩ := twoHole_lift_geometry Λ U.ne_centre P.r_pos P.width_pos
  obtain ⟨C, hC, taylor⟩ := P.pairDifference_taylor (U.q + 4)
  have size := U.seq.size_tendsto.comp P.index_mono.tendsto_atTop
  have sep : 0 < ‖U.separation‖ / 4 := by
    have := norm_pos_iff.mpr U.separation_ne_zero
    positivity
  refine ⟨min L (‖U.separation‖ / 4), lt_min hL sep, C + P.C, add_nonneg hC P.C_nonneg, ?_⟩
  filter_upwards [size.eventually (eventually_ge_atTop N), taylor] with n hn ht τ x y x0 hx hy v
  have info := geo (U.seq.size (P.index n)) (U.seq.size_pos _) hn L le_rfl
  obtain ⟨inside, _, proj, _⟩ := info.2.1 x y x0 (hx.trans_le (min_le_left _ _))
    (hy.trans_le (min_le_left _ _))
  have fit := proj.trans (div_le_div_of_nonneg_right (half_le_self P.width_pos.le)
    (Nat.cast_nonneg _))
  have tag := P.firstTag_bound n τ x y (mem_ball_zero_iff.mpr inside) fit v
  dsimp only at tag
  have pair := ht x y (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _))
  let θ := P.testColumn n τ
  let S : ℝ := ∑ k ∈ Finset.range (U.q + 4), ∑ ι : Fin (k + 1) → Fin 3,
    ((Nat.factorial (k + 1) : ℝ)⁻¹ * ∏ i, x (ι i)) *
      pairCoeff (P.greenLift n) U.separation y (k + 1) ι
  have words : ∑ w : U.Word, (((Nat.factorial w.order : ℝ)⁻¹ * (∏ t, x (w.directions t)) *
        P.wordCoeff n w y : ℝ) : ℂ) * inner ℂ (P.testColumn n (w.test τ)) v =
      (S : ℂ) * inner ℂ θ v + inner ℂ (P.taylorTest n τ false (U.q + 4) x) v := by
    rw [split_words, taylorTest, sum_inner, Complex.ofReal_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [dite_eq_left (Finset.mem_range.mp hk), dite_eq_left (Finset.mem_range.mp hk),
      inner_smul_left, Complex.conj_ofReal]
    congr 1
    change ((_ * (1 : ℝ) : ℝ) : ℂ) * _ = _
    rw [mul_one]
    rfl
  have norm : ‖((P.pairDifference n x y - S : ℝ) : ℂ) * inner ℂ θ v‖ ≤
      C * ‖x‖ ^ (U.q + 5) * (‖θ‖ * ‖v‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul pair (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
  rw [words]
  have rearrange (A b s t e : ℂ) : A - (s * t + e) = (A - b * t - e) + (b - s) * t := by ring
  rw [rearrange _ (P.pairDifference n x y : ℂ), ← Complex.ofReal_sub]
  refine (norm_add_le _ _).trans ((add_le_add tag norm).trans (le_of_eq ?_))
  change P.C * ‖x‖ ^ (U.q + 5) * ‖θ‖ * ‖v‖ + C * ‖x‖ ^ (U.q + 5) * (‖θ‖ * ‖v‖) = _
  ring

end RetainedChart
end ThermalCrystals.Ground.RetainedSequence
