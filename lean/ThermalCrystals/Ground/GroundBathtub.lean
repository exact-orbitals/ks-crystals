import ThermalCrystals.Uniqueness.SpectralEnergy
import ThermalCrystals.Uniqueness.Kernel
import ThermalCrystals.Uniqueness.Coercivity

/-!
# The fixed-filling ground comparison in one fibre

A zero-temperature
occupation fills every level below its chemical level, empties every level above it and
is free at equality. Against such a reference, a competitor with occupations in `[0, 2]`
has a nonnegative excess, written term by term on the squared-overlap kernel:
`P i j (ε i - μ) (a j - n i) ≥ 0`. If the excess vanishes, every overlap with a reference
level strictly below `μ` forces the competitor occupation `2`, and every overlap with a
level strictly above forces `0`.

`fibre_ground_gap` compares two ground occupations of two potentials in one fibre in both
directions. The two excesses are bounded by one quantity that depends only on the two
fibre densities, the two traces and the two levels. This is the zero-temperature form of
`Uniqueness.symmetric_gibbs_of_bounds`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace

noncomputable section
namespace ThermalCrystals.Ground

open Uniqueness

/-- The zero-temperature filling rule at level `μ`. -/
def GroundRule {ι : Type*} (ε : ι → ℝ) (μ : ℝ) (n : ι → ℝ) : Prop :=
  ∀ i, (ε i < μ → n i = 2) ∧ (μ < ε i → n i = 0)

theorem ground_term_nonneg {ε μ a n : ℝ} (ha : a ∈ Icc (0 : ℝ) 2)
    (hn : (ε < μ → n = 2) ∧ (μ < ε → n = 0)) : 0 ≤ (ε - μ) * (a - n) := by
  rcases lt_trichotomy ε μ with h | h | h
  · rw [hn.1 h]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [ha.2])
  · rw [h, sub_self, zero_mul]
  · rw [hn.2 h]
    exact mul_nonneg (by linarith) (by linarith [ha.1])

theorem ground_term_forces {ε μ a n : ℝ}
    (hn : (ε < μ → n = 2) ∧ (μ < ε → n = 0)) (h : (ε - μ) * (a - n) = 0) :
    (ε < μ → a = 2) ∧ (μ < ε → a = 0) := by
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · rcases mul_eq_zero.mp h with h | h
    · linarith
    · rw [← hn.1 hl]; linarith
  · rcases mul_eq_zero.mp h with h | h
    · linarith
    · rw [← hn.2 hl]; linarith

/-- Countable bathtub principle on an overlap kernel with unit row sums. -/
theorem weighted_ground {ι η : Type*} (P : ι → η → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hrow : ∀ i, HasSum (P i) 1) (ε : ι → ℝ) (μ : ℝ) (n : ι → ℝ) (a : η → ℝ)
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 2) (hn : GroundRule ε μ n)
    (hf : Summable fun i => (ε i - μ) * n i)
    (hs : Summable fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * a p.2)) :
    Summable (fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1))) ∧
      (∀ p : ι × η, 0 ≤ P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1))) ∧
      (∑' i, (ε i - μ) * n i) +
        (∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1))) =
        ∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * a p.2) := by
  obtain ⟨hl, hleq⟩ := weighted_rows P hP hrow hf
  have he : (fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1))) =
      fun p => P p.1 p.2 * ((ε p.1 - μ) * a p.2) - P p.1 p.2 * ((ε p.1 - μ) * n p.1) := by
    funext p; ring
  refine ⟨he ▸ hs.sub hl, fun p => mul_nonneg (hP _ _) (ground_term_nonneg (ha _) (hn _)), ?_⟩
  rw [he, hs.tsum_sub hl, hleq]
  ring

/-- Vanishing excess forces the reference block structure on every overlap. -/
theorem weighted_ground_forces {ι η : Type*} (P : ι → η → ℝ) (ε : ι → ℝ) (μ : ℝ)
    (n : ι → ℝ) (a : η → ℝ) (hn : GroundRule ε μ n)
    (hs : Summable fun p : ι × η => P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1)))
    (h0 : ∀ p : ι × η, 0 ≤ P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1)))
    (hz : (∑' p : ι × η, P p.1 p.2 * ((ε p.1 - μ) * (a p.2 - n p.1))) = 0) :
    ∀ i j, P i j ≠ 0 → (ε i < μ → a j = 2) ∧ (μ < ε i → a j = 0) := by
  intro i j hP
  have hle := hs.le_tsum (i, j) (fun p _ => h0 p)
  rw [hz] at hle
  have hterm : P i j * ((ε i - μ) * (a j - n i)) = 0 := le_antisymm hle (h0 (i, j))
  exact ground_term_forces (hn i) ((mul_eq_zero.mp hterm).resolve_left hP)

/-- Eigenvalues of a form that is bounded below by `-C` are at least `-C`. -/
theorem eigen_lower {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ)
    {C : ℝ} (hb : ∀ f, FormDom v f → -C * (inner2 f f).re ≤ (form L v κ f f).re) (i : ℕ) :
    -C ≤ E.ε i := by
  have h := hb _ (E.eigen i).1
  rw [(E.eigen i).2 _ (E.eigen i).1, E.orthonormal i i, ite_eq_left rfl, mul_one] at h
  simpa using h

/-- The shifted ground energy is absolutely summable. -/
theorem ground_energy_summable {ε : ℕ → ℝ} {μ C : ℝ} {n : ℕ → ℝ}
    (hlow : ∀ i, -C ≤ ε i) (hn : GroundRule ε μ n) (hpos : ∀ i, 0 ≤ n i)
    (ht : Summable n) : Summable fun i => (ε i - μ) * n i := by
  refine Summable.of_norm_bounded (g := fun i => (|μ| + |C|) * n i) (ht.mul_left _) ?_
  intro i
  rcases le_or_gt (ε i) μ with h | h
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos i), abs_of_nonpos (by linarith)]
    apply mul_le_mul_of_nonneg_right _ (hpos i)
    have := hlow i
    linarith [le_abs_self μ, neg_abs_le C, le_abs_self C]
  · rw [(hn i).2 h]
    simp

/-- Real part of a form at a normalized eigenvector, written as its eigenvalue plus the
difference of two potential energies. -/
theorem form_cross_eigen {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (hv : AEStronglyMeasurable v μcell)
    (hw : AEStronglyMeasurable w μcell) {j : ℕ} (hEw : FormDom w (E.φ j)) :
    (form L w κ (E.φ j) (E.φ j)).re =
      E.ε j + ((∫ x, w x * ‖E.φ j x‖ ^ 2 ∂μcell) - ∫ x, v x * ‖E.φ j x‖ ^ 2 ∂μcell) := by
  have h1 := (form_self_re L w κ hw hEw).2
  have h2 := (form_self_re L v κ hv (E.eigen j).1).2
  have he := congrArg Complex.re ((E.eigen j).2 _ (E.eigen j).1)
  rw [E.orthonormal j j, ite_eq_left rfl, mul_one, Complex.ofReal_re] at he
  linarith

/-- One-directional fibre comparison: a ground reference `F` against an eigenbasis
competitor `E` with occupations `a`. -/
theorem fibre_ground_one {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) {μ μ' : ℝ} (a a' : ℕ → ℝ)
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 2) (hta : Summable a)
    (ha' : ∀ j, a' j ∈ Icc (0 : ℝ) 2) (hta' : Summable a')
    (hn : GroundRule E.ε μ a) (hn' : GroundRule F.ε μ' a')
    (hv : AEStronglyMeasurable v μcell) (hw : AEStronglyMeasurable w μcell)
    {Cv Cw : ℝ} (hbv : ∀ f, FormDom v f → -Cv * (inner2 f f).re ≤ (form L v κ f f).re)
    (hbw : ∀ f, FormDom w f → -Cw * (inner2 f f).re ≤ (form L w κ f f).re)
    (hEw : ∀ j, FormDom w (E.φ j))
    (hSEv : Summable fun j => a j * ∫ x, v x * ‖E.φ j x‖ ^ 2 ∂μcell)
    (hSEw : Summable fun j => a j * ∫ x, w x * ‖E.φ j x‖ ^ 2 ∂μcell) :
    Summable (fun p : ℕ × ℕ => overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
        ((F.ε p.1 - μ') * (a p.2 - a' p.1))) ∧
      (∀ p : ℕ × ℕ, 0 ≤ overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
        ((F.ε p.1 - μ') * (a p.2 - a' p.1))) ∧
      (∑' i, (F.ε i - μ') * a' i) +
        (∑' p : ℕ × ℕ, overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
          ((F.ε p.1 - μ') * (a p.2 - a' p.1))) ≤
        (∑' j, (E.ε j - μ) * a j) + μ * (∑' j, a j) +
          ((∑' j, a j * ∫ x, w x * ‖E.φ j x‖ ^ 2 ∂μcell) -
            ∑' j, a j * ∫ x, v x * ‖E.φ j x‖ ^ 2 ∂μcell) - μ' * (∑' j, a j) := by
  have hpos : ∀ j, 0 ≤ a j := fun j => (ha j).1
  have hpos' : ∀ j, 0 ≤ a' j := fun j => (ha' j).1
  have hfE := ground_energy_summable (eigen_lower E hbv) hn hpos hta
  have hfF := ground_energy_summable (eigen_lower F hbw) hn' hpos' hta'
  have hεa : Summable fun j => a j * E.ε j := by
    convert hfE.add (hta.mul_left μ) using 1
    funext j; ring
  have hform : ∀ j, a j * (form L w κ (E.φ j) (E.φ j)).re =
      a j * E.ε j + (a j * (∫ x, w x * ‖E.φ j x‖ ^ 2 ∂μcell) -
        a j * ∫ x, v x * ‖E.φ j x‖ ^ 2 ∂μcell) := by
    intro j
    rw [form_cross_eigen E hv hw (hEw j)]
    ring
  have hQ : Summable fun j => a j * (form L w κ (E.φ j) (E.φ j)).re := by
    simp only [hform]
    exact hεa.add (hSEw.sub hSEv)
  have hS := canonical_cross_energy_summable hw F E Cw μ' hbw hEw a hpos hta hQ
  have hle := canonical_cross_energy_le hw F E Cw μ' hbw hEw a hpos hta hQ
  obtain ⟨hs, h0, heq⟩ := weighted_ground (overlap (hilbertBasis F) (hilbertBasis E))
    (overlap_nonneg _ _) (overlap_row _ _) F.ε μ' a' a ha hn' hfF hS
  refine ⟨hs, h0, ?_⟩
  rw [heq]
  refine hle.trans (le_of_eq ?_)
  rw [tsum_congr hform, hεa.tsum_add (hSEw.sub hSEv), hSEw.tsum_sub hSEv]
  have h2 : (∑' j, a j * E.ε j) = (∑' j, (E.ε j - μ) * a j) + μ * ∑' j, a j := by
    rw [← tsum_mul_left, ← hfE.tsum_add (hta.mul_left μ)]
    exact tsum_congr fun j => by ring
  rw [h2]

/-- The two-sided fibre comparison of two ground occupations. Both excesses are
nonnegative term by term, and their sum is bounded by a density-defined quantity. -/
theorem fibre_ground_gap {L : Lattice} {v w : Cell → ℝ} {κ : Fin 3 → ℝ}
    (E : Eigenbasis L v κ) (F : Eigenbasis L w κ) {μ μ' : ℝ} (a a' : ℕ → ℝ)
    (ha : ∀ j, a j ∈ Icc (0 : ℝ) 2) (hta : Summable a)
    (ha' : ∀ j, a' j ∈ Icc (0 : ℝ) 2) (hta' : Summable a')
    (hn : GroundRule E.ε μ a) (hn' : GroundRule F.ε μ' a')
    (hv : AEStronglyMeasurable v μcell) (hw : AEStronglyMeasurable w μcell)
    {Cv Cw : ℝ} (hbv : ∀ f, FormDom v f → -Cv * (inner2 f f).re ≤ (form L v κ f f).re)
    (hbw : ∀ f, FormDom w f → -Cw * (inner2 f f).re ≤ (form L w κ f f).re)
    (hEw : ∀ j, FormDom w (E.φ j)) (hFv : ∀ i, FormDom v (F.φ i))
    (hSEv : Summable fun j => a j * ∫ x, v x * ‖E.φ j x‖ ^ 2 ∂μcell)
    (hSEw : Summable fun j => a j * ∫ x, w x * ‖E.φ j x‖ ^ 2 ∂μcell)
    (hSFv : Summable fun i => a' i * ∫ x, v x * ‖F.φ i x‖ ^ 2 ∂μcell)
    (hSFw : Summable fun i => a' i * ∫ x, w x * ‖F.φ i x‖ ^ 2 ∂μcell) :
    Summable (fun p : ℕ × ℕ => overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
        ((F.ε p.1 - μ') * (a p.2 - a' p.1))) ∧
      (∀ p : ℕ × ℕ, 0 ≤ overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
        ((F.ε p.1 - μ') * (a p.2 - a' p.1))) ∧
      Summable (fun p : ℕ × ℕ => overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
        ((E.ε p.1 - μ) * (a' p.2 - a p.1))) ∧
      (∀ p : ℕ × ℕ, 0 ≤ overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
        ((E.ε p.1 - μ) * (a' p.2 - a p.1))) ∧
      (∑' p : ℕ × ℕ, overlap (hilbertBasis F) (hilbertBasis E) p.1 p.2 *
          ((F.ε p.1 - μ') * (a p.2 - a' p.1))) +
        (∑' p : ℕ × ℕ, overlap (hilbertBasis E) (hilbertBasis F) p.1 p.2 *
          ((E.ε p.1 - μ) * (a' p.2 - a p.1))) ≤
        ((∑' j, a j * ∫ x, w x * ‖E.φ j x‖ ^ 2 ∂μcell) -
            ∑' j, a j * ∫ x, v x * ‖E.φ j x‖ ^ 2 ∂μcell) -
          ((∑' i, a' i * ∫ x, w x * ‖F.φ i x‖ ^ 2 ∂μcell) -
            ∑' i, a' i * ∫ x, v x * ‖F.φ i x‖ ^ 2 ∂μcell) +
          (μ' - μ) * ((∑' i, a' i) - ∑' j, a j) := by
  obtain ⟨s1, n1, h1⟩ := fibre_ground_one E F a a' ha hta ha' hta' hn hn' hv hw hbv hbw
    hEw hSEv hSEw
  obtain ⟨s2, n2, h2⟩ := fibre_ground_one F E a' a ha' hta' ha hta hn' hn hw hv hbw hbv
    hFv hSFw hSFv
  exact ⟨s1, n1, s2, n2, by linarith⟩

end ThermalCrystals.Ground
