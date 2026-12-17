import ThermalCrystals.Ground.TheoremJLimitClosure
import ThermalCrystals.Ground.TheoremJRowSplitStatements

/-!
# Theorem J (R-inst): generic assembly of one limit instance

Generic steps of (R-inst), independent of the physical system.

* The source classes `TheoremJSourceClasses` are closed under sums (`TheoremJSourceClasses.add`),
  complex multiples (`.smul`) and almost-everywhere-free congruence on the ball (`.congr`); the
  zero source, a single class A, B or C term and the centred-gain scalar `a` itself (`.self`)
  belong to them.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-! ## 1. The limit equation -/

theorem measurable_pole' (k : ℕ) : Measurable (pole k) := by
  unfold pole
  exact measurable_norm.inv

/-! ## 2. Algebra of the source classes -/

namespace TheoremJSourceClasses

variable {L : ℝ}

/-- The zero source. -/
theorem zero : TheoremJSourceClasses d L (0 : Chart d → ℂ) := by
  refine ⟨⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, 0, 0, 0,
    ?_⟩⟩
  refine ⟨fun z _ => by simp, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩

/-- Sources agreeing on the chart ball have the same classes. -/
theorem congr {g g' : Chart d → ℂ} (h : TheoremJSourceClasses d L g)
    (he : ∀ z ∈ ball (0 : Chart d) L, g' z = g z) : TheoremJSourceClasses d L g' := by
  obtain ⟨nA, nB, nC, qA, cA, hA, qB, fB, fC, Cc, CB, CC, hs, h2⟩ := h.split
  exact ⟨⟨nA, nB, nC, qA, cA, hA, qB, fB, fC, Cc, CB, CC, fun z hz => (he z hz).trans (hs z hz),
    h2⟩⟩

/-- **Sums.** -/
theorem add {g g' : Chart d → ℂ} (h : TheoremJSourceClasses d L g)
    (h' : TheoremJSourceClasses d L g') : TheoremJSourceClasses d L (g + g') := by
  obtain ⟨nA, nB, nC, qA, cA, hA, qB, fB, fC, Cc, CB, CC, hs, hq, hc, hcl, hh, hg, hqB, hfB,
    hbB, hfC, hbC⟩ := h.split
  obtain ⟨nA', nB', nC', qA', cA', hA', qB', fB', fC', Cc', CB', CC', hs', hq', hc', hcl', hh',
    hg', hqB', hfB', hbB', hfC', hbC'⟩ := h'.split
  refine ⟨⟨nA + nA', nB + nB', nC + nC', Fin.append qA qA', Fin.append cA cA',
    Fin.append hA hA', Fin.append qB qB', Fin.append fB fB', Fin.append fC fC', max Cc Cc',
    max CB CB', max CC CC', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro z hz
    simp only [Pi.add_apply, hs z hz, hs' z hz, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right]
    ring
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hq, hq']
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · intro i y
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (hcl i y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · simp only [Fin.append_right]
      exact (hcl' i y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hh, hh']
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hg, hg']
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hqB, hqB']
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hfB, hfB']
  · intro i z hz
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      obtain ⟨b1, b2⟩ := hbB i z hz
      have hp : 0 ≤ ‖z.1‖ ^ qB i := Real.rpow_nonneg (norm_nonneg _) _
      have hs : 0 ≤ ‖z.2‖ ^ (1/2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      exact ⟨b1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp),
        b2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) hs)⟩
    · simp only [Fin.append_right]
      obtain ⟨b1, b2⟩ := hbB' i z hz
      have hp : 0 ≤ ‖z.1‖ ^ qB' i := Real.rpow_nonneg (norm_nonneg _) _
      have hs : 0 ≤ ‖z.2‖ ^ (1/2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      exact ⟨b1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp),
        b2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hp) hs)⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hfC, hfC']
  · intro i z hz
    have hp : 0 ≤ ‖z.2‖ * ‖z.1‖ ^ (3/2 : ℝ) :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (hbC i z hz).trans (by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    · simp only [Fin.append_right]
      exact (hbC' i z hz).trans (by
        rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

/-- **Complex multiples.** -/
theorem smul {g : Chart d → ℂ} (h : TheoremJSourceClasses d L g) (w : ℂ) :
    TheoremJSourceClasses d L (fun z => w * g z) := by
  obtain ⟨nA, nB, nC, qA, cA, hA, qB, fB, fC, Cc, CB, CC, hs, hq, hc, hcl, hh, hg, hqB, hfB,
    hbB, hfC, hbC⟩ := h.split
  refine ⟨⟨nA, nB, nC, qA, fun i y => w * cA i y, hA, qB, fun i z => w * fB i z,
    fun i z => w * fC i z, ‖w‖ * Cc, ‖w‖ * CB, ‖w‖ * CC, ?_, hq, fun i => continuous_const.mul (hc i),
    ?_, hh, hg, hqB, fun i => continuousOn_const.mul (hfB i), ?_,
    fun i => continuousOn_const.mul (hfC i), ?_⟩⟩
  · intro z hz
    rw [hs z hz, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro i y
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcl i y) (norm_nonneg _)
  · intro i z hz
    obtain ⟨b1, b2⟩ := hbB i z hz
    refine ⟨?_, ?_⟩
    · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left b1 (norm_nonneg _)
    · rw [← mul_sub, norm_mul, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← mul_assoc]; exact b2
  · intro i z hz
    rw [norm_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← mul_assoc]; exact hbC i z hz

theorem neg {g : Chart d → ℂ} (h : TheoremJSourceClasses d L g) :
    TheoremJSourceClasses d L (-g) :=
  (h.smul (-1)).congr fun z _ => by simp

/-- **One class A term** `r^q c(y) h(X, y)`. -/
theorem classA {q : ℝ} (hq : 0 ≤ q) {c : Phys → ℂ} {Cc : ℝ} (hc : Continuous c)
    (hcl : ∀ y : Phys, ‖c y - c 0‖ ≤ Cc * ‖y‖) {h : Chart d → ℂ} (hh : ContinuousOn h (ball 0 L))
    (hg : CentredGain h) :
    TheoremJSourceClasses d L (fun z => ((‖z.1‖ ^ q : ℝ) : ℂ) * c z.2 * h z) := by
  refine ⟨⟨1, 0, 0, fun _ => q, fun _ => c, fun _ => h, Fin.elim0, Fin.elim0, Fin.elim0, Cc, 0, 0,
    ?_⟩⟩
  refine ⟨fun z _ => by simp, fun _ => hq, fun _ => hc, fun _ => hcl, fun _ => hh, fun _ => hg,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- **The scalar itself**: a continuous scalar with the centred gain is a class A source
(`q = 0`, `c = 1`). -/
theorem self {h : Chart d → ℂ} (hh : ContinuousOn h (ball 0 L)) (hg : CentredGain h) :
    TheoremJSourceClasses d L h :=
  (classA (q := 0) le_rfl (c := fun _ => 1) (Cc := 0) continuous_const (fun y => by simp) hh
    hg).congr fun z _ => by simp

/-- **One class B term.** -/
theorem classB {q : ℝ} (hq : 2 ≤ q) {f : Chart d → ℂ} {CB : ℝ} (hf : ContinuousOn f (ball 0 L))
    (hb : ∀ z ∈ ball (0 : Chart d) L, ‖f z‖ ≤ CB * ‖z.1‖ ^ q ∧
      ‖f z - f (z.1, 0)‖ ≤ CB * ‖z.1‖ ^ q * ‖z.2‖ ^ (1/2 : ℝ)) :
    TheoremJSourceClasses d L f := by
  refine ⟨⟨0, 1, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => q, fun _ => f, Fin.elim0, 0, CB, 0,
    ?_⟩⟩
  refine ⟨fun z _ => by simp, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun _ => hq, fun _ => hf, fun _ => hb, fun i => i.elim0,
    fun i => i.elim0⟩

/-- **One class C term.** -/
theorem classC {f : Chart d → ℂ} {CC : ℝ} (hf : ContinuousOn f (ball 0 L))
    (hb : ∀ z ∈ ball (0 : Chart d) L, ‖f z‖ ≤ CC * ‖z.2‖ * ‖z.1‖ ^ (3/2 : ℝ)) :
    TheoremJSourceClasses d L f := by
  refine ⟨⟨0, 0, 1, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ => f, 0, 0, CC,
    ?_⟩⟩
  refine ⟨fun z _ => by simp, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ => hf, fun _ => hb⟩

end TheoremJSourceClasses

end ThermalCrystals.Ground
