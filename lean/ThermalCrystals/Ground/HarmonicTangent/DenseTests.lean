import ThermalCrystals.Ground.HarmonicTangent.LocalBound
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
namespace ThermalCrystals.Ground.HarmonicTangent

open MeasureTheory Filter Topology Set
open scoped Laplacian ContDiff Convolution InnerProductSpace ENNReal

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

def testSet (N : ℕ) : Set (Lp ℂ 2 (volume : Measure Space)) :=
  {f | ∃ g : Space → ℂ, f =ᵐ[volume] g ∧ IsTest g ∧ tsupport g ⊆ Metric.closedBall 0 (N : ℝ)}

instance nonempty_testSet (N : ℕ) : Nonempty (testSet N) := by
  refine ⟨⟨0, 0, ?_, IsTest.zero, ?_⟩⟩
  · simpa using Lp.coeFn_zero ℂ 2 (volume : Measure Space)
  · simp

def testFamily (N n : ℕ) : Space → ℂ := Classical.choose (TopologicalSpace.denseSeq (testSet N) n).property

lemma testFamily_ae (N n : ℕ) :
    (TopologicalSpace.denseSeq (testSet N) n).1 =ᵐ[volume] testFamily N n :=
  (Classical.choose_spec (TopologicalSpace.denseSeq (testSet N) n).property).1

lemma testFamily_isTest (N n : ℕ) : IsTest (testFamily N n) :=
  (Classical.choose_spec (TopologicalSpace.denseSeq (testSet N) n).property).2.1

lemma testFamily_support (N n : ℕ) :
    tsupport (testFamily N n) ⊆ Metric.closedBall 0 (N : ℝ) :=
  (Classical.choose_spec (TopologicalSpace.denseSeq (testSet N) n).property).2.2

lemma testFamily_toLp (N n : ℕ) :
    (testFamily_isTest N n).memLp.toLp (testFamily N n) = (TopologicalSpace.denseSeq (testSet N) n).1 := by
  apply Lp.ext
  exact (testFamily_isTest N n).memLp.coeFn_toLp.trans (testFamily_ae N n).symm

lemma exists_testFamily_approx {φ : Space → ℂ} (hφ : IsTest φ) (N : ℕ)
    (hφs : tsupport φ ⊆ Metric.closedBall 0 (N : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (eLpNorm (φ - testFamily N n) 2 volume).toReal < ε := by
  let x : testSet N := ⟨hφ.memLp.toLp φ, φ, hφ.memLp.coeFn_toLp, hφ, hφs⟩
  have hd : DenseRange (fun n => TopologicalSpace.denseSeq (testSet N) n) := TopologicalSpace.denseRange_denseSeq _
  rw [Metric.denseRange_iff] at hd
  obtain ⟨n, hn⟩ := hd x ε hε
  refine ⟨n, ?_⟩
  have hdist : dist (hφ.memLp.toLp φ) ((testFamily_isTest N n).memLp.toLp (testFamily N n)) < ε := by
    rw [testFamily_toLp]
    exact hn
  rw [Lp.dist_def] at hdist
  have heq : (fun x => hφ.memLp.toLp φ x - (testFamily_isTest N n).memLp.toLp (testFamily N n) x) =ᵐ[volume]
      φ - testFamily N n := by
    filter_upwards [hφ.memLp.coeFn_toLp, (testFamily_isTest N n).memLp.coeFn_toLp] with x h₁ h₂
    simp only [Pi.sub_apply]
    rw [h₁, h₂]
  change (eLpNorm (fun x => hφ.memLp.toLp φ x -
    (testFamily_isTest N n).memLp.toLp (testFamily N n) x) 2 volume).toReal < ε at hdist
  rwa [eLpNorm_congr_ae heq] at hdist

end ThermalCrystals.Ground.HarmonicTangent
