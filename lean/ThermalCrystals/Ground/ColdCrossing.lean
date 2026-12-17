import ThermalCrystals.Ground.ColdSignedGain
import ThermalCrystals.Ground.LiftPuncturedTests
import ThermalCrystals.Ground.LiftSignedTensor

/-! # Cross X = 0 before taking any difference quotients

Only the scalar test and its first derivatives occur in the equation.
In dimension greater than two they can be approximated together by
tests supported away from zero. The two terms on the right keep one
copy of the gate. No derivative of the ordinary source is taken.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground.ColdGain
open LiftRegularity

variable {n : ℕ} {F H : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem testLimit {φ : Space n → ℝ} {s : ℕ → Space n → ℝ}
    (m : MemLp φ 2 volume) (ms : ∀ k, MemLp (s k) 2 volume)
    (lim : Tendsto (fun k => jetColumn (s k)) atTop (𝓝 (jetColumn φ)))
    (u : Column n H) (v : H) :
    Tendsto (fun k => inner ℝ (∫ x, s k x • u x) v) atTop
      (𝓝 (inner ℝ (∫ x, φ x • u x) v)) := by
  let B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).lpPairing
    (volume : Measure (Space n)) 2 2
  have read (f : Space n → ℝ) (h : MemLp f 2 volume) :
      B.flip u (jetColumn f) = ∫ x, f x • u x := by
    rw [show jetColumn f = h.toLp f by simp [jetColumn, h]]
    exact probe_apply h u
  rw [← read φ m]
  have conv := ((B.flip u).continuous.tendsto _).comp lim
  exact Filter.Tendsto.inner (𝕜 := ℝ) (conv.congr (fun k => read _ (ms k))) tendsto_const_nhds

variable {I : F →L[ℝ] H} {Ω : Set (Space n)} {w : energyGraph n I}
    {G : Column n H} {S : Column n F}

/-- A punctured tensor identity extends through the origin with both
gate powers and the sign of the flux unchanged. -/
theorem unpuncture (hn : 2 < n) (A : F →L[ℝ] F)
    (off : M1ReceiverXTensor I A (Ω \ {0}) w G S) :
    M1ReceiverXTensor I A Ω w G S := by
  intro φ hs hc inside z v
  obtain ⟨s, support, _, lim, dlim⟩ := punctured_test_approximation hn φ hs hc
  have m : MemLp φ 2 volume := hs.continuous.memLp_of_hasCompactSupport hc
  have ms (k) : MemLp (⇑(s k)) 2 volume :=
    (s k).continuous.memLp_of_hasCompactSupport (s k).hasCompactSupport
  have md {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) (a : Space n) :
      MemLp (fun x => fderiv ℝ f x a) 2 volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (cf.fderiv_apply ℝ _)
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  have kin := tendsto_finsetSum Finset.univ fun i _ =>
    testLimit (md hs hc (e i)) (fun k => md (s k).contDiff (s k).hasCompactSupport (e i))
      (dlim (e i)) (energyGradient I i w) (I v)
  have lhs := (testLimit m ms lim (energyTransverse I w) v).add (kin.const_mul (1/2 : ℝ))
  have rhs := (testLimit m ms lim G (I (A z))).add (testLimit m ms lim S (A z))
  refine tendsto_nhds_unique_of_eventuallyEq lhs rhs (Eventually.of_forall fun k => ?_)
  have sub : tsupport (⇑(s k)) ⊆ Ω \ {0} := by
    intro x hx
    refine ⟨inside ((support k).1 hx), ?_⟩
    intro h
    have eq : x = 0 := h
    subst x
    exact (support k).2 hx
  exact off (s k) (s k).contDiff (s k).hasCompactSupport sub z

end ThermalCrystals.Ground.ColdGain
