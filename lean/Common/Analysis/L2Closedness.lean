import Common.Analysis.ProbeFree

/-! # Shared analysis lemmas: L2Closedness

Declarations used by more than one library. Their names keep the namespace in which
they were first stated. -/

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped ContDiff InnerProductSpace
noncomputable section
namespace CoulombSystems.L2Closedness
open RealAnalysis.C2WeakGradient

/-- Weak gradients are closed under simultaneous L² convergence of functions and gradients. -/
theorem weakGradient_closed (F : ℕ → Lp ℝ 2 vol3) (G : ℕ → Lp R3 2 vol3)
    (f : Lp ℝ 2 vol3) (g : Lp R3 2 vol3)
    (hF : Tendsto F atTop (𝓝 f)) (hG : Tendsto G atTop (𝓝 g))
    (hw : ∀ n, HasWeakGradient (F n) (G n)) : HasWeakGradient f g := by
  intro φ hφ hcs v
  let a : R3 → ℝ := fun x => fderiv ℝ φ x v
  have ha : MemLp a 2 vol3 :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hφ.continuous_fderiv (by simp))).memLp_of_hasCompactSupport (hcs.fderiv_apply ℝ v)
  let b : R3 → R3 := fun x => φ x • v
  have hb : MemLp b 2 vol3 :=
    (hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hcs.smul_right
  let A := ha.toLp a
  let B := hb.toLp b
  have hl (z : Lp ℝ 2 vol3) : inner ℝ z A = ∫ x, z x * fderiv ℝ φ x v := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    change inner ℝ (z x) ((ha.toLp a) x) = _
    rw [hx]
    change a x * z x = z x * a x
    ring
  have hr (z : Lp R3 2 vol3) : inner ℝ z B = ∫ x, ⟪z x, v⟫_ℝ * φ x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb.coeFn_toLp] with x hx
    change inner ℝ (z x) ((hb.toLp b) x) = _
    rw [hx]
    change inner ℝ (z x) (φ x • v) = _
    rw [real_inner_smul_right]
    ring
  have hn : ∀ n, inner ℝ (F n) A = -inner ℝ (G n) B := by
    intro n
    rw [hl, hr]
    exact hw n φ hφ hcs v
  have hleft := Filter.Tendsto.inner (𝕜 := ℝ) hF (tendsto_const_nhds (x := A))
  have hright := (Filter.Tendsto.inner (𝕜 := ℝ) hG (tendsto_const_nhds (x := B))).neg
  have hright' : Tendsto (fun n => inner ℝ (F n) A) atTop (𝓝 (-inner ℝ g B)) := by
    simpa only [hn] using hright
  have h := tendsto_nhds_unique hleft hright'
  rwa [hl, hr] at h

end CoulombSystems.L2Closedness
