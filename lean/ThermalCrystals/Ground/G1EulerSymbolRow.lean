import ThermalCrystals.Ground.G1EulerSymbolRowStatements
import ThermalCrystals.Ground.G1EulerRemainderStatements

/-! # Identifying the physical Euler symbol row with the log-ray derivative -/

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

private theorem g1_eulerSymbol_contDiffOn {U : Set Phys} (hU : IsOpen U)
    {f : Phys → ℝ} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) :
    ContDiffOn ℝ ∞ (g1EulerSymbol j f) U := by
  induction j with
  | zero => exact hf
  | succ j ih =>
      exact (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_id

/-- Log-ray Taylor bounds apply to the actual repeated dilation symbols
used by the weak shell rows. Smoothness is needed only on the open chart,
and the formula is invariant under the field normalization, which is
independent of the tag variables. -/
private theorem g1_eulerSymbol_eq_logRay {U : Set Phys} (hU : IsOpen U)
    {f : Phys → ℝ} (hf : ContDiffOn ℝ ∞ f U) (a : Phys) :
    ∀ (j : ℕ) (s : ℝ), Real.exp s • a ∈ U →
      g1EulerSymbol j f (Real.exp s • a) =
        iteratedDeriv j (fun t : ℝ => f (Real.exp t • a)) s := by
  intro j
  induction j with
  | zero => intro s _; rfl
  | succ j ih =>
      intro s hs
      let x := fun t : ℝ => Real.exp t • a
      have hx : Continuous x := Real.continuous_exp.smul continuous_const
      have hu : ∀ᶠ t in 𝓝 s, x t ∈ U :=
        hx.continuousAt.eventually_mem (hU.mem_nhds hs)
      have e : iteratedDeriv j (fun t : ℝ => f (x t)) =ᶠ[𝓝 s]
          fun t => g1EulerSymbol j f (x t) :=
        hu.mono fun t ht => (ih t ht).symm
      have hd : DifferentiableAt ℝ (g1EulerSymbol j f) (x s) :=
        ((g1_eulerSymbol_contDiffOn hU hf j).contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)
      have hr : HasDerivAt x (x s) s := (Real.hasDerivAt_exp s).smul_const a
      change fderiv ℝ (g1EulerSymbol j f) (x s) (x s) =
        iteratedDeriv (j + 1) (fun t => f (x t)) s
      rw [iteratedDeriv_succ, e.deriv_eq]
      exact (hd.hasFDerivAt.comp_hasDerivAt s hr).deriv.symm

/-- The physical dilation operator produces the paid log-radius derivative. -/
theorem g1_eulerSymbol_eq_logRay_holds : g1_eulerSymbol_eq_logRay_statement :=
  g1_eulerSymbol_eq_logRay

end ThermalCrystals.Ground
