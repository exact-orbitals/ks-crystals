import ThermalCrystals.Defs
import ThermalCrystals.Ground.G1EulerRemainderStatements

/-! # Physical dilation and the log-ray symbol -/

noncomputable section
open Set
open scoped ContDiff
namespace ThermalCrystals.Ground

/-- Repeated application of the physical dilation field to a scalar symbol. -/
def g1EulerSymbol : ℕ → (Phys → ℝ) → Phys → ℝ
  | 0, f => f
  | j + 1, f => fun x => fderiv ℝ (g1EulerSymbol j f) x x

/-- Log-ray Taylor bounds apply to the actual repeated dilation symbols
used by the weak shell rows. Smoothness is needed only on the open chart,
and the formula is invariant under the field normalization, which is
independent of the tag variables. -/
def g1_eulerSymbol_eq_logRay_statement : Prop :=
  ∀ {U : Set Phys} (_hU : IsOpen U)
    {f : Phys → ℝ} (_hf : ContDiffOn ℝ ∞ f U) (a : Phys),
    ∀ (j : ℕ) (s : ℝ), Real.exp s • a ∈ U →
      g1EulerSymbol j f (Real.exp s • a) =
        iteratedDeriv j (fun t : ℝ => f (Real.exp t • a)) s

end ThermalCrystals.Ground
