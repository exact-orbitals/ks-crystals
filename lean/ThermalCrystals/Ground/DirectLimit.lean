import ThermalCrystals.Ground.TheoremJLimit
import ThermalCrystals.Ground.TheoremJRowsBasic
import ThermalCrystals.Ground.CornerParentClosure

/-! The corner argument after passing to a single retained subsequence. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap

/-- At the limit the only detection data needed are the Hessian and the
three tested leading values. The tests may depend on the selected subsequence.
In particular the preceding estimates need only hold where those tests act. -/
theorem TheoremJLimitData.no_detection {k : ℕ} {Z ζ L : ℝ} (D : TheoremJLimitData k Z ζ L)
    (hW : theoremJ_pi1_weakPoisson_statement) (hI : theoremJ_pi1_locallyIntegrable_statement)
    (hZ : 0 ≤ Z) (hζ : 0 < ζ) {δ₀ : ℝ} (hδ : 0 < δ₀) (i : Fin 3)
    (H : ℕ → Fin 3 → Fin 3 → ℝ) (x : ℕ → Fin 3 → ℂ)
    (hH : ∀ a b, Tendsto (fun n => H n a b) atTop (𝓝 (D.H a b)))
    (hx : ∀ j, Tendsto (fun n => x n j) atTop (𝓝 (D.ψ j 0)))
    (hdet : ∀ᶠ n in atTop, δ₀ ^ 2 / 8 ≤ (∑ j, (H n i j : ℂ) * x n j).re) :
    False := by
  have hnorm : δ₀ ^ 2 / 8 ≤ (D.u i).re :=
    theoremJ_norming H x D.H (fun j => D.ψ j 0) i δ₀ hH hx hdet
  have hJ := theoremJ_limit hW hI k Z ζ L D i δ₀ hZ hζ hnorm
  exact hδ.ne' (cornerParent_dipole_eq_zero hJ).2

end ThermalCrystals.Ground
