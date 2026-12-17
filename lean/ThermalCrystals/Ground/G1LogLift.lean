import ThermalCrystals.Ground.G1LogLiftStatements
import ThermalCrystals.Ground.TwoHoleLogShellTrace
import ThermalCrystals.Ground.TwoHoleShellRatesExpTower

/-! # Read the T2 dilation chain in the G1 log-radius coordinate -/

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

universe u

namespace ThermalCrystals.Ground

open private angCoeff_log_euler from ThermalCrystals.Ground.TwoHoleLogShellTrace

/-- G1's gauge, normalization, and cutoff stay inside the Leibniz tower.
The weak coordinate change is the one already proved in LogShellTrace. -/
theorem g1_log_lift_tower_holds : g1_log_lift_tower_statement.{u} := by
  intro H _ _ _ k N a κ R hR ξ hξ χ u hlu hlc hw
  have hs : ContDiff ℝ ∞ (g1LogScalar k κ ξ χ) :=
    (((hξ.comp Real.contDiff_exp).mul (Real.contDiff_exp.comp
      (contDiff_const.mul Real.contDiff_exp))).neg.mul contDiff_const).mul
        ((Real.contDiff_exp.inv (fun s => Real.exp_ne_zero s)).pow k)
  have hlog (j : ℕ) (hj : j < N) : HasLogShellDerivativeOn (Iio (Real.log R))
      (fun s => angCoeff ⟨k, a⟩ (u j) (Real.exp s))
      (fun s => angCoeff ⟨k, a⟩ (u (j + 1)) (Real.exp s)) := by
    intro φ hφ hc hsub
    refine angCoeff_log_euler hR (hlu j hj.le) (hlu (j + 1) (by omega)) ?_ ⟨k, a⟩ φ hφ hc ?_
    · intro ψ hψ hcψ hsψ
      simpa only [ColumnEngine.ConormalGenerator.testDerivative_dilation,
        ColumnEngine.ConormalGenerator.div_dilation] using hw j hj ψ hψ hcψ hsψ
    · intro s hs
      exact ⟨Real.exp_pos s, by
        calc
          Real.exp s < Real.exp (Real.log R) := Real.exp_lt_exp.mpr (hsub hs)
          _ = R := Real.exp_log hR⟩
  exact ShellRates.leibniz_tower isOpen_Iio (E := fun j => iteratedDeriv j (g1LogScalar k κ ξ χ))
    (fun j => by rw [iteratedDeriv_eq_iterate]; exact ContDiff.iterate_deriv j hs)
    (fun _ => iteratedDeriv_succ.symm) hlc hlog

/-- The order-zero log tower is the pointwise cutoff lift away from the origin.
No particular point representative at the origin is needed. -/
theorem g1LogLiftTower_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (k : ℕ) (a : Fin (2 * k + 1)) (κ : ℝ) (ξ : ℝ → ℝ) (χ : Phys → ℝ)
    (u : ℕ → Phys × Phys → H) (z : PartialWaveSpace k × Phys) (hz : 0 < ‖z.1‖) :
    g1LogLiftTower k a κ ξ (χ z.2) (fun j x => u j (x, z.2)) 0 (Real.log ‖z.1‖) =
      g1CutoffLift k a κ ξ χ (u 0) z := by
  simp [g1LogLiftTower, g1LogScalar, g1CutoffLift, Real.exp_log hz, smul_smul]

end ThermalCrystals.Ground
