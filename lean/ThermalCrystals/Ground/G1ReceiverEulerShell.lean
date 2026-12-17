import ThermalCrystals.Ground.G1ReceiverEulerShellStatements
import ThermalCrystals.Ground.G1EulerSymbolRow

/-! # Convert the actual normalized receiver Euler row to its log-ray budget -/

noncomputable section
open Set
open scoped ContDiff

namespace ThermalCrystals.Ground.GroundCell
open PhysicalBoundary GateKinetic Transport SpectatorSymbol

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => M.q * l ^ 3 - 2

theorem g1_receiver_euler_ray_holds : E.g1_receiver_euler_ray_statement := by
  intro g η c R Z ζ o δ i m w y p U hU b hB j x hx hx0
  let u := ‖x‖⁻¹ • x
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hu : ‖u‖ = 1 := by
    rw [show u = (‖x‖⁻¹ : ℝ) • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have hru : ‖x‖ • u = x := by
    simp only [u, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have he (s : ℝ) : ‖Real.exp s • u‖ = Real.exp s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hu, mul_one]
  have hdir (s : ℝ) : ‖Real.exp s • u‖⁻¹ • (Real.exp s • u) = u := by
    rw [he s, smul_smul, inv_mul_cancel₀ (Real.exp_pos s).ne', one_smul]
  have hlog : Real.exp (Real.log ‖x‖) • u = x := by
    rw [Real.exp_log hr, hru]
  have hIn : Real.exp (Real.log ‖x‖) • u ∈ U := by rw [hlog]; exact hx
  have hh := g1_eulerSymbol_eq_logRay_holds hU hB u j (Real.log ‖x‖) hIn
  rw [hlog] at hh
  have hRay : (fun s : ℝ => b (Real.exp s • u)) =
      fun s => E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m (Real.exp s) u w y p := by
    funext s
    change E.g1NormalizedReceiverRayRow g η c R Z ζ o δ i m
      ‖Real.exp s • u‖ (‖Real.exp s • u‖⁻¹ • (Real.exp s • u)) w y p = _
    rw [hdir s, he s]
  rw [hRay] at hh
  exact hh

end ThermalCrystals.Ground.GroundCell
