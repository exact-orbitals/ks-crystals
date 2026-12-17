import ThermalCrystals.ContinuumTargetWarmGround
import ThermalCrystals.ContinuumTargetOrbitalZone

/-! Exact a priori estimates for the actual common continuum potential on
the positive-target leg, with the full-zone orbital equation discharged. -/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace ThermalCrystals.ContinuumTarget
local notation "V" => Lp ℝ 2 μcell

/-- The same true normalized Γ bottom stays uniformly positive on an
entire positive H² target class at every inverse temperature β≥b>0. -/
theorem uniform_exact_gamma_floor (L : Lattice) {b m M K : ℝ} (hb : 0 < b) (hm : 0 < m) :
    ∃ A ≥ (0:ℝ), ∃ a > (0:ℝ), ∀ {β : ℝ}, b ≤ β → ∀ (v : V) {d l : Cell → ℝ},
      IsLaplacian L d l → (∀ x, m ≤ d x ∧ d x ≤ M) → eLpNorm l 2 μcell ≤ ENNReal.ofReal K →
      ∀ B : BlochFDRep L β 0 v d, ∃ (i : ℕ) (g : Cell → ℝ), |(B.E 0).ε i| ≤ A ∧
      (∀ x, g x = ‖(B.E 0).φ i x‖) ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, (g x)^2 ∂μcell) = 1 ∧
      IsWeakEigen L v 0 (fun x => (g x : ℂ)) ((B.E 0).ε i) ∧
      (∀ k ∈ BZ, ∀ n, (B.E 0).ε i ≤ (B.E k).ε n) ∧ (∀ᵐ x ∂μcell, a ≤ g x) := by
  obtain ⟨A,hA,a,ha,h⟩ := exact_target_ground_floor L (M:=M) (K:=K) hb hm
  refine ⟨A,hA,a,ha,fun {β} hβ v {d l} lap box hK B => ?_⟩
  have eqn := physical_forward_orbital_eq (hb.trans_le hβ) B lap
  exact h hβ (Lp.memLp v) lap box hK B (eqn.mono fun _ => And.left) (eqn.mono fun _ => And.right)

end ThermalCrystals.ContinuumTarget
