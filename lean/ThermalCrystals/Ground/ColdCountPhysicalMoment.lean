import ThermalCrystals.Ground.ColdCountOccupiedEnvelope
import ThermalCrystals.Ground.ColdCountLevelClassicalGain

/-! # The physical ground count moment from calibrated replacements -/

noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.Ground
open PhysicalBoundary BlobBudget RadialCountGate GateKinetic
variable {Λ : Lattice}

/-- The calibrated physical comparison yields the stretched-exponential count
tail and the exponential moment for every ground mixture at every cell size. -/
theorem groundCountExpMoment_physical (M : NeutralMotif Λ) : GroundCountExpMoment M := by
  obtain ⟨W, hW, d, fit⟩ := exists_groundCountCalibration Λ
  obtain ⟨Ckin, kin0, kinetic⟩ := ground_occupied_envelope (Λ := Λ) d
  obtain ⟨Ccl, cl0, classical_bound⟩ := exists_level_classical_gain d M
  apply groundCountExpMoment_of_levelTrials (W := W) (c₂ := 1/256) (by linarith) (by norm_num)
  intro A hA
  refine ⟨Ckin A, kin0 A, ?_⟩
  intro r hr
  let ce := calibratedCoulombConst d A r
  let C₂ := Ccl A r + max ce 0
  have c₂0 : 0 ≤ C₂ := add_nonneg (cl0 A r) (le_max_right _ _)
  obtain ⟨L, hL⟩ := eventually_atTop.mp (fit r hr)
  refine ⟨C₂, c₂0, L, ?_⟩
  intro l hl big Γ z K hK G n _
  let S := Λ.supercell l hl
  let level := mult S G.f (Γ.cell.ψ n)
  let g := (1/256:ℝ)*K^2/r
  let leak := Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))
  let gain := (g - (Ckin A*K^2/r^2+C₂*K^(3/2:ℝ))) * ‖level‖^2 - g*leak
  change Γ.LevelCountReplacement G.f n gain
  have g0 : 0 ≤ g := by dsimp [g]; positivity
  by_cases zero : level = 0
  · apply G.levelCountReplacement_of_zero Γ n zero
    simpa [gain, zero] using neg_nonpos.mpr (mul_nonneg g0 (Real.exp_pos _).le)
  let cal := hL l big hl M Γ z K A hA hK G
  let w := G.calibratedWindow Γ hA hK d cal n zero
  apply G.levelCountReplacement_of_prepared_budget Γ hA hK cal n zero gain
  change gain + preparedCoulombChange w n +
    ((1/2:ℝ)*(∑ j : Fin 3, w.occupiedBound j) + ce*K^(3/2:ℝ))*‖level‖^2 ≤ preparedInsideKinetic w n
  have pid : w.D.level n = level := G.countWindow_level Γ hA hK n
  have gexpr : K^2/(256*r) = g := by dsimp [g]; ring
  have delta := classical_bound Γ hA hK G cal n zero n
  change preparedCoulombChange w n ≤ preparedInsideKinetic w n / 2 +
    Ccl A r*K^(3/2:ℝ)*‖w.D.level n‖^2 - K^2/(256*r)*(‖w.D.level n‖^2 - leak) at delta
  rw [pid, gexpr] at delta
  have inside : 0 ≤ preparedInsideKinetic w n := levelInsideKinetic_nonneg w n
  have env := kinetic w
  change (1/2:ℝ)*(∑ j : Fin 3, w.occupiedBound j) ≤ Ckin A*K^2/r^2 at env
  have pow0 : 0 ≤ K^(3/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have price := mul_le_mul_of_nonneg_right
    (add_le_add env (mul_le_mul_of_nonneg_right (le_max_left ce 0) pow0)) (sq_nonneg ‖level‖)
  have assemble (cost old g b p C E P leak mass : ℝ)
      (hc : cost ≤ old/2 + C*p*mass - g*(mass-leak))
      (hp : P ≤ (b + E*p)*mass) (hi : 0 ≤ old) :
      (g - (b+(C+E)*p))*mass - g*leak + cost + P ≤ old := by
    linear_combination hc + hp + hi/2
  exact assemble _ _ g (Ckin A*K^2/r^2) (K^(3/2:ℝ)) (Ccl A r) (max ce 0) _ leak (‖level‖^2) delta price inside

end ThermalCrystals.Ground
