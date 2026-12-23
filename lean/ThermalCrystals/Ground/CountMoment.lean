module

public import ThermalCrystals.Ground.CloudKineticEnergy
public import ThermalCrystals.Ground.SpreadCoulombGain

/-! # The exponential moment of the count in the ground states

A ball that holds many electrons is compared with the state in which these electrons are spread over
a larger ball. This gives the exponential moment of the count, and with it every power moment. -/

@[expose] public noncomputable section
open MeasureTheory Filter
namespace ThermalCrystals.Ground
open Interacting Crowding RadialCountCutoff SmoothMultiplier
variable {Λ : Lattice}

/-- **The exponential moment of the count** in the ground states: for every radius `R` there are
`c > 0` and `C` such that `⟨exp (c N_B^{5/4})⟩ ≤ C` for every ball `B` of radius `R`. -/
theorem groundCountExpMoment (M : NeutralMotif Λ) : CountExpMoment (groundStates M) := by
  obtain ⟨W, hW, d, fit⟩ := exists_groundCountCalibration Λ
  obtain ⟨Ckin, kin0, kinetic⟩ := ground_cloud_kinetic_energy_le (Λ := Λ) d
  obtain ⟨Ccl, cl0, classical_bound⟩ := exists_level_classical_gain d M
  apply groundCountExpMoment_of_eigenfunctionTrials (W := W) (c₂ := 1/256) (by linarith) (by norm_num)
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
  change Γ.CountGainInequality G.f n gain
  have g0 : 0 ≤ g := by dsimp [g]; positivity
  by_cases zero : level = 0
  · apply G.countGainInequality_of_zero Γ n zero
    simpa [gain, zero] using neg_nonpos.mpr (mul_nonneg g0 (Real.exp_pos _).le)
  let cal := hL l big hl M Γ z K A hA hK G
  let w := G.calibratedWindow Γ hA hK d cal n zero
  apply G.countGainInequality_of_trial_bound Γ hA hK cal n zero gain
  change gain + spreadCoulombChange w n +
    ((1/2:ℝ)*(∑ j : Fin 3, w.occupiedBound j) + ce*K^(3/2:ℝ))*‖level‖^2 ≤ w.D.levelInsideKinetic n
  have pid : w.D.level n = level := G.countWindow_level Γ hA hK n
  have gexpr : K^2/(256*r) = g := by dsimp [g]; ring
  have delta := classical_bound Γ hA hK G cal n zero n
  change spreadCoulombChange w n ≤ w.D.levelInsideKinetic n / 2 +
    Ccl A r*K^(3/2:ℝ)*‖w.D.level n‖^2 - K^2/(256*r)*(‖w.D.level n‖^2 - leak) at delta
  rw [pid, gexpr] at delta
  have inside : 0 ≤ w.D.levelInsideKinetic n := w.D.levelInsideKinetic_nonneg n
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

/-- **The moments of the count** in the ground states: for every radius and every power the moment
of the count in a ball is bounded uniformly in the supercell, the state and the centre. -/
theorem ground_count_moment (M : NeutralMotif Λ) (R : ℝ) (p : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (z : Phys),
      ∫⁻ x, ENNReal.ofReal ((1 + electronCount (torusBall (Λ.supercell l hl) z R) x)^p)
        ∂E.configurationLaw ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, bound⟩ := (groundCountExpMoment M).moment R p
  exact ⟨C, hC, fun E z => bound E.toStateMixture ⟨E, rfl⟩ z⟩

end ThermalCrystals.Ground
