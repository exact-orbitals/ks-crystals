import ThermalCrystals.Ground.ColdCountLevelClassical

/-! # Localized nuclear Hardy loss for each physical gated level -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate BlobBudget

variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}

/-- Interior kinetic energy of the original gated eigenket. -/
def levelInsideKinetic (w : CalibratedWindow d M β) (k : ℕ) : ℝ :=
  (1/2:ℝ) * ∑ i : Fin w.D.N, ∑ j : Fin 3, ∫ x,
    (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
    ‖sectorGradient w.D.S (w.D.level k) i j x‖^2 ∂fermionConfigMeasure w.D.S w.D.N

theorem levelInsideKinetic_nonneg (w : CalibratedWindow d M β) (k : ℕ) :
    0 ≤ levelInsideKinetic w k :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun x => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))

/-- The localized Hardy inequality absorbs half the old interior kinetic
energy, with a linear count loss per accepted level mass. -/
theorem level_nuclear_hardy (d : CalibratedData W) (M : NeutralMotif Λ) :
    ∃ CH : ℝ → ℝ → ℝ, ∀ {β : ℝ} (w : CalibratedWindow d M β) (n : ℕ),
      0 ≤ CH w.D.A w.D.r ∧ Integrable w.trial.nuclear (levelLaw w.D.B n) ∧
      (∫ x, w.trial.nuclear x ∂levelLaw w.D.B n) ≤
        levelInsideKinetic w n / 2 + CH w.D.A w.D.r * w.D.K * ‖w.D.level n‖^2 := by
  let _ := M.fintypeSite
  obtain ⟨ρ₀, hρ₀, charts⟩ := supercell_chart_radius Λ
  have hZ0 : 0 ≤ ∑ s, M.charge s := Finset.sum_nonneg fun s _ => (M.charge_pos s).le
  have hZ (s : M.Site) : M.charge s ≤ ∑ s, M.charge s :=
    Finset.single_le_sum (fun s _ => (M.charge_pos s).le) (Finset.mem_univ s)
  choose m hm0 hm using fun r : ℝ => nuclearPoleField_cover M ((3*W+3)*r)
  choose C hC0 hC using fun r : ℝ => shell_pole_hardy ρ₀ hρ₀ (m r) (∑ s, M.charge s) (hm0 r) hZ0
  refine ⟨fun A r => 2*A*C r, ?_⟩
  intro β w n
  let ν := levelLaw w.D.B n
  let R := levelInsideKinetic w n/2 + 2*w.D.A*C w.D.r*w.D.K*‖w.D.level n‖^2
  have hCH : 0 ≤ 2*w.D.A*C w.D.r := by have := w.D.hA; have := hC0 w.D.r; positivity
  have rhs_nn : 0 ≤ R := by
    have hK : 0 ≤ w.D.K := by linarith [w.D.hK]
    exact add_nonneg (div_nonneg (levelInsideKinetic_nonneg w n) (by norm_num))
      (mul_nonneg (mul_nonneg hCH hK) (sq_nonneg _))
  have hpole : (∫⁻ x, ENNReal.ofReal (w.poleLoad x) ∂ν) ≤ ENNReal.ofReal R := by
    have dens : Measurable fun x => ENNReal.ofReal (‖w.D.B.ψ n x‖^2) :=
      ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable (w.D.B.ψ n)).measurable.norm).pow_const 2)
    have hmPole : Measurable fun x => ENNReal.ofReal (w.poleLoad x) :=
      ENNReal.measurable_ofReal.comp w.measurable_poleLoad
    dsimp only [ν, levelLaw]
    rw [lintegral_withDensity_eq_lintegral_mul _ dens hmPole]
    have bound := w.level_bound (hC0 w.D.r) n (fun i => by
      have ht := w.D.ht
      have hW8 := d.hW
      have hr := w.D.hr
      obtain ⟨J, hJ, hT⟩ := hm w.D.r w.D.l w.D.hl (W*w.D.r) w.D.t (by positivity)
        (by nlinarith [ht.2]) w.D.z
      exact hC w.D.r w.D.S (w.gatedKet n) (w.gatedKet_memH1 n) i w.D.z w.D.t (w.D.ℓ/2)
        (by linarith [w.D.ht2]) (by linarith [w.ell_pos]) (charts w.D.l w.D.hl) (w.gatedKet_shell n i)
        J (crystalNucleus M) (fun k => M.charge k.1) hJ (fun k _ => ⟨(M.charge_pos k.1).le, hZ k.1⟩)
        (nuclearPoleField M w.D.l w.D.hl (W*w.D.r)) hT)
    refine bound.trans_eq (congrArg ENNReal.ofReal ?_)
    have mass := levelLaw_gate_mass w n
    rw [levelLaw_integral] at mass
    rw [mass]
    unfold R levelInsideKinetic
    rw [show w.gatedKet n = w.D.level n from rfl]
    change (1/4:ℝ)*_ + _ = (1/2:ℝ)*_/2 + _
    ring
  have dom (x : SectorConfig w.D.N) : w.trial.nuclear x ≤ w.poleLoad x := by
    by_cases hg : w.D.gate x = 0
    · simp [ReplacementTrial.nuclear, CalibratedWindow.poleLoad, hg]
    · exact mul_le_mul_of_nonneg_left (calibrated_nuclearShortLoss_le_nuclearTruncField w x hg) (sq_nonneg _)
  have nn := (levelLaw_ac_canonical w.D.B n).ae_le w.trial.nuclear_nonneg_ae
  have hlin := (lintegral_mono (μ := ν) fun x => ENNReal.ofReal_le_ofReal (dom x)).trans hpole
  have hint : Integrable w.trial.nuclear ν := by
    refine ⟨w.measurable_nuclear.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt ?_ (hlin.trans_lt ENNReal.ofReal_lt_top)
    refine lintegral_mono_ae ?_
    filter_upwards [nn] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  refine ⟨hCH, hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae nn w.measurable_nuclear.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal rhs_nn)

end ThermalCrystals.Ground
