module

public import ThermalCrystals.Ground.EigenfunctionLaw

/-! # The lost attraction by the nuclei -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff Crowding

variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}

/-- The attraction by the nuclei that is lost when the electrons are spread is at most half the
kinetic energy in the ball plus `C K` times the mass, by Hardy's inequality. -/
theorem level_nuclear_hardy (d : CalibratedData W) (M : NeutralMotif Λ) :
    ∃ CH : ℝ → ℝ → ℝ, ∀ {β : ℝ} (w : CalibratedWindow d M β) (n : ℕ),
      0 ≤ CH w.D.A w.D.r ∧ Integrable w.trial.nuclear (levelLaw w.D.B n) ∧
      (∫ x, w.trial.nuclear x ∂levelLaw w.D.B n) ≤
        w.D.levelInsideKinetic n / 2 + CH w.D.A w.D.r * w.D.K * ‖w.D.level n‖^2 := by
  let _ := M.fintypeSite
  obtain ⟨ρ₀, hρ₀, charts⟩ := supercell_chart_radius Λ
  have hZ0 : 0 ≤ ∑ s, M.charge s := Finset.sum_nonneg fun s _ => (M.charge_pos s).le
  have hZ (s : M.Site) : M.charge s ≤ ∑ s, M.charge s :=
    Finset.single_le_sum (fun s _ => (M.charge_pos s).le) (Finset.mem_univ s)
  choose m hm0 hm using fun r : ℝ => nuclearTruncField_cover M ((3*W+3)*r)
  choose C hC0 hC using fun r : ℝ => shell_pole_hardy ρ₀ hρ₀ (m r) (∑ s, M.charge s) (hm0 r) hZ0
  refine ⟨fun A r => 2*A*C r, ?_⟩
  intro β w n
  let ν := levelLaw w.D.B n
  let R := w.D.levelInsideKinetic n/2 + 2*w.D.A*C w.D.r*w.D.K*‖w.D.level n‖^2
  have hCH : 0 ≤ 2*w.D.A*C w.D.r := by have := w.D.hA; have := hC0 w.D.r; positivity
  have rhs_nn : 0 ≤ R := by
    have hK : 0 ≤ w.D.K := by linarith [w.D.hK]
    exact add_nonneg (div_nonneg (w.D.levelInsideKinetic_nonneg n) (by norm_num))
      (mul_nonneg (mul_nonneg hCH hK) (sq_nonneg _))
  have hpole : (∫⁻ x, ENNReal.ofReal (w.insideNuclearField x) ∂ν) ≤ ENNReal.ofReal R := by
    have dens : Measurable fun x => ENNReal.ofReal (‖w.D.B.ψ n x‖^2) :=
      ENNReal.measurable_ofReal.comp (((Lp.stronglyMeasurable (w.D.B.ψ n)).measurable.norm).pow_const 2)
    have hmPole : Measurable fun x => ENNReal.ofReal (w.insideNuclearField x) :=
      ENNReal.measurable_ofReal.comp w.measurable_poleLoad
    dsimp only [ν, levelLaw]
    rw [lintegral_withDensity_eq_lintegral_mul _ dens hmPole]
    have bound := w.level_bound (hC0 w.D.r) n (fun i => by
      have ht := w.D.ht
      have hW8 := d.hW
      have hr := w.D.hr
      obtain ⟨J, hJ, hT⟩ := hm w.D.r w.D.l w.D.hl (W*w.D.r) w.D.t (by positivity)
        (by nlinarith [ht.2]) w.D.z
      exact hC w.D.r w.D.S (w.D.level n) (w.truncatedEigenfunction_memH1 n) i w.D.z w.D.t (w.D.ℓ/2)
        (by linarith [w.D.ht2]) (by linarith [w.ell_pos]) (charts w.D.l w.D.hl) (w.truncatedEigenfunction_shell n i)
        J (crystalNucleus M) (fun k => M.charge k.1) hJ (fun k _ => ⟨(M.charge_pos k.1).le, hZ k.1⟩)
        (nuclearTruncField M w.D.l w.D.hl (W*w.D.r)) hT)
    refine bound.trans_eq (congrArg ENNReal.ofReal ?_)
    have mass := levelLaw_cutoff_mass w n
    rw [levelLaw_integral] at mass
    rw [mass]
    unfold R CountWindow.levelInsideKinetic
    rw [show w.D.level n = w.D.level n from rfl]
    change (1/4:ℝ)*_ + _ = (1/2:ℝ)*_/2 + _
    ring
  have dom (x : SectorConfig w.D.N) : w.trial.nuclear x ≤ w.insideNuclearField x := by
    by_cases hg : w.D.cutoff x = 0
    · simp [ReplacementTrial.nuclear, CalibratedWindow.insideNuclearField, hg]
    · exact mul_le_mul_of_nonneg_left (calibrated_nuclearShortLoss_le_nuclearTruncField w x hg) (sq_nonneg _)
  have nn := (levelLaw_ac_reference w.D.B n).ae_le w.trial.nuclear_nonneg_ae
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
