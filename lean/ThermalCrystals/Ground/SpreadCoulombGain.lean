module

public import ThermalCrystals.Ground.SpreadNuclearLoss
public import ThermalCrystals.CountCalibratedSelf

/-! # The Coulomb energy saved by spreading the electrons

If the electrons of the cut off eigenfunction `f ψ_k` are spread, then the Coulomb energy falls by
the repulsion that is saved in the ball of radius `2 r`. It rises by the lost attraction of the
nuclei and by the self-energy of the clouds, and these are bounded by half the kinetic energy in the
ball and by `C K^(3/2)`. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Classical
namespace ThermalCrystals.Ground
open Interacting RadialCountCutoff Crowding SmoothMultiplier

variable {Λ : Lattice} {M : NeutralMotif Λ} {W : ℝ} {d : CalibratedData W}

private theorem level_classical_le {l : ℕ} {hl : 1 ≤ l} {z : Phys} {A r K : ℝ}
    (Γ : GroundCell M l hl) (hA : 0 < A) (hK : 4 ≤ K)
    (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K (A*K))
    (cal : G.Calibration Γ hA hK d) (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0)
    (k : ℕ) :
    let w := G.calibratedWindow Γ hA hK d cal n hn
    let ν := levelLaw Γ.cell k
    Integrable w.trial.nuclear ν → Integrable w.trial.self ν →
    (∫ x, w.trial.coulomb x ∂ν) ≤ (∫ x, w.trial.nuclear x ∂ν) + (∫ x, w.trial.self x ∂ν) -
      K^2/(256*r)*(‖w.D.level k‖^2 - (G.countWindow Γ hA hK).lowInnerCountBound) := by
  intro w ν iN iS
  let D := w.D
  let tr := w.trial
  let ζ := d.ζ D.r D.hr
  obtain ⟨Ĝ, hĜ⟩ := greenPointSplitRep_exists D.B.green_eq
  have coul := D.B.ae_bumpCoulombChange_le hĜ ζ (d.hζ D.r D.hr)
  let wt := fun x => (D.cutoff x)^2
  let dd := fun x => innerPairGain D.S D.B.green ζ (D.core x) x
  have hw0 (x) : 0 ≤ wt x := sq_nonneg _
  have pointwise : ∀ᵐ x ∂ν, wt x * dd x ≤ tr.nuclear x + tr.self x - tr.coulomb x := by
    filter_upwards [(levelLaw_ac_reference D.B k).ae_le coul] with x hx
    have h := hx (D.inside x) (D.core x) (D.core_subset_inside x) (tr.profile x) (tr.radius x)
      (tr.smear x) (calibrated_core_profile w x)
    have := mul_le_mul_of_nonneg_left h (hw0 x)
    simp only [ReplacementTrial.coulomb, ReplacementTrial.nuclear, ReplacementTrial.self]
    change wt x * _ ≤ _
    nlinarith
  have iC : Integrable tr.coulomb ν :=
    levelLaw_integrable D.B k ((calibratedKetCoulombFinite (d := d) (M := M) (β := 1) w).1)
  let g := fun x => tr.nuclear x + tr.self x - tr.coulomb x
  have ig : Integrable g ν := (iN.add iS).sub iC
  have g0 : 0 ≤ᵐ[ν] g := by
    filter_upwards [pointwise, (levelLaw_ac Γ.cell k).ae_le cal.core_volume] with x h₁ h₂
    exact (mul_nonneg (hw0 x) h₂.1).trans h₁
  have eg : (∫ x, g x ∂ν) = (∫ x, tr.nuclear x ∂ν) + (∫ x, tr.self x ∂ν) - ∫ x, tr.coulomb x ∂ν := by
    have h := integral_sub (iN.add iS) iC
    have h' := integral_add iN iS
    simp only [Pi.add_apply] at h h'
    exact h.trans (congrArg (· - ∫ x, tr.coulomb x ∂ν) h')
  have chain : ENNReal.ofReal ((K^2/(256*r))*((∫ x, (G.f x)^2 ∂ν) - (G.countWindow Γ hA hK).lowInnerCountBound)) ≤
      ENNReal.ofReal (∫ x, g x ∂ν) := by
    refine (cal.core_gain_of_ac G Γ hA hK (levelLaw Γ.cell k) (levelLaw_ac Γ.cell k)).trans ?_
    exact (lintegral_mono_ae (pointwise.mono fun x hx => ENNReal.ofReal_le_ofReal hx)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal ig g0).symm
  have real := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae g0)).mp chain
  have mass : (∫ x, (G.f x)^2 ∂ν) = ‖w.D.level k‖^2 := levelLaw_cutoff_mass w k
  rw [eg, mass] at real
  change _ ≤ _ + _ - _
  linarith

/-- **The change of the Coulomb energy.** For the cut off eigenfunction `f ψ_k` it is at most half
the kinetic energy in the ball plus `C K^(3/2)` times the mass, minus `K² / (256 r)` times the mass
up to the error of the cutoff. The constant depends only on `A`, `r`, the clouds and the crystal. -/
theorem exists_level_classical_gain (d : CalibratedData W) (M : NeutralMotif Λ) :
    ∃ C : ℝ → ℝ → ℝ, (∀ A r, 0 ≤ C A r) ∧
    ∀ {l : ℕ} {hl : 1 ≤ l} {z : Phys} {A r K : ℝ} (Γ : GroundCell M l hl) (hA : 0 < A) (hK : 4 ≤ K)
      (G : CrowdingCutoff (Λ.supercell l hl) (M.q*l^3) z W r K (A*K))
      (cal : G.Calibration Γ hA hK d) (n : ℕ) (hn : mult (Λ.supercell l hl) G.f (Γ.cell.ψ n) ≠ 0) (k : ℕ),
      let w := G.calibratedWindow Γ hA hK d cal n hn
      (∫ x, bumpCoulombChange M l hl (evenGreen Γ.cell.green_eq) (w.D.inside x)
        (w.trial.profile x) x * ‖w.D.level k x‖^2 ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) ≤
        w.D.levelInsideKinetic k/2 + C A r * K^(3/2:ℝ) * ‖w.D.level k‖^2 -
          K^2/(256*r)*(‖w.D.level k‖^2 - Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))) := by
  obtain ⟨CH, hardy⟩ := level_nuclear_hardy d M
  obtain ⟨Cs, self⟩ := level_self_energy Λ d
  refine ⟨fun A r => max 0 (CH A r) + max 0 (Cs A r), fun A r => add_nonneg (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro l hl z A r K Γ hA hK G cal n hn k w
  let ν := levelLaw w.D.B k
  have ⟨hnn, iN, hN⟩ := hardy w k
  have ⟨iS, hS⟩ := self w (levelLaw w.D.B k)
  have debit := level_classical_le Γ hA hK G cal n hn k iN iS
  have mass : (∫ x, w.D.cutoff x^2 ∂ν) = ‖w.D.level k‖^2 := levelLaw_cutoff_mass w k
  rw [mass] at hS
  refine (levelLaw_even_coulomb w k).symm.le.trans ?_
  have hpow : K ≤ K^(3/2:ℝ) :=
    calc K = K^(1:ℝ) := (Real.rpow_one K).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have k0 : 0 ≤ K := by linarith
  have cost : CH A r*K + Cs A r*K^(3/2:ℝ) ≤
      (max 0 (CH A r) + max 0 (Cs A r))*K^(3/2:ℝ) := by
    rw [add_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_right (le_max_right 0 _) k0).trans
      (mul_le_mul_of_nonneg_left hpow (le_max_left _ _)))
      (mul_le_mul_of_nonneg_right (le_max_right 0 _) (Real.rpow_nonneg k0 _))
  have price := mul_le_mul_of_nonneg_right cost (sq_nonneg ‖w.D.level k‖)
  change (∫ x, w.trial.nuclear x ∂ν) ≤ w.D.levelInsideKinetic k/2 + CH A r*K*‖w.D.level k‖^2 at hN
  change (∫ x, w.trial.self x ∂ν) ≤ Cs A r*K^(3/2:ℝ)*‖w.D.level k‖^2 at hS
  change (∫ x, w.trial.coulomb x ∂ν) ≤ (∫ x, w.trial.nuclear x ∂ν) + (∫ x, w.trial.self x ∂ν) -
    K^2/(256*r)*(‖w.D.level k‖^2 - Real.exp (-(1/2:ℝ)*K^(1+1/4:ℝ))) at debit
  rw [add_mul] at price
  linarith

end ThermalCrystals.Ground
