module

public import ThermalCrystals.Ground.CutoffTrialDensity
public import ThermalCrystals.Ground.RestoredField

/-! # Energy bounds of the trial

The trial vector is a normalized column, cut off to configurations whose restored field is bounded.
The cutoff bounds its field energy. Its law is at most twice the law of the original column, which
therefore bounds its counts and its short pair energy. -/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace ThermalCrystals.Ground.AveragedRotation

open Interacting SmoothMultiplier Transport FieldWeightedJets

/-- The field energy, the squares of the local numbers of electrons and the short-range pair
energy of the cut-off state on the ball of radius `2D`, bounded by the last two quantities for the
original state. -/
theorem cutoffTrial_local_pair_energy_le {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {s a K : ℝ} (hη : GreenSmear a η.profile) (hs : 0 < s)
    (hsep : ∀ m : Fin 3 → ℤ, m ≠ 0 → 8 * s < ‖fromCoord Λ (fun i => (m i : ℝ))‖)
    (ha : 2 * a ≤ s) (hK : 0 < K) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (D : ℝ),
      let S := Λ.supercell l hl
      1 ≤ D → a ≤ D → ChartFits S (2 * D) → ∀ (w : ColumnSpace S (spectators M l)) (A : ℝ),
        0 ≤ A →
        (∫⁻ q, ENNReal.ofReal (localCountSq S c (closedBall 0 (2 * D + a)) (5 * a) q +
          localPairEnergy S η (torusBall S c (2 * D)) q) ∂columnLaw S w) ≤ ENNReal.ofReal A →
        ∀ χ : ℝ → ℝ, Measurable χ → (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) → (∀ t ≤ 1, χ t = 1) →
          (∀ t, 2 ≤ t → χ t = 0) →
          ENNReal.ofReal (1 / 2 : ℝ) ≤
            columnLaw S w {q | restoredFieldEnergy E η a D c q ≤ K * D ^ 3} →
          let u := spectatorMul S (spectators M l)
            (fun p => χ (restoredFieldEnergy E η a D c p.2.2 / (K * D ^ 3))) w
          (∫⁻ q, ENNReal.ofReal (localEnergy S E.cell.green η c (2 * D) a q)
            ∂columnLaw S (normalizeColumn u)) ≤ ENNReal.ofReal (F * D ^ 3 + 2 * A) := by
  obtain ⟨F, hF, field⟩ := spectatorField_le_of_restoredField M η hη hs hsep ha hK
  refine ⟨F, hF, ?_⟩
  intro l hl E c D S hD haD hfit w A hA budget χ hχ range one off good u
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have ha0 := hη.radius_pos
  have hJ := restoredFieldEnergy_measurable E η a D c
  have bound (t : ℝ) : |χ t| ≤ 1 := by
    rw [abs_of_nonneg (range t).1]
    exact (range t).2
  obtain ⟨z, hz, -, unit, dom, supp⟩ := exists_normalized_cutoff w (restoredFieldEnergy E η a D c) hJ
    (show 0 < K * D ^ 3 by positivity) χ hχ bound one off good
  have hzu : z = u := by
    apply Lp.ext
    filter_upwards [hz, spectatorMul_coe (hχ.comp ((hJ.comp
      (measurable_snd.comp measurable_snd)).div_const _)) (fun p => bound _) w] with p h₁ h₂
    exact h₁.trans h₂.symm
  subst hzu
  let v := normalizeColumn u
  let f (q : Fin (spectators M l) → Cell × Fin 2) : ℝ :=
    localCountSq S c (closedBall 0 (2 * D + a)) (5 * a) q +
      localPairEnergy S η (torusBall S c (2 * D)) q
  have point : ∀ᵐ q ∂columnLaw S v, ENNReal.ofReal (localEnergy S E.cell.green η c (2 * D) a q) ≤
      ENNReal.ofReal (F * D ^ 3) + ENNReal.ofReal (f q) := by
    filter_upwards [supp] with q hq
    have := field l hl E c D (2 * D + a) hD (by linarith) le_rfl (by linarith) hfit q hq
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    change _ + _ + _ ≤ _
    rw [add_assoc]
    exact add_le_add this le_rfl
  have mass : columnLaw S v Set.univ = 1 := by
    rw [columnLaw_univ, unit, one_pow, ENNReal.ofReal_one]
  have twice : (∫⁻ q, ENNReal.ofReal (f q) ∂columnLaw S v) ≤ ENNReal.ofReal (2 * A) := by
    refine (lintegral_mono' dom le_rfl).trans ?_
    rw [lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul' le_rfl budget
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (lintegral_mono_ae point).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, mass, mul_one]
  exact add_le_add le_rfl twice

end ThermalCrystals.Ground.AveragedRotation
