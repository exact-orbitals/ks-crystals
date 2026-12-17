import ThermalCrystals.Ground.GroundFieldBudget
import ThermalCrystals.Ground.LocalNeutrality
import ThermalCrystals.Ground.ColdCountPhysicalMoment
import ThermalCrystals.Ground.TwoTagChartCount
import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.GenericMultiplierForms

/-! # Shared full-ground input for one-hole field moments

The local field budget supplies the first patch-energy moment with a smear
admissible for both chart statements. For higher powers the tagged chart
costs one local occupation count. This module separates that count from the
pure field moment without introducing a particle-number factor.
-/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

/-- Simultaneous smear geometry for the centred and independent-centre field
moments, and a uniform first moment of the true, unconditioned ground field
energy at every observation centre. -/
theorem oneHole_ground_patch_energy_first_moment {Λ : Lattice}
    (M : NeutralMotif Λ) {δ r_cap : ℝ} (hδ : 0 < δ) (hcap : 0 < r_cap) :
    ∃ (η : NeutralSmear) (δ_sm r_η b C : ℝ),
      GreenSmear r_η η.profile ∧ 0 < δ_sm ∧
      (∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ_sm < ‖fromCoord Λ (fun i => (n i : ℝ))‖) ∧
      2 * r_η ≤ δ_sm ∧ 0 < b ∧ 4 * r_η ≤ b ∧ b ≤ oneHolePhysRadius Λ δ ∧
      r_η ≤ r_cap ∧ ‖toCoordCLM Λ‖ * (b + 2 * r_η) < δ ∧ 0 ≤ C ∧
      ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (y : Phys),
        (∫⁻ X, ENNReal.ofReal (1 + WardShell.fieldEnergy (closedBall 0 b)
          (fullSmearChart E.cell η X (toCoord (Λ.supercell l hl) y)))
          ∂E.configurationLaw) ≤ ENNReal.ofReal C := by
  let ρ := oneHolePhysRadius Λ δ
  let b := ρ / 2
  have hρ : 0 < ρ := oneHolePhysRadius_pos Λ hδ
  have hb : 0 < b := half_pos hρ
  obtain ⟨s, a, η, hη, hs, sep, ha, hd⟩ :=
    physical_smear_geometry Λ (lt_min hb hcap)
  have hab : 4 * a < b := hd.trans_le (min_le_left _ _)
  have hac : a ≤ r_cap := by linarith [hd.trans_le (min_le_right b r_cap), hη.radius_pos]
  have hbρ : b ≤ ρ := (half_lt_self hρ).le
  have hgeom : ‖toCoordCLM Λ‖ * (b + 2 * a) < δ := by
    have ht : b + 2*a ≤ (3/4:ℝ) * ρ := by dsimp only [b] at hab ⊢; linarith
    have H := mul_le_mul_of_nonneg_left ht (norm_nonneg (toCoordCLM Λ))
    have c := mul_oneHolePhysRadius_le Λ hδ.le
    dsimp only [ρ] at H
    nlinarith only [H, c, hδ]
  obtain ⟨_, coll⟩ := ground_field_of_green M η hη hs sep ha hd
    newtonEnclosedMassLaw euclidean_newton_poisson
    (green_off_pole_of_weyl harmonicWeylLaw euclidean_newton_poisson)
  obtain ⟨K, cap⟩ := ground_ball_field_at_of_collar M η (coll _ (isCompact_closedBall 0 2))
  let L := max b 1
  let U := max K 0 * L ^ 3
  have hL : 1 ≤ L := le_max_right _ _
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  refine ⟨η, s, a, b, 1+U, hη, hs, sep, ha, hb, hab.le, hbρ, hac, hgeom, by positivity, ?_⟩
  intro l hl E y
  let P := toCoord (Λ.supercell l hl) y
  let e (X : SectorConfig (M.q*l^3)) := WardShell.fieldEnergy (closedBall 0 b)
    (fullSmearChart E.cell η X P)
  have e0 (X) : 0 ≤ e X := integral_nonneg fun _ => sq_nonneg _
  have H (X) : e X ≤ WardShell.fieldEnergy (closedBall 0 L) (fullSmearChart E.cell η X P) :=
    smearChart_fieldEnergy_mono _ E.cell.green_eq η _ P 0 (le_max_left _ _)
  have bound : (∫⁻ X, ENNReal.ofReal (e X) ∂E.configurationLaw) ≤ ENNReal.ofReal U :=
    (lintegral_mono fun X => ENNReal.ofReal_le_ofReal (H X)).trans
      ((cap L hL l hl E P 0).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))))
  change (∫⁻ X, ENNReal.ofReal (1 + e X) ∂E.configurationLaw) ≤ _
  simp_rw [ENNReal.ofReal_add zero_le_one (e0 _), ENNReal.ofReal_one]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    ENNReal.ofReal_add zero_le_one hU, ENNReal.ofReal_one]
  exact add_le_add_right bound _

/-- The local count acquired when symmetrizing a tag is paid by a uniform
second count moment and the square of the ground observable. No moment or
measurability of the observable is assumed in this inequality. -/
theorem oneHole_ground_tag_count_payout {Λ : Lattice} (M : NeutralMotif Λ) (R : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys)
      (w : SectorConfig (M.q*l^3) → ℝ),
      (∫⁻ X, configCountE (radialCoreBall (Λ.supercell l hl) c R) X *
          ENNReal.ofReal (w X) ∂E.configurationLaw) ≤
        ENNReal.ofReal C + ∫⁻ X, ENNReal.ofReal (w X ^ 2) ∂E.configurationLaw := by
  obtain ⟨r, hr, a, ha, D, hD, localMom⟩ := groundCountExpMoment_physical M
  obtain ⟨cover, nonempty, hit⟩ := exists_radialCoreBall_chart_cover R hr
  let K := (cover.card : ℝ) ^ (2+1) * twoTagMomentConst a D 2
  have hK : 0 ≤ K := by
    have hden : 0 ≤ 1 - Real.exp (-a / 2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    dsimp [K, twoTagMomentConst]
    positivity
  refine ⟨K, hK, ?_⟩
  intro l hl E c w
  let S := Λ.supercell l hl
  let V := radialCoreBall S c R
  let A (X : SectorConfig (M.q*l^3)) := taggedCount V X
  have hA : Measurable A := measurable_taggedCount (measurableSet_radialCoreBall ..)
  have cap : (∫⁻ X, ENNReal.ofReal ((1 + A X) ^ 2) ∂E.configurationLaw) ≤ ENNReal.ofReal K := by
    have localCap (j) (_ : j ∈ cover) :=
      E.count_pow_lintegral_le 2 (by linarith : 0 < a / 2) Subset.rfl (localMom E (c+j)).2
    have H := E.count_pow_lintegral_le_cover nonempty (hit S c)
      (fun j _ => measurableSet_radialCoreBall S (c+j) r) 2 localCap
    dsimp only [K]
    rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact H
  calc
    _ ≤ ∫⁻ X, ENNReal.ofReal ((1 + A X) ^ 2) + ENNReal.ofReal (w X ^ 2) ∂E.configurationLaw := by
      apply lintegral_mono
      intro X
      change configCountE V X * ENNReal.ofReal (w X) ≤
        ENNReal.ofReal ((1 + A X) ^ 2) + ENNReal.ofReal (w X ^ 2)
      rw [configCountE_eq_ofReal, ← ENNReal.ofReal_mul (taggedCount_nonneg' _ _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have h0 : 0 ≤ A X := taggedCount_nonneg' V X
      change A X * w X ≤ (1 + A X) ^ 2 + w X ^ 2
      nlinarith only [sq_nonneg (A X - w X), h0, sq_nonneg (A X), sq_nonneg (w X)]
    _ ≤ _ := by
      rw [lintegral_add_left ((hA.const_add 1).pow_const 2).ennreal_ofReal]
      exact add_le_add cap le_rfl

end ThermalCrystals.Ground
