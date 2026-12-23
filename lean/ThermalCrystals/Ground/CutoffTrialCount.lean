module

public import ThermalCrystals.Ground.RestoredField

/-!
# The number of electrons and the charge in the cut-off state

The cutoff is `χ(J / (K D³))`, where `J` is the energy of the electric field in a ball of radius
of order `D`. The expected number of electrons in the ball is at most a constant times `D³`, and
the expected total charge, tested against a smooth function at the scale `D`, is at most a
constant times `D²`.
-/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.Transport
open Interacting Spectator SmoothMultiplier LocalEnergy FieldWeightedJets

/-- If the second moments of the numbers of electrons in the balls of radius two are bounded, then
the expected number in a ball of radius `2D + a` is at most a constant times `D³`. -/
theorem cutoff_count_le {S : Lattice} {n : ℕ} {w v : ColumnSpace S n}
    (hdom : columnLaw S v ≤ ENNReal.ofReal 2 • columnLaw S w)
    {A : ℝ} (hA : 0 ≤ A)
    (hpatch : ∀ y : Phys, (∫⁻ q, ENNReal.ofReal
      ((1 + electronCount (torusBall S y 2) q) ^ 2) ∂columnLaw S w) ≤ ENNReal.ofReal A)
    (c : Phys) {D a : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) (haD : a ≤ 2 * D) :
    (∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c (2 * D + a)) q)
        ∂columnLaw S v) ≤ ENNReal.ofReal ((16000 * A) * D ^ 3) := by
  let R := 2 * D + a
  let ι := Fin 3 → Fin (2 * ⌈R / 1⌉₊ + 1)
  let y (j : ι) := c + integerGrid 1 ⌈R / 1⌉₊ j
  let U (j : ι) := torusBall S (y j) 2
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have cover : torusBall S c R ⊆ ⋃ j : ι, U j := by
    simpa only [mul_one] using torusBall_subset_grid S c R (by norm_num : (0 : ℝ) < 1)
  have hcard : (Fintype.card ι : ℝ) ≤ 125 * (4 * D) ^ 3 :=
    (grid_card_le hR).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by dsimp [R]; linarith) 3) (by norm_num))
  have hsmall (j : ι) : (∫⁻ q, ENNReal.ofReal (electronCount (U j) q)
      ∂columnLaw S w) ≤ ENNReal.ofReal A := by
    refine le_trans ?_ (hpatch (y j))
    refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
    change electronCount (U j) q ≤ (1 + electronCount (U j) q) ^ 2
    nlinarith [electronCount_nonneg (U j) q, sq_nonneg (electronCount (U j) q)]
  have hw : (∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c R) q)
      ∂columnLaw S w) ≤ ENNReal.ofReal (1 * ((Fintype.card ι : ℝ) * A)) := by
    refine le_trans ?_ (lintegral_ofReal_mul_sum_le (columnLaw S w) zero_le_one
      (fun j q => electronCount (U j) q)
      (fun j => measurable_electronCount (measurableSet_radialCoreBall S (y j) 2))
      (fun j q => electronCount_nonneg (U j) q) hsmall)
    refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
    rw [one_mul]
    exact (electronCount_mono cover q).trans (electronCount_iUnion_le U q)
  refine (lintegral_mono' hdom (le_refl (fun q : Fin n → Cell × Fin 2 =>
    ENNReal.ofReal (electronCount (torusBall S c R) q)))).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hw bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  linarith [mul_le_mul_of_nonneg_right hcard hA]

set_option maxHeartbeats 900000 in
/-- In the normalized cut-off state the expected number of electrons is at most a constant times
`D³`, and the charge at the scale `D` is at most `C D²`. The constants do not depend on the size
`l`, the scale `D` and the state. -/
theorem cutoff_count_neutrality {Λ : Lattice} (M : NeutralMotif Λ) (η : NeutralSmear)
    {δ a K A : ℝ} (hη : GreenSmear a η.profile) (hδ : 0 < δ)
    (hsep : ∀ n : Fin 3 → ℤ, n ≠ 0 → 8 * δ < ‖fromCoord Λ (fun i => (n i : ℝ))‖)
    (haδ : 2 * a ≤ δ) (hK : 0 < K) (hA : 0 ≤ A)
    {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1)
    (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hbound : ∀ t, |χ t| ≤ 1) (hone : ∀ t, t ≤ 1 → χ t = 1)
    (hoff : ∀ t, 2 ≤ t → χ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (l : ℕ) (hl : 1 ≤ l) (E : GroundCell M l hl) (c : Phys) (D : ℝ),
        1 ≤ D → a ≤ 2 * D → ChartFits (Λ.supercell l hl) (2 * D) →
      ∀ w : ColumnSpace (Λ.supercell l hl) (spectators M l),
      let S := Λ.supercell l hl
      let J := restoredFieldEnergy E η a D c
      ENNReal.ofReal (1 / 2) ≤ columnLaw S w {q | J q ≤ K * D ^ 3} →
      (∀ y : Phys, (∫⁻ q, ENNReal.ofReal
        ((1 + electronCount (torusBall S y 2) q) ^ 2) ∂columnLaw S w) ≤ ENNReal.ofReal A) →
      ∃ z : ColumnSpace S (spectators M l),
        let v := normalizeColumn z
        1 / 2 ≤ ‖z‖ ^ 2 ∧
        (∀ᵐ p ∂columnMeasure S (spectators M l),
          v p = (χ (J p.2.2 / (K * D ^ 3)) / ‖z‖) • w p) ∧
        (∫⁻ q, ENNReal.ofReal (electronCount (torusBall S c (2 * D + a)) q)
          ∂columnLaw S v) ≤ ENNReal.ofReal ((16000 * A) * D ^ 3) ∧
        ∀ ρ : Cell → ℝ, IsColumnDensity S v ρ →
          |(∫ x, ψ (D⁻¹ • (x - c)) * ρ (reducePosition S x)) -
            ((supercellCharge M l - 1) / S.vol) * (D ^ 3 * ∫ u, ψ u)| ≤ C * D ^ 2 := by
  obtain ⟨F, hF, hfield⟩ := spectatorField_le_of_restoredField M η hη hδ hsep haδ hK
  obtain ⟨C, hC, hneutral⟩ := column_neutrality η hη hψ hsupp hF
    (show 0 ≤ 16000 * A by positivity)
  refine ⟨C, hC, ?_⟩
  intro l hl E c D hD haD hfit w S J hgood hpatch
  have hD0 : 0 < D := by linarith
  obtain ⟨z, hz, hm, hv, hdom, hrest⟩ := exists_normalized_cutoff w J
    (restoredFieldEnergy_measurable E η a D c) (show 0 < K * D ^ 3 by positivity)
    χ hχ hbound hone hoff hgood
  have hf : (∫⁻ q, ENNReal.ofReal (localFieldEnergy S E.cell.green η c (closedBall 0 (2 * D)) q)
      ∂columnLaw S (normalizeColumn z)) ≤ ENNReal.ofReal (F * D ^ 3) := by
    refine (lintegral_mono_ae (hrest.mono fun q hq => ENNReal.ofReal_le_ofReal
      (hfield l hl E c D (2 * D) hD (by linarith) (by linarith [hη.radius_pos])
        (by linarith) hfit q hq))).trans_eq ?_
    rw [lintegral_const, columnLaw_univ, hv, one_pow, ENNReal.ofReal_one, mul_one]
  have hn := cutoff_count_le hdom hA hpatch c hD hη.radius_pos.le haD
  refine ⟨z, hm, ?_, hn, fun ρ hρ => ?_⟩
  · filter_upwards [Lp.coeFn_smul (‖z‖⁻¹ : ℝ) z, hz] with p hp hpz
    rw [normalizeColumn, hp, Pi.smul_apply, hpz, smul_smul, mul_comm (‖z‖⁻¹), ← div_eq_mul_inv]
  · exact hneutral M l hl E.cell.green_eq c D hD0 haD hfit (normalizeColumn z) ρ hv hρ hf hn

end ThermalCrystals.Ground.Transport
