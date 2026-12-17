import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.FieldWeightedJetStatements
import ThermalCrystals.GibbsCountMoment
import ThermalCrystals.SharedTaggedHessianCoulombTerm

/-!
# Toward the GT producer (patch-moment inputs from 1H (2))

Pieces of `JetPatchMomentInputs` for the 1H masked trace that follow from 1H Statement (2)
alone:

* `isHoleSpectatorResidual_of_oneHole`: the 1H residual structure is the Layer A one;
* `jetHasHole_mono`: a hole of radius `r` is a hole of every smaller radius.

The field patch needs an admissible smear of small radius, which 1H (2) does not provide;
it is not attempted here.
-/

noncomputable section

namespace ThermalCrystals.Ground

open PhysicalBoundary FieldWeightedJets

/-- The 1H global hole-spectator residual is the Layer A residual. -/
theorem isHoleSpectatorResidual_of_oneHole {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ}
    {hl : 1 ≤ l} {E : GroundCell M l hl} {c : Phys}
    {z R_res : ColumnSpace (Λ.supercell l hl) (spectators M l)}
    (h : IsOneHoleSpectatorResidual E c z R_res) : IsHoleSpectatorResidual E c z R_res :=
  ⟨h.opDomain, h.slice_residual⟩

/-- A hole of radius `r` is a hole of every radius `r' ≤ r`. -/
theorem jetHasHole_mono {S : Lattice} {n : ℕ} {c : Phys} {r r' : ℝ} (hr : r' ≤ r)
    {v : ColumnSpace S n} (h : JetHasHole S c r v) : JetHasHole S c r' v := by
  filter_upwards [h] with p hp hne
  have h0 := hp hne
  have hsub : radialCoreBall S c r' ⊆ radialCoreBall S c r :=
    Set.image_mono (Metric.closedBall_subset_closedBall hr)
  classical
  unfold taggedCount regionTagCount at h0 ⊢
  have h0' := Nat.cast_eq_zero.mp h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0'
  rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun a _ ha => h0' (Finset.mem_univ a) (hsub ha)

/-- `toCoord` is additive. -/
theorem toCoord_add_cfinal (S : Lattice) (x y : Phys) :
    toCoord S (x + y) = toCoord S x + toCoord S y := by
  change S.A⁻¹.mulVec ((fun i => x i) + (fun i => y i)) = _
  rw [Matrix.mulVec_add]
  rfl

/-- Field energy on a translated ball is the field energy of the translated potential. -/
theorem fieldEnergy_closedBall_translate (v₀ : Phys) (b : ℝ) (φ : Phys → ℝ) :
    WardShell.fieldEnergy (Metric.closedBall v₀ b) φ =
      WardShell.fieldEnergy (Metric.closedBall 0 b) (fun t => φ (v₀ + t)) := by
  unfold WardShell.fieldEnergy
  have hgrad : ∀ t, gradient (fun t => φ (v₀ + t)) t = gradient φ (v₀ + t) := by
    intro t
    simp only [gradient, fderiv_comp_add_left]
  simp_rw [hgrad]
  have hpre : (fun t : Phys => v₀ + t) ⁻¹' Metric.closedBall v₀ b = Metric.closedBall 0 b := by
    ext t
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [← hpre]
  exact ((MeasureTheory.measurePreserving_add_left MeasureTheory.volume v₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft v₀) _ _).symm

/-- The smeared chart at `c`, read at `v₀ + t`, is the smeared chart at `c + v₀`, read at `t`. -/
theorem smearChart_translate (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (c v₀ t : Phys) :
    smearChart S G η X (toCoord S c) (v₀ + t) = smearChart S G η X (toCoord S (c + v₀)) t := by
  unfold smearChart
  rw [toCoord_add_cfinal, toCoord_add_cfinal, add_assoc]

/-- **The y_fld bridge.** The restored field on the patch `closedBall v₀ b` in the chart at `c`
equals the field on `closedBall 0 b` in the chart at `c + v₀`. -/
theorem fieldEnergy_smearChart_patch (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (c v₀ : Phys) (b : ℝ) :
    WardShell.fieldEnergy (Metric.closedBall v₀ b) (smearChart S G η X (toCoord S c)) =
      WardShell.fieldEnergy (Metric.closedBall 0 b) (smearChart S G η X (toCoord S (c + v₀))) := by
  rw [fieldEnergy_closedBall_translate]
  simp_rw [smearChart_translate]

/-- The squared `L²` norm of a column is the integral of the squared pointwise norm. -/
theorem integral_norm_sq_column {S : Lattice} {n : ℕ} (z : ColumnSpace S n) :
    ∫ w, ‖z w‖ ^ 2 ∂columnMeasure S n = ‖z‖ ^ 2 := by
  have h := norm_sq_toLp (MeasureTheory.Lp.memLp z)
  rw [MeasureTheory.Lp.toLp_coeFn] at h
  exact h.symm

theorem integrable_norm_sq_column {S : Lattice} {n : ℕ} (z : ColumnSpace S n) :
    MeasureTheory.Integrable (fun w => ‖z w‖ ^ 2) (columnMeasure S n) :=
  (MeasureTheory.memLp_two_iff_integrable_sq_norm (MeasureTheory.Lp.aestronglyMeasurable z)).mp (MeasureTheory.Lp.memLp z)

/-- At a fixed size the count weight is bounded by the spectator count: the patch moment of any
power is at most `(1 + n) ^ p ‖z‖²`, and it is integrable. -/
theorem patchCountMoment_le_card {S : Lattice} {n : ℕ} (z : ColumnSpace S n) (y₀ : Phys)
    (b : ℝ) (p : ℕ) :
    MeasureTheory.Integrable
        (fun w => (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p * ‖z w‖ ^ 2)
        (columnMeasure S n) ∧
      ∫ w, (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p * ‖z w‖ ^ 2
          ∂columnMeasure S n ≤ (1 + n) ^ p * ‖z‖ ^ 2 := by
  have hmeas : Measurable fun w : ColumnIndex n =>
      (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p :=
    ((measurable_const.add ((measurable_taggedCount (measurableSet_radialCoreBall S y₀ b)).comp
      (measurable_snd.comp measurable_snd)))).pow_const p
  have hw : ∀ w : ColumnIndex n, 0 ≤ (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p ∧
      (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p ≤ (1 + n) ^ p := by
    intro w
    obtain ⟨h0, h1⟩ := taggedCount_le (radialCoreBall S y₀ b) w.2.2
    exact ⟨by positivity, pow_le_pow_left₀ (by linarith) (by linarith) p⟩
  have hint : MeasureTheory.Integrable
      (fun w => (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p * ‖z w‖ ^ 2)
      (columnMeasure S n) := by
    refine ((integrable_norm_sq_column z).const_mul ((1 + n : ℝ) ^ p)).mono
      (hmeas.aestronglyMeasurable.mul (integrable_norm_sq_column z).1) ?_
    refine MeasureTheory.ae_of_all _ fun w => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hw w).1 (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hw w).2 (sq_nonneg _)
  refine ⟨hint, ?_⟩
  rw [← integral_norm_sq_column z, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono hint
    ((integrable_norm_sq_column z).const_mul _) fun w => ?_
  exact mul_le_mul_of_nonneg_right (hw w).2 (sq_nonneg _)

/-- A patch moment of power `p` is at most the moment of power `2 p`. -/
theorem patchCountMoment_le_double {S : Lattice} {n : ℕ} (z : ColumnSpace S n) (y₀ : Phys)
    (b : ℝ) (p : ℕ) :
    ∫ w, (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ p * ‖z w‖ ^ 2
        ∂columnMeasure S n ≤
      ∫ w, (1 + taggedCount (radialCoreBall S y₀ b) w.2.2 : ℝ) ^ (2 * p) * ‖z w‖ ^ 2
        ∂columnMeasure S n := by
  refine MeasureTheory.integral_mono (patchCountMoment_le_card z y₀ b p).1
    (patchCountMoment_le_card z y₀ b (2 * p)).1 fun w => ?_
  obtain ⟨h0, -⟩ := taggedCount_le (radialCoreBall S y₀ b) w.2.2
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) (sq_nonneg _)

/-- **Count moments of every power at one size threshold** for the 1H masked trace, from the
per-power count clause of 1H (2) and the mass bound. Below the per-power threshold the weight is
bounded by the spectator count. -/
theorem cfinal_patchCount_uniform {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) (Z δ : ℝ)
    (k : ℕ) (L₀ : ℕ) (C_K4 : ℝ)
    (hmass : ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)),
      ‖oneHoleMaskedTrace E c Z δ k a‖ ^ 2 ≤ C_K4)
    (b : ℝ)
    (hcnt : ∀ m_cnt : ℕ, ∃ (C_cnt : ℝ) (L_cnt : ℕ), 0 ≤ C_cnt ∧ L₀ ≤ L_cnt ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L_cnt ≤ l →
        ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1)) (y : Phys),
          ∫ w, (1 + taggedCount (radialCoreBall (Λ.supercell l hl) y b) w.2.2 : ℝ) ^ (2 * m_cnt) *
              ‖oneHoleMaskedTrace E c Z δ k a w‖ ^ 2
            ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤ C_cnt) :
    ∃ C : ℕ → ℝ, (∀ p, 0 ≤ C p) ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (a : Fin (2 * k + 1))
        (p : ℕ) (y : Phys),
        ∫ w, (1 + taggedCount (radialCoreBall (Λ.supercell l hl) y b) w.2.2 : ℝ) ^ p *
            ‖oneHoleMaskedTrace E c Z δ k a w‖ ^ 2
          ∂columnMeasure (Λ.supercell l hl) (spectators M l) ≤ C p := by
  choose C_cnt L_cnt hC0 _ hbound using hcnt
  refine ⟨fun p => max (C_cnt p) ((1 + (M.q * L_cnt p ^ 3 : ℕ)) ^ p * C_K4),
    fun p => le_max_of_le_left (hC0 p), fun l hl hl₀ E a p y => ?_⟩
  by_cases hlarge : L_cnt p ≤ l
  · exact ((patchCountMoment_le_double _ y b p).trans
      (hbound p l hl hlarge E a y)).trans (le_max_left _ _)
  · refine ((patchCountMoment_le_card _ y b p).2.trans ?_).trans (le_max_right _ _)
    have hn : (spectators M l : ℝ) ≤ (M.q * L_cnt p ^ 3 : ℕ) := by
      have : spectators M l ≤ M.q * L_cnt p ^ 3 := by
        unfold spectators
        have := Nat.mul_le_mul_left M.q (Nat.pow_le_pow_left (le_of_lt (not_le.mp hlarge)) 3)
        omega
      exact_mod_cast this
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) p) (hmass l hl hl₀ E a)
      (sq_nonneg _) (by positivity)

end ThermalCrystals.Ground
