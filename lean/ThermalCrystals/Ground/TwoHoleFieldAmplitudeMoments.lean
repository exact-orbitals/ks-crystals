module

public import ThermalCrystals.Ground.TwoHoleTailFieldEvenMoments

/-! The even moments of the field amplitude are uniformly bounded by the corresponding field moments
of the masked column. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff

namespace ThermalCrystals.Ground

open Interacting ColumnRegularity SpectatorSymbol

set_option maxHeartbeats 2200000 in
open GroundCell in
/-- Every positive even amplitude moment is bounded by the field moments of the same order. -/
theorem twoColumn_fieldAmplitude_even_moments {Λ : Lattice} (M : NeutralMotif Λ) {c R : Phys}
    (hne : c ≠ R) (depth : ℕ) (m : ℕ) (hm : 1 ≤ m) : ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
    ∃ a > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ (η : NeutralSmear) {r : ℝ}, GreenSmear r η.profile → r ≤ a →
    ∃ L : ℕ, ∃ ladder : ∀ l, L ≤ l → ∀ hl : 1 ≤ l,
      FieldTagLadder (Λ.supercell l hl) depth c R (a/2) a A,
    ∀ (b : ℝ) (j : Fin (depth+1)), (j:ℕ) + 2*m ≤ depth → ∀ r_obs : ℝ, 0 < r_obs → r_obs < a →
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ l (large : L ≤ l) (hl : 1 ≤ l) (Γ : GroundCell M l hl) (hn : 2 ≤ M.q*l^3)
      (_green : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green),
    ∫⁻ w, ENNReal.ofReal (Γ.twoHoleFieldFn η c R
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c))
          (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) R)) r_obs
          (fun i => (w.2.2.2.2 i).1)) ^ (2*m) *
        ENNReal.ofReal (twoHoleCountMajorant l (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (fun i => (w.2.2.2.2 i).1)) ^ b
      ∂Γ.twoColumnFieldMeasure hn ((ladder l large hl).cut j) (greenProjection (Λ.supercell l hl) c)
          (greenProjection (Λ.supercell l hl) R) (fieldLadderRadius δ j/l) ≤ C := by
  obtain ⟨δ₀, h₀, main⟩ := GroundCell.twoColumn_field_moments M hne depth
  refine ⟨δ₀, h₀, ?_⟩
  intro δ hδ small
  obtain ⟨a, ha, A, hA, rest⟩ := main δ hδ small
  refine ⟨a, ha, A, hA, ?_⟩
  intro η r hr ra
  obtain ⟨L, lad, mom⟩ := rest η hr ra
  refine ⟨L, lad, ?_⟩
  intro b j hj r_obs hrpos hro
  obtain ⟨C₀, hC₀⟩ := mom 0 b j (by omega)
  obtain ⟨C₄, hC₄⟩ := mom (2*m) b j hj
  have fO : volume (closedBall c r_obs) < ⊤ := measure_closedBall_lt_top
  have fV : volume (closedBall R r_obs) < ⊤ := measure_closedBall_lt_top
  have qO : patchMomentCoeff m (closedBall c r_obs) < ⊤ := by
    unfold patchMomentCoeff
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  have qV : patchMomentCoeff m (closedBall R r_obs) < ⊤ := by
    unfold patchMomentCoeff
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top
  refine ⟨(3:ℝ≥0∞)^m * (C₀ : ℝ≥0∞) +
    ((3:ℝ≥0∞)^m * patchMomentCoeff m (closedBall c r_obs)) * (3 * ((C₄ : ℝ≥0∞) * volume (closedBall c r_obs))) +
    ((3:ℝ≥0∞)^m * patchMomentCoeff m (closedBall R r_obs)) * (3 * ((C₄ : ℝ≥0∞) * volume (closedBall R r_obs))), ?_, ?_⟩
  · have h0 : (C₀ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    have h4 : (C₄ : ℝ≥0∞) < ⊤ := ENNReal.coe_lt_top
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) h0, ?_⟩, ?_⟩
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) qO)
        (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top h4 fO))
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) qV)
        (ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top h4 fV))
  intro l large hl Γ hn green
  let S := Λ.supercell l hl
  let n := M.q * l ^ 3 - 2
  have hG : IsPeriodicGreen S Γ.cell.green := Γ.cell.green_eq
  let μ := Γ.twoColumnFieldMeasure hn ((lad l large hl).cut j) (greenProjection S c)
    (greenProjection S R) (fieldLadderRadius δ j/l)
  have : SFinite μ := by
    dsimp only [μ, GroundCell.twoColumnFieldMeasure, maskedColumnMeasure]; infer_instance
  let Ω := Euclid 6 × TwoColumnIndex n
  have mcfg : Measurable fun w : Ω => w.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let sW := fun w : Ω => ENNReal.ofReal (twoHoleCountMajorant l (greenProjection S c)
    (greenProjection S R) (fun i => (w.2.2.2.2 i).1)) ^ b
  have msW : Measurable sW :=
    (((SpectatorSymbol.rep S _ (SpectatorSymbol.countSmooth S l (greenProjection S c)
      (greenProjection S R) n)).continuous.measurable.comp mcfg).ennreal_ofReal).pow_const b
  let ion := fun site : Phys => twoHoleRestoredIonic M l hl Γ.cell.green η site
    (twoHoleSiteCharge M l hl (greenProjection S site))
  have cion (site : Phys) : Continuous (ion site) :=
    (twoHoleRestoredIonic_smooth M hl hG η hr site _).continuous
  let F := fun (site : Phys) (k : Fin 3) (t : Phys) (w : Ω) =>
    fieldComponent S Γ.cell.green η (ion site) t k (fun i => (w.2.2.2.2 i).1)
  have Fc (site : Phys) (k : Fin 3) (w : Ω) : Continuous fun t => F site k t w :=
    GroundCell.fieldComponent_continuous_obs hG η (cion site) k w.2.2.2.2
  have Fm (site : Phys) (k : Fin 3) : Measurable (Function.uncurry (F site k)) :=
    GroundCell.fieldComponent_measurable_obs hG η (cion site) k mcfg
  have hF (site : Phys) (hs : site = c ∨ site = R) (k : Fin 3) :
      ∀ t ∈ closedBall site r_obs,
        ∫⁻ w, ENNReal.ofReal (fieldBracket (F site k t w)) ^ (2*m) * sW w ∂μ ≤ (C₄ : ℝ≥0∞) := by
    intro t ht
    have hv : ‖t - site‖ < a := by
      rw [← dist_eq_norm]; exact (mem_closedBall.mp ht).trans_lt hro
    have H := hC₄ l large hl Γ hn green site (t - site) hs hv k
    simpa only [F, ion, S, GroundCell.restoredFieldSymbol_sub_apply] using H
  have h0 : ∫⁻ w, sW w ∂μ ≤ (C₀ : ℝ≥0∞) := by
    have H := hC₀ l large hl Γ hn green c 0 (Or.inl rfl) (by simpa using ha) 0
    simpa only [pow_zero, one_mul] using H
  have amp (w : Ω) : Γ.twoHoleFieldFn η c R
      (twoHoleSiteCharge M l hl (greenProjection S c))
      (twoHoleSiteCharge M l hl (greenProjection S R)) r_obs (fun i => (w.2.2.2.2 i).1) =
      Real.sqrt (1 + ((∫ t in closedBall c r_obs, ∑ k, (F c k t w) ^ 2) +
        ∫ t in closedBall R r_obs, ∑ k, (F R k t w) ^ 2)) := by
    rw [← GroundCell.twoHoleFieldFn_sq, Real.sqrt_sq ((zero_le_one).trans (Γ.one_le_twoHoleFieldFn ..))]
  have posO : volume (closedBall c r_obs) ≠ 0 :=
    (lt_of_lt_of_le (measure_ball_pos volume c hrpos)
      (measure_mono ball_subset_closedBall)).ne'
  have posV : volume (closedBall R r_obs) ≠ 0 :=
    (lt_of_lt_of_le (measure_ball_pos volume R hrpos)
      (measure_mono ball_subset_closedBall)).ne'
  have key := amplitude_even_moment_le m hm μ (isCompact_closedBall c r_obs)
    (isCompact_closedBall R r_obs) posO posV
    (F c) (F R) (Fc c) (Fc R) sW msW (Fm c) (Fm R) C₀ C₄ h0 (hF c (Or.inl rfl)) (hF R (Or.inr rfl))
  simp only [← amp] at key
  exact key

end ThermalCrystals.Ground
