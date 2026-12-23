module

public import ThermalCrystals.Ground.SpectatorNeutrality
public import ThermalCrystals.Ground.ColumnLaw

/-! # Local neutrality of a normalized column -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground.Transport
open Interacting Spectator SmoothMultiplier LocalEnergy

/-- The expectation of a sum over the spectators of a continuous function supported in a ball that
embeds in the torus is the integral of the function against the density. -/
theorem chart_integral_columnDensity (S : Lattice) {n : ℕ} (v : ColumnSpace S n)
    {ρ : Cell → ℝ} (hρ : IsColumnDensity S v ρ) (c : Phys) {r : ℝ} (hfit : ChartFits S r)
    {χ : Phys → ℝ} (hχ : Continuous χ) (hs : ∀ u, 2 * r < ‖u‖ → χ u = 0) :
    (∫ q, ∑ i, χ (chartPoint S c (q i).1 - c) ∂columnLaw S v) =
      ∫ x, χ (x - c) * ρ (reducePosition S x) := by
  let f : Cell → ℝ := fun θ => χ (chartPoint S c θ - c)
  have hf : Measurable f := hχ.measurable.comp ((measurable_chartPoint S c).sub_const c)
  obtain ⟨B, hB⟩ := (cutoffSupport_compact hs).exists_bound_of_continuous hχ
  have hb : ∃ b, ∀ θ, |f θ| ≤ b := ⟨B, fun θ => by
    rw [← Real.norm_eq_abs]
    exact hB _⟩
  have hsum : Measurable (fun q : Fin n → Cell × Fin 2 => ∑ i, f (q i).1) :=
    Finset.measurable_sum _ fun i _ => hf.comp (measurable_fst.comp (measurable_pi_apply i))
  have hcell : (∫ q, ∑ i, f (q i).1 ∂columnLaw S v) =
      ∫ θ, f θ * ρ θ ∂cellMeasure S := by
    rw [hρ.2 f hf hb]
    have hpush : (∫ q, ∑ i, f (q i).1 ∂columnLaw S v) =
        ∫ p, ∑ i, f (p.2.2 i).1 ∂(columnMeasure S n).withDensity (fun p => ‖v p‖ₑ ^ 2) :=
      integral_map (measurable_snd.comp measurable_snd).aemeasurable hsum.aestronglyMeasurable
    rw [hpush, integral_withDensity_column]
  let T := hardyChartRegion S (centredChart S c)
  have hchart : MeasurePreserving (chartPoint S c) (cellMeasure S) (volume.restrict T) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  have hmap : (volume.restrict T).map (reducePosition S) = cellMeasure S := by
    have hid : reducePosition S ∘ chartPoint S c = id := funext (reducePosition_chartPoint S c)
    rw [← hchart.map_eq, Measure.map_map (measurable_reducePosition S) hchart.measurable, hid,
      Measure.map_id]
  have hm : AEStronglyMeasurable (fun θ => f θ * ρ θ) ((volume.restrict T).map (reducePosition S)) := by
    rw [hmap]
    exact hf.aestronglyMeasurable.mul hρ.1.aestronglyMeasurable
  have he := integral_map (measurable_reducePosition S).aemeasurable hm
  rw [hmap] at he
  refine hcell.trans (he.trans ?_)
  calc
    _ = ∫ x in T, χ (x - c) * ρ (reducePosition S x) := by
      refine setIntegral_congr_fun (measurableSet_chartRegion S c) fun x hx => ?_
      dsimp only [f]
      rw [chartPoint_reducePosition_of_mem S c hx]
    _ = _ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hfar : 2 * r < ‖x - c‖ := lt_of_not_ge fun h =>
        hx (closedBall_subset_chartRegion hfit c (mem_closedBall_iff_norm.mpr h))
      rw [hs _ hfar, zero_mul]

/-- The number of spectators is the nuclear charge of the supercell minus one. -/
theorem spectators_eq_charge_sub_one {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) :
    (spectators M l : ℝ) = supercellCharge M l - 1 := by
  let _ := M.fintypeSite
  have hs : supercellCharge M l = (l : ℝ) ^ 3 * M.q := by
    unfold supercellCharge
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, M.charge_sum]
    push_cast
    rfl
  have h : (M.q : ℝ) * (l : ℝ) ^ 3 = (spectators M l : ℝ) + 1 := by
    exact_mod_cast particles_succ M hl
  rw [hs, mul_comm, h]
  ring

set_option maxHeartbeats 600000 in
/-- The weighted mass of the density of a normalized column in a ball of radius `D` agrees with the
uniform background up to `C * D ^ 2`, if the field energy and the count in the ball of radius
`2 * D` are at most a constant times `D ^ 3`. -/
theorem column_neutrality (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile) {ψ : Phys → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsupp : ∀ u, ψ u ≠ 0 → 1 / 2 < ‖u‖ ∧ ‖u‖ < 1)
    {F N : ℝ} (hF0 : 0 ≤ F) (hN0 : 0 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
      {G : Cell → ℝ}, IsPeriodicGreen (Λ.supercell l hl) G →
      ∀ (c : Phys) (D : ℝ), 0 < D → a ≤ 2 * D → ChartFits (Λ.supercell l hl) (2 * D) →
      ∀ (v : ColumnSpace (Λ.supercell l hl) (spectators M l)) (ρ : Cell → ℝ), ‖v‖ = 1 →
        IsColumnDensity (Λ.supercell l hl) v ρ →
      (∫⁻ x, ENNReal.ofReal (CubePartition.fieldEnergy (closedBall 0 (2 * D))
        (smearChart (Λ.supercell l hl) G η (electronCharges x) (toCoord (Λ.supercell l hl) c)))
        ∂columnLaw (Λ.supercell l hl) v ≤ ENNReal.ofReal (F * D ^ 3)) →
      (∫⁻ x, ENNReal.ofReal (electronCount (torusBall (Λ.supercell l hl) c (2 * D + a)) x)
        ∂columnLaw (Λ.supercell l hl) v ≤ ENNReal.ofReal (N * D ^ 3)) →
      |(∫ x, ψ (D⁻¹ • (x - c)) * ρ (reducePosition (Λ.supercell l hl) x)) -
        ((supercellCharge M l - 1) / (Λ.supercell l hl).vol) * (D ^ 3 * ∫ u, ψ u)| ≤ C * D ^ 2 := by
  have hs : ∀ u, 2 < ‖u‖ → ψ u = 0 := by
    intro u hu
    by_contra hn
    linarith [(hsupp u hn).2]
  obtain ⟨C, hC, he⟩ := spectator_neutrality η hη hψ hs hF0 hN0
  refine ⟨C, hC, ?_⟩
  intro Λ M l hl G hG c D hD ha hfit v ρ hv hρ hF hN
  let S := Λ.supercell l hl
  let : IsProbabilityMeasure (columnLaw S v) := ⟨by
    rw [columnLaw_univ, hv, one_pow, ENNReal.ofReal_one]⟩
  have h := he S hG (columnLaw S v) c D (2 * D) hD hfit (by linarith) hF hN
  have ht := chart_integral_columnDensity S v hρ c hfit (comp_smul_contDiff hψ D).continuous
    (fun u hu => comp_smul_eq_zero hs hD u (by linarith))
  rw [ht, spectators_eq_charge_sub_one M l hl] at h
  exact h

end ThermalCrystals.Ground.Transport
