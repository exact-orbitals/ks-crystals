import ThermalCrystals.Ground.G2TopLowerOperator
import ThermalCrystals.Ground.TheoremJBSourcePhysPair
import ThermalCrystals.Ground.TheoremJPairDerivBridge

/-! # Cell-uniform bounds for the receiver of every lower first lift -/

noncomputable section
open MeasureTheory Set Metric
open scoped ContDiff

namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

private def lowerReceiverCost (κ : Phys → ℝ) (a C : ℝ) :
    (j : ℕ) → (Fin j → Fin 3) → ℝ
  | 0, _ => 0
  | d+1, ι => g2LowerKernelL2 κ a d ι / (d+1).factorial + C / (d+1).factorial

private theorem lowerReceiverCost_nonneg (κ : Phys → ℝ) (a : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (j : ℕ) (ι : Fin j → Fin 3) : 0 ≤ lowerReceiverCost κ a C j ι := by
  cases j with
  | zero => exact le_rfl
  | succ d =>
    simp only [lowerReceiverCost, g2LowerKernelL2]
    positivity

/-- One smear threshold works at every first-lift observation radius.
The cost for word ι of order j = k - e precedes the cell, its Green
representative and the harmonic index. The receiver is the literal
factor in the lower slot on the full first-lift y chart. -/
theorem g2_top_lower_receiver {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys)
    (p_R : (_ : M.Site) × (Fin 3 → ℤ)) {r₀ s₀ : ℝ}
    (data : TwoHoleCentreData M c p_R r₀ s₀) (m₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (s o : ℝ), 0 < s → s ≤ s₀ → 0 < o →
    ∀ (η : NeutralSmear) {ρ : ℝ}, GreenSmear ρ η.profile → ρ ≤ ρ₀ →
    ∃ L₀ : ℕ, ∃ D : (j : ℕ) → (Fin j → Fin 3) → ℝ,
      (∀ j ι, 0 ≤ D j ι) ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l →
      ∀ (E : GroundCell M l hl) (hN : 2 ≤ M.q * l ^ 3)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green)
        (j : ℕ), 0 < j → j ≤ m₀ → ∀ (ι : Fin j → Fin 3),
        let R := crystalNucleus M p_R
        let ζ : ℝ := M.charge p_R.1
        let O := fun y => (E.g2TopFactor η c R (centreCharge M c) ζ (o+ρ) δ
          (g1CartesianCoeff (fun x => E.firstTagSymbol hN g c R (δ/2) x y) j ι)).restrictScalars ℝ
        AEStronglyMeasurable O ((volume : Measure Phys).restrict (ball 0 s)) ∧
          ∀ᵐ y ∂(volume : Measure Phys).restrict (ball 0 s), ‖O y‖ ≤ D j ι := by
  let R := crystalNucleus M p_R
  let ζ : ℝ := M.charge p_R.1
  let K := ‖toCoordCLM Λ‖
  have hK : 0 ≤ K := norm_nonneg _
  have hr := data.r₀_pos
  have hi : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  let t := min (2*r₀) (min (δ/(2*(K+1))) (greenInjectivityRadius Λ / 2))
  have ht : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have htK : t * (2*(K+1)) ≤ δ := (le_div_iff₀ (by positivity : 0 < 2*(K+1))).mp
    ((min_le_right _ _).trans (min_le_left _ _))
  have hti : t ≤ greenInjectivityRadius Λ / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have he : 4*s₀ < ‖R-c‖ := by
    have hnot : c ∉ closedBall R (4*s₀) :=
      fun h => Set.disjoint_left.mp data.disjoint_balls (mem_closedBall_self (by positivity)) h
    rw [← dist_eq_norm, dist_comm]
    exact lt_of_not_ge (fun h => hnot (mem_closedBall.mpr h))
  have hne : R-c ≠ 0 := sub_ne_zero.mpr data.ne_centre
  obtain ⟨L₀,C,hc,pairs⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ hne (m₀+2)
  refine ⟨t,ht,?_⟩
  intro s o hs hs₀ ho η ρ hη hρ
  obtain ⟨κ,hκ⟩ := exists_greenSmear (half_pos hη.radius_pos)
  have fit : ‖toCoordCLM Λ‖ * (t+ρ) < 2*(δ/2) := by
    have h := mul_le_mul_of_nonneg_left (show t+ρ ≤ 2*t by linarith only [hρ]) hK
    change K * (t+ρ) < 2*(δ/2)
    linarith only [h, htK, ht]
  have htr : t ≤ 2*r₀ := min_le_left _ _
  have clear : t+ρ ≤ 4*r₀ := by linarith only [hρ, htr]
  have hsep : 2*s ≤ ‖R-c‖/2 := by linarith only [hs₀, he]
  refine ⟨L₀, lowerReceiverCost κ (ρ/2) C, lowerReceiverCost_nonneg κ _ hc, ?_⟩
  intro l hl hl₀ E hN g j hj hjm ι
  have inj : max t ρ < greenInjectivityRadius (Λ.supercell l hl) := by
    rw [max_eq_left hρ, BlobBudget.window_supercell_injectivity Λ l hl]
    exact (hti.trans_lt (half_lt_self hi)).trans_le
      (le_mul_of_one_le_left hi.le (by exact_mod_cast hl))
  have hpair := pairs l hl hl₀ E.cell.green_eq g
  obtain ⟨bound, _, cont, _⟩ := pairData_of_bounds (N := m₀) hpair hs hsep
  cases j with
  | zero => exact (Nat.lt_irrefl 0 hj).elim
  | succ d =>
    have hp (y : Phys) (hy : y ∈ ball (0 : Phys) s) :
        ContDiffAt ℝ (d+1 : ℕ) ((Λ.supercell l hl).lift g.value) (R-c+y) := by
      have hw : R-c+y ∈ ball (R-c) (‖R-c‖/2) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (mem_ball_zero_iff.mp hy).trans_le (by linarith only [hsep, hs])
      exact (hpair (d+1) hj (by omega) _ hw).1
    exact E.g2_top_lower_operator hN g η hη hκ c R ζ ho hρ fit data.sep_c clear inj d ι hc hp
      (cont (d+1) hj hjm ι)
      (fun y hy => bound (d+1) hj hjm ι y (mem_ball_zero_iff.mp hy).le)

end ThermalCrystals.Ground
