import ThermalCrystals.Ground.TheoremJTagMultCentre

/-! # (C6-mult): all centre coefficients below a given order

The one-tag increment vanishes at the centre, and each of its derivatives of positive order at
the centre is an average of the restored field against a derivative of the smear `κ`
(`oneTag_centreCoeff_le`). Summing the bounds over the orders below `K` gives one bound for all
of them. -/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_zero from ThermalCrystals.GreenLocalRepresentative

/-- The one-tag increment vanishes at the centre. -/
theorem twoHoleOneTagIncrement_zero {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (X : Cell) {n : ℕ}
    (q : SectorConfig n) : twoHoleOneTagIncrement M l hl g X 0 q = 0 := by
  simp only [twoHoleOneTagIncrement, greenProjection_zero, add_zero, sub_self, mul_zero]

/-- **Centre coefficients below order `K`.** Under the hypotheses of the kernel formula, every
derivative of order `k < K` of the one-tag increment at the centre is at most
`∑_{d < K} B_d (|B_r| + A) / 2`, where `B_d` bounds the `d`-th derivative of the smear `κ` and `A`
bounds the `L²` mass of the restored field on `closedBall c r_obs`. -/
theorem oneTag_centreCoeffs_le {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l)
    {G : Cell → ℝ} (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (η : NeutralSmear) {ρ r : ℝ} (hη : GreenSmear ρ η.profile) {κ : Phys → ℝ}
    (hκ : GreenSmear r κ) (rρ : r ≤ ρ) {n : ℕ} (hN : M.q * l ^ 3 = n + 2)
    (c R : Phys) {a t D : ℝ} (rt : r < t) (fit : ‖toCoordCLM Λ‖ * (t + ρ) < 2 * a)
    (sep : ∀ p, crystalNucleus M p = c ∨ D ≤ ‖c - crystalNucleus M p‖) (clear : t + ρ ≤ D)
    (inj : max t ρ < greenInjectivityRadius (Λ.supercell l hl)) (p : ColumnIndex' n)
    (one : twoHoleSymbol (greenProjection (Λ.supercell l hl) c)
      (greenProjection (Λ.supercell l hl) R) (a / (l : ℝ)) n p = 1)
    (K : ℕ) {B : ℕ → ℝ} (hB0 : ∀ d, 0 ≤ B d) (hB : ∀ d z, ‖iteratedFDeriv ℝ d κ z‖ ≤ B d)
    {r_obs A : ℝ} (hr : r ≤ r_obs)
    (hA : ∫ s in closedBall c r_obs,
        ‖twoHoleRestoredIonic M l hl G η c
            (twoHoleSiteCharge M l hl (greenProjection (Λ.supercell l hl) c)) s +
          neutralField (Λ.supercell l hl) G η (List.ofFn fun i => (-1, (p.2.2.2 i).1))
            (greenProjection (Λ.supercell l hl) s)‖ ^ 2 ≤ A) :
    ∀ k < K, ‖iteratedFDeriv ℝ k (fun x => twoHoleOneTagIncrement M l hl g
        (greenProjection (Λ.supercell l hl) c) x p.2.2.2) 0‖ ≤
      ∑ d ∈ Finset.range K, B d * ((volume (closedBall (0 : Phys) r)).toReal + A) / 2 := by
  have hA0 : 0 ≤ A := le_trans (setIntegral_nonneg measurableSet_closedBall
    fun s _ => sq_nonneg _) hA
  have hvol : 0 ≤ (volume (closedBall (0 : Phys) r)).toReal := ENNReal.toReal_nonneg
  have term (d : ℕ) : 0 ≤ B d * ((volume (closedBall (0 : Phys) r)).toReal + A) / 2 := by
    have := hB0 d; positivity
  intro k hk
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero, twoHoleOneTagIncrement_zero, norm_zero]
    exact Finset.sum_nonneg fun d _ => term d
  | succ d =>
    refine (oneTag_centreCoeff_le M l hl hG g η hη hκ rρ hN c R rt fit sep clear inj p one d
      (hB0 d) (hB d) hr hA).trans ?_
    exact Finset.single_le_sum (fun d _ => term d) (Finset.mem_range.mpr (by omega))

end ThermalCrystals.Ground
