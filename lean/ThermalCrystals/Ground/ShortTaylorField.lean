import ThermalCrystals.Ground.OriginPairField

/-! Joint limits of the physical pair coefficients in the degree-lowering rows. -/
noncomputable section
set_option autoImplicit false
open Metric Filter
open scoped Topology
namespace ThermalCrystals.Ground.CFinalGDRetained
open PhysicalBoundary Transport
variable {Λ : Lattice} {M : NeutralMotif Λ} {c : Phys} (T : CFinalGDRetained M c)
local notation "R" => crystalNucleus M T.p
local notation "S(" j ")" => Λ.supercell (T.seq.size j) (T.seq.size_pos j)

/-- Select all coordinates together and retract the limit onto the closed chart. -/
private theorem select_pair_coeffs {I : Type} [Fintype I] {L C : ℝ}
    (hL : 0 < L) (nn : 0 ≤ C) (F : ℕ → Phys → I → ℝ)
    (bound : ∀ n y, ‖y‖ ≤ L → ∀ i, |F n y i| ≤ C)
    (lip : ∀ n y z, ‖y‖ ≤ L → ‖z‖ ≤ L → ∀ i, |F n y i - F n z i| ≤ C * ‖y - z‖) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ H : I → Phys → ℂ,
      (∀ i, Continuous (H i)) ∧
      (∀ i y, ‖H i y - H i 0‖ ≤ C * ‖y‖) ∧
      (∀ i y, ‖y‖ ≤ L → Tendsto (fun n => (F (ν n) y i : ℂ)) atTop (𝓝 (H i y))) := by
  have cap : ∀ n, ∀ y ∈ closedBall (0 : Phys) L, F n y ∈ closedBall 0 C := by
    intro n y hy
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg nn).2 fun i => ?_)
    rw [Real.norm_eq_abs]
    exact bound n y (mem_closedBall_zero_iff.1 hy) i
  have step : ∀ n, ∀ y ∈ closedBall (0 : Phys) L, ∀ z ∈ closedBall (0 : Phys) L,
      dist (F n y) (F n z) ≤ C * dist y z := by
    intro n y hy z hz
    refine (dist_pi_le_iff (mul_nonneg nn dist_nonneg)).2 fun i => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact lip n y z (mem_closedBall_zero_iff.1 hy) (mem_closedBall_zero_iff.1 hz) i
  obtain ⟨ν,hν,g,hg,conv⟩ := exists_subseq_tendsto_of_equicontinuousOn
    (isCompact_closedBall (0 : Phys) L) (isCompact_closedBall _ C) F
    (equicontinuousOn_of_dist_le F step) cap
  have proj (i : I) (y : Phys) (hy : ‖y‖ ≤ L) :
      Tendsto (fun n => F (ν n) y i) atTop (𝓝 (g y i)) :=
    ((continuous_apply i).tendsto (g y)).comp (conv y (mem_closedBall_zero_iff.2 hy))
  have zero : ‖(0 : Phys)‖ ≤ L := by simpa using hL.le
  refine ⟨ν,hν,fun i y => (g (ballRetract L y) i : ℂ),?_,?_,?_⟩
  · intro i
    exact Complex.continuous_ofReal.comp (((continuous_apply i).comp_continuousOn hg).comp_continuous
      (continuous_ballRetract hL) fun y => mem_closedBall_zero_iff.2 (norm_ballRetract_le hL y))
  · intro i y
    dsimp only
    rw [ballRetract_of_norm_le hL zero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hy := norm_ballRetract_le hL y
    refine le_of_tendsto' ((proj i _ hy).sub (proj i 0 zero)).abs fun n => ?_
    have h := lip (ν n) _ 0 hy zero i
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_ballRetract_le_norm hL y) nn)
  · intro i y hy
    dsimp only
    rw [ballRetract_of_norm_le hL hy]
    exact (Complex.continuous_ofReal.tendsto _).comp (proj i y hy)

/-- The volume threshold works simultaneously for every degree and component.
The extra derivative gives the two-point estimate used in both tested rows. -/
theorem lower_pair_bounds (m : ℕ) (green : T.TestGreen) {φ : ℕ → ℕ} (mono : StrictMono φ)
    {L : ℝ} (cut : L < ‖R-c‖ / 2) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, 1 ≤ j → j ≤ m →
      ∀ (ι : Fin j → Fin 3) (y : Phys), ‖y‖ ≤ L →
        let g := fun w => pairCoeff (S(φ n).lift (green (φ n)).value) (R-c) w j ι
        |g y| ≤ C ∧ ∀ z : Phys, ‖z‖ ≤ L → |g y - g z| ≤ C * ‖y - z‖ := by
  have ne : R-c ≠ 0 := sub_ne_zero.mpr T.pair.ne_centre
  obtain ⟨N,C,nn,bound⟩ := pairLift_bounds theoremJ_pairDeriv_bounded_of_m6 Λ ne (m + 1)
  have sizes : Tendsto (fun n => T.seq.size (φ n)) atTop atTop :=
    T.seq.size_tendsto.comp mono.tendsto_atTop
  refine ⟨C,nn,?_⟩
  filter_upwards [sizes.eventually_ge_atTop N] with n hn
  intro j h1 hq ι y hy
  let F := S(φ n).lift (green (φ n)).value
  have deriv := bound _ (T.seq.size_pos (φ n)) hn (T.seq.ensemble (φ n)).cell.green_eq
    (green (φ n))
  refine ⟨?_, fun z hz => ?_⟩
  · have d := deriv j h1 (hq.trans (Nat.le_succ _))
    exact pairCoeff_le (L := F) (v₀ := R-c) (ρ := ‖R-c‖ / 2) (j := j) (Nat.ne_of_gt h1)
      (fun w hw => (d w hw).1) (fun w hw => (d w hw).2) (hy.trans_lt cut) ι
  · have d := deriv (j + 1) (Nat.succ_pos _) (Nat.succ_le_succ hq)
    exact pairCoeff_sub_le (L := F) (v₀ := R-c) (ρ := ‖R-c‖ / 2) (j := j) (Nat.ne_of_gt h1)
      (fun w hw => by exact_mod_cast (d w hw).1) (fun w hw => (d w hw).2)
      (hy.trans_lt cut) (hz.trans_lt cut) ι

end ThermalCrystals.Ground.CFinalGDRetained
