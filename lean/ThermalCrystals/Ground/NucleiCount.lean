module

public import ThermalCrystals.Ground.TransportContactKernel
public import ThermalCrystals.Ground.TransportNuclearPotential
public import ThermalCrystals.KatoLp

/-!
# The number of crystal nuclei near a point

The number of nuclei of the crystal within a given radius of a point grows at most like the cube of
the radius, by a packing bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

variable {Λ : Lattice}

/-! ## Counting crystal nuclei in a ball -/

private theorem crystalNucleus_sub (M : NeutralMotif Λ) (s : M.Site) (n m : Fin 3 → ℤ) :
    crystalNucleus M ⟨s, n⟩ - crystalNucleus M ⟨s, m⟩ = greenLatticeVector Λ (n - m) := by
  have hv : (fun i => (((n - m) i : ℤ) : ℝ)) = (fun i => (n i : ℝ)) - fun i => (m i : ℝ) := by
    funext i
    simp
  have h : greenLatticeVector Λ (n - m) = greenLatticeVector Λ n - greenLatticeVector Λ m := by
    simp only [greenLatticeVector, hv, fromCoord, Matrix.mulVec_sub]
    rfl
  rw [h]
  change M.site s + greenLatticeVector Λ n - (M.site s + greenLatticeVector Λ m) = _
  abel

/-- **Packing bound.** For one motif site, the number of crystal nuclei in the closed ball of
radius `R` about any point is at most `((R + r)/r)³`, with `r` the injectivity radius of the
lattice: the balls of radius `r` about the nuclei are disjoint. -/
private theorem site_count_ball_le (M : NeutralMotif Λ) (s : M.Site) (c : Phys) {R : ℝ}
    (hR : 0 ≤ R) :
    ∑' n : Fin 3 → ℤ, (closedBall c R).indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M ⟨s, n⟩) ≤
      ENNReal.ofReal (((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
  classical
  have hri : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  let A : (Fin 3 → ℤ) → Set Phys := fun n =>
    if crystalNucleus M ⟨s, n⟩ ∈ closedBall c R then
      ball (crystalNucleus M ⟨s, n⟩) (greenInjectivityRadius Λ) else ∅
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro n m hnm
    simp only [Function.onFun, A]
    split_ifs with h1 h2
    · refine ball_disjoint_ball ?_
      rw [dist_eq_norm, crystalNucleus_sub]
      have := (greenInjectivityRadius_spec Λ).2.2 (n - m) (sub_ne_zero.mpr hnm)
      linarith
    all_goals simp
  have hmeas : ∀ n, MeasurableSet (A n) := fun n => by
    simp only [A]
    split_ifs
    · exact measurableSet_ball
    · exact MeasurableSet.empty
  have hsub : (⋃ n, A n) ⊆ ball c (R + greenInjectivityRadius Λ) := by
    refine iUnion_subset fun n => ?_
    simp only [A]
    split_ifs with h
    · intro x hx
      rw [mem_closedBall] at h
      rw [mem_ball] at hx ⊢
      calc dist x c ≤ dist x (crystalNucleus M ⟨s, n⟩) + dist (crystalNucleus M ⟨s, n⟩) c :=
            dist_triangle _ _ _
        _ < R + greenInjectivityRadius Λ := by linarith
    · exact empty_subset _
  have hvol : ∀ n, volume (A n) = (closedBall c R).indicator (1 : Phys → ℝ≥0∞)
      (crystalNucleus M ⟨s, n⟩) * volume (ball (0 : Phys) (greenInjectivityRadius Λ)) := by
    intro n
    simp only [A]
    split_ifs with h
    · rw [indicator_of_mem h, Pi.one_apply, one_mul, EuclideanSpace.volume_ball_fin_three,
        EuclideanSpace.volume_ball_fin_three]
    · rw [indicator_of_notMem h, zero_mul, measure_empty]
  have key : (∑' n, (closedBall c R).indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M ⟨s, n⟩)) *
      volume (ball (0 : Phys) (greenInjectivityRadius Λ)) ≤
        volume (ball c (R + greenInjectivityRadius Λ)) := by
    rw [← ENNReal.tsum_mul_right, ← tsum_congr hvol, ← measure_iUnion hdisj hmeas]
    exact measure_mono hsub
  have hb0 : volume (ball (0 : Phys) (greenInjectivityRadius Λ)) ≠ 0 :=
    (measure_ball_pos volume 0 hri).ne'
  have hbt : volume (ball (0 : Phys) (greenInjectivityRadius Λ)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.mul_le_mul_iff_left hb0 hbt]
  refine key.trans (le_of_eq ?_)
  have e : ENNReal.ofReal (((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) *
      ENNReal.ofReal (greenInjectivityRadius Λ) ^ 3 =
        ENNReal.ofReal (R + greenInjectivityRadius Λ) ^ 3 := by
    rw [← ENNReal.ofReal_pow hri.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow (by positivity), div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hri.ne')]
  rw [EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_three, ← mul_assoc, e]

/-- The charge-weighted number of crystal nuclei in `N`. -/
def nucleiCount (M : NeutralMotif Λ) (N : Set Phys) : ℝ≥0∞ :=
  letI := M.fintypeSite
  ∑ s : M.Site, ENNReal.ofReal (M.charge s) *
    ∑' n : Fin 3 → ℤ, N.indicator (1 : Phys → ℝ≥0∞) (crystalNucleus M ⟨s, n⟩)

/-- The charge-weighted number of crystal nuclei in a closed ball of radius `R`. -/
theorem nucleiCount_ball_le (M : NeutralMotif Λ) (c : Phys) {R : ℝ} (hR : 0 ≤ R) :
    nucleiCount M (closedBall c R) ≤
      ENNReal.ofReal (M.q * ((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
  let _ := M.fintypeSite
  have hri : 0 < greenInjectivityRadius Λ := (greenInjectivityRadius_spec Λ).1
  calc nucleiCount M (closedBall c R)
      ≤ ∑ s : M.Site, ENNReal.ofReal (M.charge s) *
          ENNReal.ofReal (((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
        unfold nucleiCount
        gcongr with s
        exact site_count_ball_le M s c hR
    _ = ENNReal.ofReal (∑ s : M.Site, M.charge s *
          ((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun s _ => by
          have := M.charge_pos s
          positivity]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ENNReal.ofReal_mul (M.charge_pos s).le]
    _ = ENNReal.ofReal (M.q * ((R + greenInjectivityRadius Λ) / greenInjectivityRadius Λ) ^ 3) := by
        rw [← Finset.sum_mul, ← M.charge_sum]

end Transport

end ThermalCrystals.Ground
