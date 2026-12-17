import ThermalCrystals.Ground.TheoremJTestedEqPointwise
import ThermalCrystals.Ground.TheoremJTestedEqFormSliceAe

/-! # The cut first-tag increment acting on the chart column

The cut first-tag increment `B(x, y)` of the tested equation is a spectator multiplier that
depends continuously on the tag displacements, in operator norm, on the smooth range of the
compact-exterior multiplier. Applied to the chart column it gives a locally integrable
section on the chart ball. This makes the B-source of (I-eq) a genuine Bochner integral. -/

noncomputable section
open MeasureTheory Set Metric
open scoped InnerProductSpace
namespace ThermalCrystals.Ground
open PhysicalBoundary Transport

variable {S : Lattice} {n : ℕ}

/-- Two bounded measurable spectator multipliers differ in operator norm by at most the
supremum of the difference of their symbols. -/
theorem norm_spectatorMul'_sub_le {g h : ColumnIndex' n → ℝ} (hg : Measurable g)
    (hh : Measurable h) {Bg Bh D : ℝ} (hgB : ∀ p, |g p| ≤ Bg) (hhB : ∀ p, |h p| ≤ Bh)
    (hD0 : 0 ≤ D) (hD : ∀ p, |g p - h p| ≤ D) :
    ‖spectatorMul' S n g - spectatorMul' S n h‖ ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound _ hD0
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spectatorMul'_coe hg hgB u, spectatorMul'_coe hh hhB u,
    Lp.coeFn_sub (spectatorMul' S n g u) (spectatorMul' S n h u)] with p a b e
  rw [sub_apply, e, Pi.sub_apply, a, b, ← sub_mul, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hD p) (norm_nonneg _)

namespace GroundCell
variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)

/-- **Continuity of the cut first-tag multiplier.** Suppose the regular increment is
represented, on the ball of radius `a`, by a continuous family of continuous functions on the
two-hole exterior at the cut scale. Then the cut multiplier `B(x, y)` is continuous in operator
norm on that ball. -/
theorem continuousOn_twoHoleBMultiplier (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ : ℝ) {a : ℝ}
    (F : Phys × Phys → C(twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
      (cellPoint (Λ.supercell l hl) R) (δ / (l : ℝ)), ℝ))
    (hF : ContinuousOn F (ball 0 a))
    (hFeq : ∀ z ∈ ball (0 : Phys × Phys) a, ∀ q, F z q =
      E.twoHolePotentialIncrement (by omega) g (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) z q.val) :
    ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R δ z.1 z.2) (ball 0 a) := by
  let S := Λ.supercell l hl
  let X := cellPoint S c
  let Y := cellPoint S R
  let supp := twoHoleSupport X Y (δ / (l : ℝ)) (M.q * l ^ 3 - 2)
  let f : Phys × Phys → ColumnIndex' (M.q * l ^ 3 - 2) → ℝ := fun z =>
    supp.indicator fun idx => E.twoHoleFirstTagIncrement hN g c R z.1 z.2 idx.2.2.2
  have hq : Measurable (fun p : ColumnIndex' (M.q * l ^ 3 - 2) => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hfm (z : Phys × Phys) : Measurable (f z) :=
    ((E.measurable_firstTagIncrement hN g c R z.1 z.2).comp hq).indicator
      (measurableSet_twoHoleSupport X Y _ _)
  have h0 (z : Phys × Phys) (hz : z ∈ ball (0 : Phys × Phys) a) : ((0 : Phys), z.2) ∈ ball (0 : Phys × Phys) a := by
    rw [mem_ball_zero_iff] at hz ⊢
    simpa [Prod.norm_def] using (norm_snd_le z).trans_lt hz
  -- the symbol is the difference of two evaluations of `F` on the support
  have hfeval (z : Phys × Phys) (hz : z ∈ ball (0 : Phys × Phys) a) (p : ColumnIndex' (M.q * l ^ 3 - 2))
      (hp : p ∈ supp) : f z p = F z ⟨p.2.2.2, hp⟩ - F (0, z.2) ⟨p.2.2.2, hp⟩ := by
    simp only [f, Set.indicator_of_mem hp]
    rw [E.twoHoleFirstTagIncrement_eq, hFeq z hz, hFeq _ (h0 z hz)]
  have hfB (z : Phys × Phys) (hz : z ∈ ball (0 : Phys × Phys) a) :
      ∀ p, |f z p| ≤ ‖F z‖ + ‖F (0, z.2)‖ := by
    intro p
    by_cases hp : p ∈ supp
    · rw [hfeval z hz p hp]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [← Real.norm_eq_abs] <;>
        exact ContinuousMap.norm_coe_le_norm _ _
    · simp only [f, Set.indicator_of_notMem hp, abs_zero]
      positivity
  have hF0 : ContinuousOn (fun z : Phys × Phys => F (0, z.2)) (ball 0 a) :=
    hF.comp (continuous_const.prodMk continuous_snd).continuousOn fun z hz => h0 z hz
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousOn_iff.mp hF z hz (ε / 3) (by positivity)
  obtain ⟨d₂, hd₂, h₂⟩ := Metric.continuousOn_iff.mp hF0 z hz (ε / 3) (by positivity)
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun z' hz' hd => ?_⟩
  have e₁ := h₁ z' hz' (hd.trans_le (min_le_left _ _))
  have e₂ := h₂ z' hz' (hd.trans_le (min_le_right _ _))
  rw [dist_eq_norm] at e₁ e₂ ⊢
  have key : ‖E.twoHoleBMultiplier hN g c R δ z'.1 z'.2 - E.twoHoleBMultiplier hN g c R δ z.1 z.2‖ ≤
      ‖F z' - F z‖ + ‖F (0, z'.2) - F (0, z.2)‖ := by
    refine norm_spectatorMul'_sub_le (hfm z') (hfm z) (hfB z' hz') (hfB z hz) (by positivity)
      fun p => ?_
    by_cases hp : p ∈ supp
    · rw [hfeval z' hz' p hp, hfeval z hz p hp]
      have r₁ : |F z' ⟨p.2.2.2, hp⟩ - F z ⟨p.2.2.2, hp⟩| ≤ ‖F z' - F z‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (F z' - F z) _
      have r₂ : |F (0, z'.2) ⟨p.2.2.2, hp⟩ - F (0, z.2) ⟨p.2.2.2, hp⟩| ≤
          ‖F (0, z'.2) - F (0, z.2)‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (F (0, z'.2) - F (0, z.2)) _
      calc |F z' ⟨p.2.2.2, hp⟩ - F (0, z'.2) ⟨p.2.2.2, hp⟩ - (F z ⟨p.2.2.2, hp⟩ - F (0, z.2) ⟨p.2.2.2, hp⟩)|
          = |(F z' ⟨p.2.2.2, hp⟩ - F z ⟨p.2.2.2, hp⟩) -
              (F (0, z'.2) ⟨p.2.2.2, hp⟩ - F (0, z.2) ⟨p.2.2.2, hp⟩)| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add r₁ r₂)
    · simp only [f, Set.indicator_of_notMem hp, sub_zero, abs_zero]
      positivity
  calc _ ≤ ‖F z' - F z‖ + ‖F (0, z'.2) - F (0, z.2)‖ := key
    _ < ε / 3 + ε / 3 := add_lt_add e₁ e₂
    _ < ε := by linarith

/-- **The B-section is integrable on the chart ball.** If the cut multiplier is continuous and
bounded by `Bd` on the ball, and the chart column is integrable there, then the cut
multiplier applied to the column is integrable there. -/
theorem integrableOn_twoHoleBMultiplier_column (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ : ℝ) {ρ Bd : ℝ}
    (hcont : ContinuousOn (fun z : Phys × Phys => E.twoHoleBMultiplier hN g c R δ z.1 z.2) (ball 0 ρ))
    (hbound : ∀ z ∈ ball (0 : Phys × Phys) ρ, ‖E.twoHoleBMultiplier hN g c R δ z.1 z.2‖ ≤ Bd)
    (hF : IntegrableOn (E.twoHoleChartColumn hN c R) (ball 0 ρ)) :
    IntegrableOn (fun z : Phys × Phys =>
      E.twoHoleBMultiplier hN g c R δ z.1 z.2 (E.twoHoleChartColumn hN c R z)) (ball 0 ρ) := by
  have hm : AEStronglyMeasurable (fun z : Phys × Phys =>
      E.twoHoleBMultiplier hN g c R δ z.1 z.2 (E.twoHoleChartColumn hN c R z))
      (volume.restrict (ball 0 ρ)) :=
    (ContinuousLinearMap.id ℂ _).aestronglyMeasurable_comp₂
      (hcont.aestronglyMeasurable measurableSet_ball) hF.aestronglyMeasurable
  refine (hF.norm.const_mul Bd).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _))

/-- The cut multiplier is bounded in operator norm by a bound of its symbol on the exterior. -/
theorem norm_twoHoleBMultiplier_le (hN : 2 ≤ M.q * l ^ 3)
    (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (c R : Phys) (δ : ℝ)
    (x y : Phys) {Bd : ℝ} (hBd0 : 0 ≤ Bd)
    (hBd : ∀ q ∈ twoHoleExteriorSet (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) (δ / (l : ℝ)),
      |E.twoHoleFirstTagIncrement hN g c R x y q| ≤ Bd) :
    ‖E.twoHoleBMultiplier hN g c R δ x y‖ ≤ Bd := by
  apply norm_spectatorMul'_le _ hBd0
  · intro p
    by_cases hp : p ∈ twoHoleSupport (cellPoint (Λ.supercell l hl) c)
        (cellPoint (Λ.supercell l hl) R) (δ / (l : ℝ)) (M.q * l ^ 3 - 2)
    · rw [Set.indicator_of_mem hp]
      exact hBd _ (mem_twoHoleExteriorSet_of_mem_twoHoleSupport hp)
    · rw [Set.indicator_of_notMem hp, abs_zero]
      exact hBd0
  · exact ((E.measurable_firstTagIncrement hN g c R x y).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).indicator
      (measurableSet_twoHoleSupport _ _ _ _)

end GroundCell
end ThermalCrystals.Ground
