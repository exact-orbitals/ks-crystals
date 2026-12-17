import ThermalCrystals.Ground.TheoremJRow6
import ThermalCrystals.Ground.RadialPrimitiveProjection

/-!
# Theorem J: `Π₁` preserves continuity on the chart ball

Proof of `theoremJ_pi1_continuousOn_statement`. Write
`Π₁a(X, y) = Σ_i Y_{1,i}(ŷ) A_i(X, ‖y‖)` with `A_i(X, s) = ∫ Y_{1,i}(ω) a(X, sω) dω`.
The slices `ω ↦ a(X, sω)` move uniformly in `ω` (uniform continuity on a compact product ball
inside the chart ball), so each `A_i` is continuous. Away from `y = 0` the directions are
continuous too; at `y = 0` the coefficient tends to `a(X₀, 0) ∫ Y_{1,i} = 0` and the directions
stay bounded.
-/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology
namespace ThermalCrystals.Ground
open AxisBootstrap

variable {d : ℕ}

/-- The `y`-slices of a continuous function move uniformly in the direction. -/
theorem theoremJ_slice_uniform {L : ℝ} {a : Chart d → ℂ} (ha : ContinuousOn a (ball 0 L))
    {z₀ : Chart d} (hz₀ : z₀ ∈ ball (0 : Chart d) L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Chart d, dist z z₀ < δ → z ∈ ball (0 : Chart d) L ∧ ∀ ω : sphere (0 : Phys) 1,
      dist (a (z.1, ‖z.2‖ • (ω : Phys))) (a (z₀.1, ‖z₀.2‖ • (ω : Phys))) < ε := by
  have hz₀' : ‖z₀‖ < L := mem_ball_zero_iff.mp hz₀
  set ρ := (‖z₀‖ + L) / 2 with hρ
  have hρL : ρ < L := by rw [hρ]; linarith
  have hρ0 : ‖z₀‖ < ρ := by rw [hρ]; linarith
  have hK : IsCompact (closedBall (0 : Chart d) ρ) := isCompact_closedBall _ _
  have hKsub : closedBall (0 : Chart d) ρ ⊆ ball 0 L := closedBall_subset_ball hρL
  have hu := hK.uniformContinuousOn_of_continuous (ha.mono hKsub)
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ (ρ - ‖z₀‖), lt_min hδ (by linarith), fun z hz => ?_⟩
  have hzδ : dist z z₀ < δ := hz.trans_le (min_le_left _ _)
  have hzρ : ‖z‖ ≤ ρ := by
    have h1 : dist z z₀ < ρ - ‖z₀‖ := hz.trans_le (min_le_right _ _)
    have h2 : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := by
      have := norm_add_le z₀ (z - z₀); simpa using this
    rw [dist_eq_norm] at h1
    linarith
  have hmem : ∀ w : Chart d, ‖w‖ ≤ ρ → ∀ ω : sphere (0 : Phys) 1,
      ((w.1, ‖w.2‖ • (ω : Phys)) : Chart d) ∈ closedBall (0 : Chart d) ρ := fun w hw ω => by
    rw [mem_closedBall_zero_iff, chart_norm_sphere_point]; exact hw
  refine ⟨mem_ball_zero_iff.mpr (hzρ.trans_lt hρL), fun ω => ?_⟩
  refine hδu _ (hmem z hzρ ω) _ (hmem z₀ (le_of_lt hρ0) ω) ?_
  calc dist ((z.1, ‖z.2‖ • (ω : Phys)) : Chart d) (z₀.1, ‖z₀.2‖ • (ω : Phys))
      = max (dist z.1 z₀.1) (dist (‖z.2‖ • (ω : Phys)) (‖z₀.2‖ • (ω : Phys))) := Prod.dist_eq
    _ ≤ max (dist z.1 z₀.1) (dist z.2 z₀.2) := by
        refine max_le_max le_rfl ?_
        rw [dist_eq_norm, ← sub_smul, norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_eq_abs]
        exact abs_norm_sub_norm_le _ _
    _ = dist z z₀ := Prod.dist_eq.symm
    _ < δ := hzδ

/-- The degree-one coefficients `A_i(X, ‖y‖)` are continuous on the chart ball. -/
theorem theoremJ_angCoeff_continuousAt {L : ℝ} {a : Chart d → ℂ} (ha : ContinuousOn a (ball 0 L))
    (i : Fin 3) {z₀ : Chart d} (hz₀ : z₀ ∈ ball (0 : Chart d) L) :
    ContinuousAt (fun z : Chart d => angCoeff ⟨1, i⟩ (fun y : Phys => a (z.1, y)) ‖z.2‖) z₀ := by
  obtain ⟨B, hB⟩ := exists_bound_Yk ⟨1, i⟩
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB ⟨_, (NormedSpace.sphere_nonempty.mpr
    zero_le_one).some_mem⟩)
  set M := B * sphMeasure.real (univ : Set (sphere (0 : Phys) 1)) + 1 with hM
  have hμ : 0 ≤ sphMeasure.real (univ : Set (sphere (0 : Phys) 1)) := measureReal_nonneg
  have hM0 : 0 < M := by rw [hM]; positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := theoremJ_slice_uniform ha hz₀ (div_pos hε hM0)
  refine ⟨δ, hδ, fun z hz => ?_⟩
  obtain ⟨hz', hu⟩ := hδu z hz
  have sl : ∀ w ∈ ball (0 : Chart d) L,
      Integrable (fun ω : sphere (0 : Phys) 1 => a (w.1, ‖w.2‖ • (ω : Phys))) sphMeasure :=
    fun w hw => theoremJ_slice_integrable_of_continuousOn ha hw
  rw [dist_eq_norm]
  unfold angCoeff
  rw [← integral_sub (integrable_Yk_smul _ (sl z hz')) (integrable_Yk_smul _ (sl z₀ hz₀))]
  have hb : ∀ ω : sphere (0 : Phys) 1, ‖Yk ⟨1, i⟩ ω • a (z.1, ‖z.2‖ • (ω : Phys)) -
      Yk ⟨1, i⟩ ω • a (z₀.1, ‖z₀.2‖ • (ω : Phys))‖ ≤ B * (ε / M) := fun ω => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hB ω) (by rw [← dist_eq_norm]; exact (hu ω).le) (norm_nonneg _) hB0
  calc ‖∫ ω, (Yk ⟨1, i⟩ ω • a (z.1, ‖z.2‖ • (ω : Phys)) -
        Yk ⟨1, i⟩ ω • a (z₀.1, ‖z₀.2‖ • (ω : Phys))) ∂sphMeasure‖
      ≤ B * (ε / M) * sphMeasure.real univ := norm_integral_le_of_norm_le_const (ae_of_all _ hb)
    _ = ε * (B * sphMeasure.real univ / M) := by ring
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one hM0, hM]; linarith
    _ = ε := mul_one ε

theorem theoremJ_pi1_continuousOn : theoremJ_pi1_continuousOn_statement := by
  intro d L a hL ha z₀ hz₀
  refine ContinuousAt.continuousWithinAt ?_
  have heq : chartPi1 a = fun z : Chart d => ∑ i : Fin 3,
      Yk ⟨1, i⟩ (‖z.2‖⁻¹ • z.2) • angCoeff ⟨1, i⟩ (fun y : Phys => a (z.1, y)) ‖z.2‖ := rfl
  have hA := fun i => theoremJ_angCoeff_continuousAt ha i hz₀
  rw [heq]
  by_cases h0 : z₀.2 = 0
  · have hval : (∑ i : Fin 3, Yk ⟨1, i⟩ (‖z₀.2‖⁻¹ • z₀.2) •
        angCoeff ⟨1, i⟩ (fun y : Phys => a (z₀.1, y)) ‖z₀.2‖) = 0 := by
      rw [h0]; simp [theoremJ_Y1_zero]
    show Tendsto _ _ _
    beta_reduce
    rw [hval, ← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin 3)))]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hA0 : angCoeff ⟨1, i⟩ (fun y : Phys => a (z₀.1, y)) ‖z₀.2‖ = 0 := by
      unfold angCoeff
      rw [h0, norm_zero]
      simp only [zero_smul]
      rw [integral_smul_const, integral_dipole_harmonic, zero_smul]
    have ht := (hA i).tendsto
    rw [hA0] at ht
    obtain ⟨B, hB⟩ := exists_bound_Yk ⟨1, i⟩
    refine Filter.IsBoundedUnder.smul_tendsto_zero (Filter.isBoundedUnder_of ⟨|B|, fun z => ?_⟩) ht
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rcases eq_or_ne z.2 0 with hz | hz
    · rw [hz]; simp [theoremJ_Y1_zero]
    · have hω : ‖z.2‖⁻¹ • z.2 ∈ sphere (0 : Phys) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      exact (hB ⟨_, hω⟩).trans (le_abs_self B)
  · show Tendsto _ _ _
    refine tendsto_finsetSum _ fun i _ => ?_
    have hf : ContinuousAt (fun z : Chart d => ‖z.2‖⁻¹ • z.2) z₀ :=
      ((continuous_norm.comp continuous_snd).continuousAt.inv₀ (norm_ne_zero_iff.mpr h0)).smul
        continuous_snd.continuousAt
    have hY : ContinuousAt (fun z : Chart d => Yk ⟨1, i⟩ (‖z.2‖⁻¹ • z.2)) z₀ :=
      ContinuousAt.comp (g := Yk ⟨1, i⟩) (f := fun z : Chart d => ‖z.2‖⁻¹ • z.2) (x := z₀)
        (continuous_Yk ⟨1, i⟩).continuousAt hf
    have hP : ContinuousAt (fun z : Chart d => Yk ⟨1, i⟩ (‖z.2‖⁻¹ • z.2) •
        angCoeff ⟨1, i⟩ (fun y : Phys => a (z.1, y)) ‖z.2‖) z₀ := hY.smul (hA i)
    exact hP

end ThermalCrystals.Ground
