module

public import ThermalCrystals.Ground.MaskedTraceNearNucleus

/-! # The contact is bounded by a value of the two-tag column

The trace with one hole of width `δ` is the mask of that width applied to a trace with a smaller
hole. When one of its electrons is held at the second nucleus, the mask is a factor in `[0, 1]`. So
the contact is at most the norm of the value of the two-tag column with the smaller hole. -/

@[expose] public noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
namespace ThermalCrystals.Ground.GroundCell
open Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K₂" => ColumnSpace' S (M.q*l^3-2)

/-- **Norm bound for the retained point value.** If `J_{8s} P = α b'_δ x` with
`|α| ≤ 1`, then `‖J^ρ P‖ ≤ ‖J_{32s} x‖` for `64 s ≤ ρ`. -/
theorem norm_twoHoleMask_le_of_eight_eq (c R : Phys) {s ρ : ℝ} (hs : 0 < s) (hsρ : 64 * s ≤ ρ)
    (δ : ℝ) (P x : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) {α : ℂ} (hα : ‖α‖ ≤ 1)
    (hP : E.twoHoleSmoothMask c R (8 * s) P =
      α • nuclearCutoffMask (Λ.supercell l hl) (M.q * l ^ 3 - 2) (Interacting.reducePosition (Λ.supercell l hl) c)
        (δ / (l : ℝ)) x) :
    ‖E.twoHoleSmoothMask c R ρ P‖ ≤ ‖E.twoHoleSmoothMask c R (32 * s) x‖ := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  unfold twoHoleSmoothMask at hP ⊢
  exact norm_twoHoleSmoothMask_le_of_eq _ _ _ _ _ (div_pos (by positivity) hl0)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hl0.le)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hl0.le) _ P x hα hP

/-- Let `w` be the mask of width `δ` applied to `z`, and let `u` be continuous near the second
nucleus and equal almost everywhere to `z` with one electron held at `R + y`, behind the mask of
width `s`. Then the contact of `w` is at most the squared norm of `u 0` behind the mask of width
`32 s`. -/
theorem retainedTrace_le_selection (hN : 2 ≤ M.q*l^3) (c R : Phys) {s ρ : ℝ}
    (hs : 0 < s) (hsρ : 64 * s ≤ ρ) (δ : ℝ)
    (z w : ColumnSpace S (spectators M l))
    (recover : oneHoleSmoothMask S (spectators M l) (Interacting.reducePosition S c) (δ/(l:ℝ)) z = w)
    {r : ℝ} (hr : 0 < r) (hfc : ChartFits S r)
    (hsum : Summable fun q => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (nuclearChartCutoff S hr R θ : ℂ) •
        holdOneMoreL2 S (spectators_eq_succ hN) w θ) q‖)
    {b : ℝ} (hb : 0 < b) (hbr : b ≤ 3*r/2) (hfit : ‖toCoordCLM S‖ * b < 1 / 2)
    (u : Phys → K₂) (hc : ContinuousOn u (ball 0 b))
    (hu : (fun y => selectionMap S (spectators_eq_succ hN) (E.twoHoleSmoothMask c R s)
      z (Interacting.reducePosition S (R + y))) =ᵐ[volume.restrict (ball (0 : Phys) b)] u) :
    cutoffSecondElectronDensity S (spectators_eq_succ hN) hr c R ρ l w ≤
      ‖E.twoHoleSmoothMask c R (32*s) (u 0)‖ ^ 2 := by
  let hn := spectators_eq_succ (Λ := Λ) (M := M) (l := l) hN
  let J := E.twoHoleSmoothMask c R s
  let A := E.twoHoleSmoothMask c R (8*s)
  let t := δ/(l:ℝ)
  let cc := Interacting.reducePosition S c
  let B := nuclearCutoffMask S (M.q*l^3-2) cc t
  let g := fun y : Phys => (holeFactor cc t (Interacting.reducePosition S (R + y)) : ℂ)
  let P := spectatorPointValue (UnitAddTorus.mFourierCoeff
    (fun θ => (nuclearChartCutoff S hr R θ : ℂ) • holdOneMoreL2 S hn w θ))
  let Q := fun y : Phys => A (P (Interacting.reducePosition S (R + y)))
  let F := fun y : Phys => g y • B (A (u y))
  have hgc : Continuous g := Complex.continuous_ofReal.comp
    ((continuous_holeFactor _ _).comp
      ((continuous_reducePosition S).comp (continuous_const.add continuous_id)))
  have hFc : ContinuousOn F (ball 0 b) :=
    hgc.continuousOn.smul (B.continuous.comp_continuousOn (A.continuous.comp_continuousOn hc))
  have hcomm (v : K₂) : A (B v) = B (A v) :=
    (nuclearCutoffMask_twoHoleSmoothMask_comm S _ cc cc (Interacting.reducePosition S R) t (8*s/(l:ℝ)) v).symm
  have habsorb (v : K₂) : A (J v) = A v :=
    E.twoHoleSmoothMask_comp_of_two_le c R hs (by linarith : 2*s ≤ 8*s) v
  have hp := ae_restrict_of_ae_restrict_of_subset (ball_subset_chartDisp S R hfit)
    (ae_chartDisp_of_ae S (R := R) (((selectionMap_coe S hn A w).and
      (holdOneMoreL2_oneHoleSmoothMask S hn cc t z)).and (selectionMap_coe S hn J z)))
  have hq := selected_eq_fourier_sum_near_nucleus S hn hr R w A hfc hsum (b := b) hbr hfit 0
  have hQF : Q =ᵐ[(volume : Measure Phys).restrict (ball 0 b)] F := by
    refine hq.1.symm.trans ?_
    filter_upwards [hp,hu] with y hp' hy
    obtain ⟨⟨ha,hb'⟩,hj⟩ := hp'
    change selectionMap S hn A w (Interacting.reducePosition S (R + y)) = g y • B (A (u y))
    change selectionMap S hn J z (Interacting.reducePosition S (R + y)) = u y at hy
    rw [ha, ← recover, hb', map_smul, hcomm, ← hy, hj, habsorb]
  have h0 : Q 0 = F 0 :=
    Measure.eqOn_open_of_ae_eq hQF isOpen_ball hq.2.2.continuousOn hFc (mem_ball_self hb)
  simp only [Q, F, g, add_zero] at h0
  rw [cutoffSecondElectronDensity_eq_norm_mask_pointValue S hn hr c R ρ l w hsum]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hα : ‖(holeFactor cc t (Interacting.reducePosition S R) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (holeFactor_mem _ _ _).1]
    exact (holeFactor_mem _ _ _).2
  have step := E.norm_twoHoleMask_le_of_eight_eq c R hs hsρ δ
    (P (Interacting.reducePosition S R)) (A (u 0)) hα h0
  unfold A at step
  rw [E.twoHoleSmoothMask_comp_of_two_le c R (by positivity) (by linarith)] at step
  exact step

end ThermalCrystals.Ground.GroundCell
