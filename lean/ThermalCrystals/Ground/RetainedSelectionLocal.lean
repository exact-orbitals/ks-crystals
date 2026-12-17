import ThermalCrystals.Ground.NuclearPointLocal

/-! Compare the retained cutoff with an auxiliary one-hole trace at the point
of evaluation. The auxiliary cutoff is chosen after the retained cutoff.
The factor of the selected spectator need only be bounded by one. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Metric Set
namespace ThermalCrystals.Ground.GroundCell
open Transport

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "K₂" => ColumnSpace' S (M.q*l^3-2)

/-- **Norm bound for the retained point value (step 7).** If `J_{8s} P = α b'_δ x` with
`|α| ≤ 1`, then `‖J^ρ P‖ ≤ ‖J_{32s} x‖` for `64 s ≤ ρ`. -/
theorem norm_twoHoleMask_le_of_eight_eq (c R : Phys) {s ρ : ℝ} (hs : 0 < s) (hsρ : 64 * s ≤ ρ)
    (δ : ℝ) (P x : ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)) {α : ℂ} (hα : ‖α‖ ≤ 1)
    (hP : E.twoHolePhysicalSmoothMask c R (8 * s) P =
      α • oneHoleMask' (Λ.supercell l hl) (M.q * l ^ 3 - 2) (cellPoint (Λ.supercell l hl) c)
        (δ / (l : ℝ)) x) :
    ‖E.twoHolePhysicalSmoothMask c R ρ P‖ ≤ ‖E.twoHolePhysicalSmoothMask c R (32 * s) x‖ := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  unfold twoHolePhysicalSmoothMask at hP ⊢
  exact norm_twoHoleSmoothMask_le_of_eq _ _ _ _ _ (div_pos (by positivity) hl0)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hl0.le)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hl0.le) _ P x hα hP

/-- Use AnnularResidual.recover_trace with 2σ ≤ δ for recover, and the
selected representative for the smaller cutoff σ for u. -/
theorem retainedTrace_le_selection (hN : 2 ≤ M.q*l^3) (c R : Phys) {s ρ : ℝ}
    (hs : 0 < s) (hsρ : 64 * s ≤ ρ) (δ : ℝ)
    (z w : ColumnSpace S (spectators M l))
    (recover : oneHoleSmoothMask S (spectators M l) (cellPoint S c) (δ/(l:ℝ)) z = w)
    {r : ℝ} (hr : 0 < r) (hfc : ChartFits S r)
    (hsum : Summable fun q => ‖UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr R θ : ℂ) •
        singleSelection S (spectators_eq_succ hN) w θ) q‖)
    {b : ℝ} (hb : 0 < b) (hbr : b ≤ 3*r/2) (hfit : ‖toCoordCLM S‖ * b < 1 / 2)
    (u : Phys → K₂) (hc : ContinuousOn u (ball 0 b))
    (hu : (fun y => selA S (spectators_eq_succ hN) (E.twoHolePhysicalSmoothMask c R s)
      z (cellPoint S (R + y))) =ᵐ[volume.restrict (ball (0 : Phys) b)] u) :
    twoHoleRetainedTrace S (spectators_eq_succ hN) hr c R ρ l w ≤
      ‖E.twoHolePhysicalSmoothMask c R (32*s) (u 0)‖ ^ 2 := by
  let hn := spectators_eq_succ (Λ := Λ) (M := M) (l := l) hN
  let J := E.twoHolePhysicalSmoothMask c R s
  let A := E.twoHolePhysicalSmoothMask c R (8*s)
  let t := δ/(l:ℝ)
  let cc := cellPoint S c
  let B := oneHoleMask' S (M.q*l^3-2) cc t
  let g := fun y : Phys => (holeFactor cc t (cellPoint S (R + y)) : ℂ)
  let P := spectatorPointValue (UnitAddTorus.mFourierCoeff
    (fun θ => (s3aNuclearCutoff S hr R θ : ℂ) • singleSelection S hn w θ))
  let Q := fun y : Phys => A (P (cellPoint S (R + y)))
  let F := fun y : Phys => g y • B (A (u y))
  have hgc : Continuous g := Complex.continuous_ofReal.comp
    ((continuous_holeFactor _ _).comp
      ((continuous_cellPoint_phys S).comp (continuous_const.add continuous_id)))
  have hFc : ContinuousOn F (ball 0 b) :=
    hgc.continuousOn.smul (B.continuous.comp_continuousOn (A.continuous.comp_continuousOn hc))
  have hcomm (v : K₂) : A (B v) = B (A v) :=
    (oneHoleMask'_twoHoleSmoothMask_comm S _ cc cc (cellPoint S R) t (8*s/(l:ℝ)) v).symm
  have habsorb (v : K₂) : A (J v) = A v :=
    E.twoHolePhysicalSmoothMask_comp_of_two_le c R hs (by linarith : 2*s ≤ 8*s) v
  have hp := ae_restrict_of_ae_restrict_of_subset (ball_subset_chartDisp S R hfit)
    (ae_chartDisp_of_ae S (R := R) (((selA_coe S hn A w).and
      (singleSelection_oneHoleSmoothMask S hn cc t z)).and (selA_coe S hn J z)))
  have hq := selA_nuclearPoint S hn hr R w A hfc hsum (b := b) hbr hfit 0
  have hQF : Q =ᵐ[(volume : Measure Phys).restrict (ball 0 b)] F := by
    refine hq.1.symm.trans ?_
    filter_upwards [hp,hu] with y hp' hy
    obtain ⟨⟨ha,hb'⟩,hj⟩ := hp'
    change selA S hn A w (cellPoint S (R + y)) = g y • B (A (u y))
    change selA S hn J z (cellPoint S (R + y)) = u y at hy
    rw [ha, ← recover, hb', map_smul, hcomm, ← hy, hj, habsorb] <;> rfl
  have h0 : Q 0 = F 0 :=
    Measure.eqOn_open_of_ae_eq hQF isOpen_ball hq.2.2.continuousOn hFc (mem_ball_self hb)
  simp only [Q, F, g, add_zero] at h0
  rw [twoHoleRetainedTrace_eq_norm_mask_pointValue S hn hr c R ρ l w hsum]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have hα : ‖(holeFactor cc t (cellPoint S R) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (holeFactor_mem _ _ _).1]
    exact (holeFactor_mem _ _ _).2
  have step := E.norm_twoHoleMask_le_of_eight_eq c R hs hsρ δ
    (P (cellPoint S R)) (A (u 0)) hα h0
  unfold A at step
  rw [E.twoHolePhysicalSmoothMask_comp_of_two_le c R (by positivity) (by linarith)] at step
  exact step

end ThermalCrystals.Ground.GroundCell
