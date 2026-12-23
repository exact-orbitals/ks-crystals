module

public import ThermalCrystals.WeightedShellAnchorKinetic

/-!
# The cutoff of the electron count equals one on all cubes

A plane wave multiplied by the cutoff of a cube therefore has squared norm at most a constant
divided by the volume of the supercell. -/

@[expose] public noncomputable section
open MeasureTheory Set Metric
namespace ThermalCrystals.Interacting
open CubePartition TaggedHessian Spectator RadialCountCutoff

/-- The components of a point in the ball about the cube `c`, relative to `y`, are at most `R +
5h₀`. -/
theorem shell_cube_ball_axis (y : Phys) {R h h₀ : ℝ} (hh : 0 < h) (small : h ≤ h₀)
    {c : FourierMode} (hc : c ∈ labels R h) {u : Phys} (hu : u ∈ closedBall (y+center h c) (4*h))
    (d : Fin 3) : |(u-y) d| ≤ R+5*h₀ := by
  have hcoord := PiLp.norm_apply_le (u-(y+center h c)) d
  rw [mem_closedBall,dist_eq_norm] at hu
  have hd : |(u-y) d - h*(c d:ℝ)| ≤ 4*h := by
    have hd' := (show |u d-(y d+h*(c d:ℝ))| ≤ ‖u-(y+center h c)‖ by
      simpa [CubePartition.center,Real.norm_eq_abs] using hcoord).trans hu
    change |u d - y d - h*(c d:ℝ)| ≤ 4*h
    rwa [sub_sub]
  have bounds := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hc d)
  have low : (⌊-R/h⌋:ℝ) ≤ (c d:ℝ) := by exact_mod_cast bounds.1
  have high : (c d:ℝ) ≤ (⌊R/h⌋:ℝ) := by exact_mod_cast bounds.2
  have L := (div_lt_iff₀ hh).mp (show -R/h < (c d:ℝ)+1 by linarith [Int.lt_floor_add_one (-R/h)])
  have H := (le_div_iff₀ hh).mp (high.trans (Int.floor_le _))
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩

/-- The balls about the cubes lie in one fixed ball about `y`. -/
theorem shell_cube_ball_subset (S : Lattice) (y : Phys) {R h h₀ a : ℝ}
    (hh : 0 < h) (small : h ≤ h₀) (cover : 3*(R+5*h₀) ≤ a)
    {c : FourierMode} (hc : c ∈ labels R h) :
    greenProjection S '' closedBall (y+center h c) (4*h) ⊆ countWindow S y (a/2) := by
  rintro z ⟨u,hu,rfl⟩
  have axis := shell_cube_ball_axis y hh small hc hu
  refine ⟨u, ?_, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  linarith [norm_le_three_mul ((abs_nonneg _).trans (axis 0)) axis]

/-- The cutoff of the electron count equals one where the cutoff of a cube does not vanish. -/
theorem shell_cube_cutoff_plateau (S : Lattice) (y : Phys) {R h h₀ a : ℝ} (ha : 0 < a)
    (hh : 0 < h) (small : h ≤ h₀) (cover : 3*(R+5*h₀) ≤ a)
    (fit : 2*a < greenInjectivityRadius S) {c : FourierMode} (hc : c ∈ labels R h) {t : Cell}
    (hit : shellCubeCutoff S (toCell (toCoord S y)) h c t ≠ 0) :
    (countProfile_cartesian S y ha).val t = 1 := by
  let v := inputPoint S (toCell (toCoord S y)) t
  have hv : v ∈ closedBall (center h c) (4*h) := input_in_ball hh hit
  apply countProfile_plateau S y ha fit t
  apply shell_cube_ball_subset S y hh small cover hc
  refine ⟨y+v, ?_, ?_⟩
  · simpa [mem_closedBall] using hv
  · change toCell (toCoord S (y+v)) = t
    rw [show toCoord S (y+v) = toCoord S y + toCoord S v from Matrix.mulVec_add _ _ _]
    exact chart_inputPoint S _ t

/-- The plane waves multiplied by the cutoff of a cube and the replacing orbitals vanish where the
cutoff of the electron count is not one. -/
theorem WeightedShellBanks.plateau {S : Lattice} {y : Phys} {R h₀ A : ℝ} {m : ℕ}
    (Q : WeightedShellBanks S y R h₀ A m) (hh₀ : 0 < h₀) {a : ℝ} (ha : 0 < a)
    (cover : 3*(R+5*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius S) (j : ℕ) (s : Fin 2)
    (p : Fin 3 → ℤ) (k : Fin (8*2^j)) :
    let h := weightedShellSpacing h₀ (weightedShellCap j) m
    let χ := (countProfile_cartesian S y ha).val
    ∀ c ∈ labels R h,
      (∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 →
        cutoffPlaneWave S (shellCubeCutoff S (toCell (toCoord S y)) h c) s p t = 0) ∧
      (∀ᵐ t ∂spaceSpinMeasure S, χ t.1 ≠ 1 → (Q.cube j c s).g k t = 0) := by
  intro h χ c hc
  have hs := weightedShellSpacing_bounds (weightedShellCap_one_le j) hh₀ m
  constructor
  · filter_upwards [cutoffPlaneWave_ae S (shellCubeCutoff S (toCell (toCoord S y)) h c) s p] with t ht off
    have hz : shellCubeCutoff S (toCell (toCoord S y)) h c t.1 = 0 :=
      by_contra fun nz => off (shell_cube_cutoff_plateau S y ha hs.1 hs.2 cover fit hc nz)
    simp [ht,hz]
  · filter_upwards [(Q.cube j c s).vanishes k] with t vanish off
    apply vanish
    intro hit
    exact off (countProfile_plateau S y ha fit _ (shell_cube_ball_subset S y hs.1 hs.2 cover hc
      ((Q.cube j c s).subset_ball k hit)))

/-- The squared norm of a plane wave multiplied by the cutoff of a cube is at most a constant
divided by the volume of the supercell. -/
theorem shell_cube_mode_mass (S : Lattice) (y : Phys) {R h h₀ a : ℝ} (ha : 0 < a)
    (hh : 0 < h) (small : h ≤ h₀) (cover : 3*(R+5*h₀) ≤ a) (fit : 2*a < greenInjectivityRadius S)
    {c : FourierMode} (hc : c ∈ labels R h) (s : Fin 2) (p : Fin 3 → ℤ) :
    ‖cutoffPlaneWave S (shellCubeCutoff S (toCell (toCoord S y)) h c) s p‖^2 ≤
      (2 * ∫ x, ballCount (0:Phys) a x)/S.vol := by
  let θ := shellCubeCutoff S (toCell (toCoord S y)) h c
  let χ := (countProfile_cartesian S y ha).val
  refine (cutoffPlaneWave_mass S θ s p).trans (div_le_div_of_nonneg_right ?_ (vol_pos S).le)
  have spin : (∫ x : Cell × Fin 2, θ x.1^2 ∂spaceSpinMeasure S) = (∫ x, θ x^2 ∂cellMeasure S)*2 := by
    have e := integral_prod_mul (μ := cellMeasure S) (ν := (Measure.count : Measure (Fin 2)))
      (fun x => θ x^2) (fun _ => (1:ℝ))
    simp only [mul_one] at e
    rw [e]; simp
  have hi : Integrable χ (cellMeasure S) := Integrable.of_bound χ.continuous.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_of_nonneg (profile_nonneg S y ha fit x)]; exact profile_le_one S y ha fit x)
  have le : (∫ x, θ x^2 ∂cellMeasure S) ≤ ∫ x, χ x ∂cellMeasure S :=
    integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) hi (.of_forall fun x => by
      by_cases hz : θ x=0
      · simpa [hz] using profile_nonneg S y ha fit x
      · change θ x ^ 2 ≤ (countProfile_cartesian S y ha).val x
        rw [shell_cube_cutoff_plateau S y ha hh small cover fit hc hz]
        exact pow_le_one₀ (theta_range ..).1 (theta_range ..).2)
  have supp : HasCompactSupport (ballCount y a) :=
    (isCompact_closedBall y (2*a)).of_isClosed_subset (isClosed_tsupport _) (ballCount_support y ha)
  have mass : (∫ x, χ x ∂cellMeasure S) = ∫ x, ballCount (0:Phys) a x := by
    change (∫ x, periodizedSmear S (ballCount y a) x ∂cellMeasure S) = _
    rw [periodizedSmear_mass S (ballCount_smooth y a) supp, ballCount_translate]
    exact integral_sub_right_eq_self _ y
  rw [spin, ← mass, mul_comm 2]
  exact mul_le_mul_of_nonneg_right le (by norm_num)

end ThermalCrystals.Interacting
