import ThermalCrystals.Ground.TwoHoleFieldRestoration
import ThermalCrystals.Ground.TwoHolePotentialIncrement

/-! # Uniform selected-pair force on separated two-tag charts -/

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private greenProjection_add from ThermalCrystals.GreenLocalRepresentative

/-- On a compact physical ball away from the origin the bare pair Green function
is differentiable with uniformly bounded physical force, for every sufficiently
large supercell and every local representative. -/
private theorem green_force_on_ball (Λ : Lattice) (d : Phys) (hd : d ≠ 0) :
    ∃ C ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ}
      (_hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H),
      ∀ z ∈ closedBall d (‖d‖/2),
        DifferentiableAt ℝ ((Λ.supercell l hl).lift g.value) z ∧
        ‖fderiv ℝ ((Λ.supercell l hl).lift g.value) z‖ ≤ C := by
  let K := closedBall d (‖d‖/2)
  let U := ({0}ᶜ : Set Phys)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hK : K ⊆ U := by
    intro z hz h
    have eq : z=0 := h
    subst z
    have h' := mem_closedBall.mp hz
    rw [dist_zero_left] at h'
    linarith [norm_pos_iff.mpr hd]
  have smooth : ContDiffOn ℝ ∞ greenBareCoulomb U :=
    (contDiffOn_id.norm ℝ (fun z (hz : z ∈ U) => hz)).inv
      (fun z (hz : z ∈ U) => norm_ne_zero_iff.mpr hz)
  obtain ⟨Cp,hCp⟩ := (isCompact_closedBall d (‖d‖/2)).bddAbove_image
    ((smooth.continuousOn_fderiv_of_isOpen hU (by simp)).norm.mono hK)
  let B := 2*‖d‖
  obtain ⟨η,hη⟩ := small_green_smear (a:=1) (by norm_num)
  obtain ⟨C,hC,L,hL⟩ := twoHole_restored_field_on_ball Λ η hη B
  obtain ⟨L₀,h₀⟩ := exists_nat_gt (B/greenInjectivityRadius Λ)
  refine ⟨max 0 Cp+C,add_nonneg (le_max_left ..) hC,max L L₀,?_⟩
  intro l hlL hl H hH g z hz
  let S := Λ.supercell l hl
  have nz : z ≠ 0 := hK hz
  have zB : ‖z‖ ≤ B := by
    have h₂ := norm_add_le (z-d) d
    rw [sub_add_cancel] at h₂
    have h₃ := mem_closedBall.mp hz
    rw [dist_eq_norm] at h₃
    dsimp [B]
    linarith [norm_nonneg d]
  have fit : z ∈ ball 0 (greenInjectivityRadius S) := by
    rw [mem_ball_zero_iff, BlobBudget.window_supercell_injectivity]
    refine zB.trans_lt ((div_lt_iff₀ (greenInjectivityRadius_spec Λ).1).mp ?_)
    exact h₀.trans_le (Nat.cast_le.mpr ((le_max_right ..).trans hlL))
  have eqn : S.lift g.value =ᶠ[𝓝 z] greenBareCoulomb + twoHoleOwnRegular g := by
    filter_upwards [isOpen_ball.mem_nhds fit, hU.mem_nhds nz] with w hw ne
    exact twoHoleOwnRegular_expansion g hw ne
  have bare := (smooth.differentiableOn (by simp) z nz).differentiableAt (hU.mem_nhds nz)
  have reg := ((twoHoleOwnRegular_smooth g).differentiableOn (by simp) z fit).differentiableAt (isOpen_ball.mem_nhds fit)
  refine ⟨(bare.add reg).congr_of_eventuallyEq eqn,?_⟩
  rw [eqn.fderiv_eq, fderiv_add bare reg]
  apply (norm_add_le _ _).trans
  have breg := (hL l ((le_max_left ..).trans hlL) hl hH g z zB).2
  rw [←(InnerProductSpace.toDual ℝ Phys).norm_map, toDual_gradient] at breg
  exact add_le_add ((hCp (mem_image_of_mem _ hz)).trans (le_max_right ..)) breg

/-- The two derivatives of the one selected electron pair are bounded on the same
product chart, uniformly in supercell size and independently of the ground ensemble.
Each derivative allows the other tag to move throughout its own chart. -/
theorem twoHoleSelectedPairIncrement_force (Λ : Lattice) {c R : Phys} (hc : c ≠ R) :
    ∃ a > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ L : ℕ, ∀ l ≥ L, ∀ (hl : 1 ≤ l) {H : Cell → ℝ}
      (_hH : IsPeriodicGreen (Λ.supercell l hl) H) (g : GreenLocalRepresentative (Λ.supercell l hl) H)
      (x y : Phys), ‖x‖ ≤ a → ‖y‖ ≤ a →
      let S := Λ.supercell l hl
      let P := twoHoleSelectedPairIncrement g (greenProjection S c) (greenProjection S R)
      (DifferentiableAt ℝ (fun v => P v y) x ∧ ‖fderiv ℝ (fun v => P v y) x‖ ≤ C) ∧
      (DifferentiableAt ℝ (fun v => P x v) y ∧ ‖fderiv ℝ (fun v => P x v) y‖ ≤ C) := by
  let d := R-c
  have nd : d ≠ 0 := sub_ne_zero.mpr hc.symm
  obtain ⟨C,hC,L,cap⟩ := green_force_on_ball Λ d nd
  refine ⟨‖d‖/4,div_pos (norm_pos_iff.mpr nd) (by norm_num),C,hC,L,?_⟩
  intro l hL hl H hH g x y hx hy S P
  let z := d+(y-x)
  have inK : z ∈ closedBall d (‖d‖/2) := by
    rw [mem_closedBall, dist_eq_norm]
    have e : z-d=y-x := by dsimp [z]; abel
    rw [e]
    exact (norm_sub_le y x).trans (by linarith)
  obtain ⟨diff,bound⟩ := cap l hL hl hH g z inK
  let base := g.value (greenProjection S R-greenProjection S c)
  have Pdef (u v : Phys) : P u v = S.lift g.value (d+(v-u))-base := by
    change g.value ((greenProjection S R + greenProjection S v) - (greenProjection S c + greenProjection S u)) - base =
      g.value (greenProjection S ((R-c)+(v-u)))-base
    rw [greenProjection_add,greenProjection_sub,greenProjection_sub]
    congr 2
    abel
  let T := ContinuousLinearMap.id ℝ Phys
  have dx : HasFDerivAt (fun u : Phys => d+(y-u)) (-T) x := by
    simpa only [id_eq] using (((hasFDerivAt_id x).const_sub y).const_add d)
  have dy : HasFDerivAt (fun v : Phys => d+(v-x)) T y := by
    simpa only [id_eq] using (((hasFDerivAt_id y).sub_const x).const_add d)
  have sx := (diff.hasFDerivAt.comp x dx).sub_const base
  have sy := (diff.hasFDerivAt.comp y dy).sub_const base
  simp only [Function.comp_apply] at sx sy
  simp_rw [Pdef]
  refine ⟨⟨sx.differentiableAt,?_⟩,⟨sy.differentiableAt,?_⟩⟩
  · rw [sx.fderiv]
    simpa [T] using bound
  · rw [sy.fderiv]
    simpa [T] using bound

end ThermalCrystals.Ground
