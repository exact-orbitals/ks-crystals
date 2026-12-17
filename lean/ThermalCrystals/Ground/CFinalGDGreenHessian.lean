import ThermalCrystals.Ground.CFinalGDCoulombHessian
import ThermalCrystals.Ground.TwoHoleAmplitudeEwald
import ThermalCrystals.Ground.TheoremJPhysicalStatements

/-!
# Pair Hessians on large supercells

The regular part includes the quadratic correction in the Green expansion.
Differentiate its exact scaling twice on the punctured chart. This yields
one matrix sequence for all cells and all their Green witnesses.
-/

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open PhysicalBoundary
open private hessian_scale hessian_congr from ThermalCrystals.Ground.TwoHoleAmplitudeHessian
open private hessian_add from ThermalCrystals.Ground.TwoHoleAmplitudeEwald

private theorem matrix_read {f : Phys → ℝ} {x : Phys} (hf : ContDiffAt ℝ ∞ f x)
    (i j : Fin 3) :
    cfinalGDHessian f x i j =
      twoHoleHessian f x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h₁ := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  let v : Phys := EuclideanSpace.single j 1
  have hd : HasFDerivAt (fun z => fderiv ℝ f z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h₁.hasFDerivAt
  exact congrArg (fun L : Phys →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv

private theorem smooth_partial {f : Phys → ℝ} {x : Phys} (hf : ContDiffAt ℝ ∞ f x)
    (v : Phys) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- The physical Hessian converges to the free Hessian at fixed nonzero displacement.
The eventual identity is uniform in the motif, cell and supplied Green witness. -/
theorem cfinalGD_pairHessian_limit (Λ : Lattice) (c R : Phys) (hne : c ≠ R) :
    ∃ A : ℕ → Matrix (Fin 3) (Fin 3) ℝ,
      Tendsto A atTop (𝓝 (cfinalGDHessian (fun z => ‖z‖⁻¹) (c - R))) ∧
      ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) {M : NeutralMotif Λ} (E : GroundCell M l hl)
        (g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green),
        ∀ i j, A l i j = E.twoHolePairHessian g c R i j := by
  obtain ⟨G, hG, _, _⟩ := periodicGreen_exists Λ
  obtain ⟨g₀⟩ := green_local_regular green_euclidean_regularity hG
  let x := c - R
  have hx : x ≠ 0 := sub_ne_zero.mpr hne
  let ρ := greenInjectivityRadius Λ
  have hρ : 0 < ρ := (greenInjectivityRadius_spec Λ).1
  let B := twoHoleOwnRegular g₀
  have hB : ContDiffOn ℝ ∞ B (ball 0 ρ) := twoHoleOwnRegular_smooth g₀
  let a := fun l : ℕ => (l : ℝ)⁻¹
  let H := cfinalGDHessian (fun z => ‖z‖⁻¹) x
  refine ⟨fun l => H + a l ^ 3 • cfinalGDHessian B (a l • x), ?_, ?_⟩
  · have ha : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hax : Tendsto (fun l => a l • x) atTop (𝓝 (0 : Phys)) := by
      simpa using ha.smul (tendsto_const_nhds (x := x))
    have h0 := hB.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hcont : ContinuousAt (cfinalGDHessian B) 0 := by
      change ContinuousAt (fun y i j => fderiv ℝ
        (fun z => fderiv ℝ B z (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1))
        (0 : Phys)
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
      exact (smooth_partial (smooth_partial h0 (EuclideanSpace.single j 1))
        (EuclideanSpace.single i 1)).continuousAt
    have hlim := (tendsto_const_nhds (x := H)).add
      ((ha.pow 3).smul (hcont.tendsto.comp hax))
    simpa only [zero_pow (by norm_num : 3 ≠ 0), zero_smul, add_zero, Function.comp_def] using hlim
  · obtain ⟨L, hL⟩ := exists_nat_gt (‖x‖ / ρ)
    filter_upwards [eventually_ge_atTop L] with l hlL
    intro hl M E g
    have hlp : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    have hfit : ‖x‖ < (l : ℝ) * ρ :=
      (div_lt_iff₀ hρ).mp (hL.trans_le (Nat.cast_le.mpr hlL))
    have hu : x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)) := by
      rw [mem_ball_zero_iff, BlobBudget.window_supercell_injectivity]
      exact hfit
    let S := Λ.supercell l hl
    let U := ball (0 : Phys) (greenInjectivityRadius S) ∩ ({0}ᶜ : Set Phys)
    have hopen : IsOpen U := isOpen_ball.inter isClosed_singleton.isOpen_compl
    have hxu : x ∈ U := ⟨hu, hx⟩
    let T := a l • ContinuousLinearMap.id ℝ Phys
    have hmap : MapsTo T U (ball 0 ρ) := by
      intro z hz
      have hz' := mem_ball_zero_iff.mp hz.1
      change ‖z‖ < greenInjectivityRadius (Λ.supercell l hl) at hz'
      rw [BlobBudget.window_supercell_injectivity] at hz'
      change (l : ℝ)⁻¹ • z ∈ ball (0 : Phys) (greenInjectivityRadius Λ)
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlp).le,
        ← div_eq_inv_mul, div_lt_iff₀ hlp, mul_comm]
      exact hz'
    let f := fun z : Phys => ‖z‖⁻¹
    let p := fun z : Phys => a l * B (a l • z)
    have hf : ContDiffOn ℝ ∞ f U :=
      (contDiffOn_id.norm ℝ (fun z (hz : z ∈ U) => hz.2)).inv
        (fun z hz => norm_ne_zero_iff.mpr hz.2)
    have hp : ContDiffOn ℝ ∞ p U :=
      contDiffOn_const.mul (hB.comp T.contDiff.contDiffOn hmap)
    have he : S.lift g.value =ᶠ[𝓝 x] (f + p) := by
      filter_upwards [hopen.mem_nhds hxu] with z hz
      rw [twoHoleOwnRegular_expansion g hz.1 hz.2,
        twoHole_regular_scale hG g₀ l hl E.cell.green_eq g hz.1] <;> rfl
    have hF : ContDiffAt ℝ ∞ (S.lift g.value) x :=
      ((hf.add hp).contDiffAt (hopen.mem_nhds hxu)).congr_of_eventuallyEq he
    have heq : twoHoleHessian (S.lift g.value) x =
        twoHoleHessian f x + a l ^ 3 • twoHoleHessian B (a l • x) := by
      rw [hessian_congr he, hessian_add hopen hf hp hxu]
      exact congrArg (fun D => twoHoleHessian f x + D) (hessian_scale (a l) B x)
    intro i j
    change cfinalGDHessian f x i j + a l ^ 3 * cfinalGDHessian B (a l • x) i j =
      cfinalGDHessian (S.lift g.value) x i j
    have hb : ContDiffAt ℝ ∞ B (a l • x) :=
      hB.contDiffAt (isOpen_ball.mem_nhds (hmap hxu))
    rw [matrix_read (hf.contDiffAt (hopen.mem_nhds hxu)), matrix_read hb, matrix_read hF, heq] <;>
      rfl

end ThermalCrystals.Ground
