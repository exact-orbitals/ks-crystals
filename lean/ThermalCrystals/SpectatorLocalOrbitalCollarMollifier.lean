module

public import ThermalCrystals.SpectatorLocalOrbitalCollarLift
public import ThermalCrystals.SpectatorMollifierSpin
public import ThermalCrystals.SpectatorFixedSpin

/-! # The pairing of a probability density with the cutoff -/

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped InnerProductSpace
namespace ThermalCrystals.Spectator
open Interacting

theorem collar_average_support (S : Lattice) {η : Phys → ℝ} (hη : GreenSmear 1 η) (x : Phys)
    {r : ℝ} (hr : 0<r) (fit : r < greenInjectivityRadius S) (θ : Cell)
    (nonzero : densityAverageTest S hη x hr θ ≠ 0) : θ ∈ greenProjection S '' closedBall x r := by
  obtain ⟨pos,_,right,_,eval⟩ := collar_lift S hr.le fit
  let f := dilatedProfile η r
  have supp : tsupport f ⊆ closedBall 0 r := by
    apply closure_minimal _ isClosed_closedBall
    intro u hu
    have hm : -u ∈ Function.support (fun y => dilatedProfile η r (0-y)) := by
      simpa only [Function.mem_support,zero_sub,neg_neg,f] using hu
    simpa using (ball_subset_closedBall (hη.supportAtScale hr 0 hm))
  let t := greenProjection S x-θ
  let y := pos t
  have nz : f y ≠ 0 := by
    change periodizedSmear S f t ≠ 0 at nonzero
    rwa [eval f supp t] at nonzero
  have small : ‖y‖ ≤ r := by simpa using mem_closedBall.mp (supp (subset_tsupport _ nz))
  have add := greenProjection_add S (x-y) y
  rw [sub_add_cancel,right t] at add
  refine ⟨x-y,mem_closedBall.mpr ?_,?_⟩
  · simpa only [dist_eq_norm,sub_sub_cancel_left,norm_neg] using small
  · exact (eq_sub_of_add_eq add.symm).trans (sub_sub_cancel _ _)

theorem collarOrbital_spin (S : Lattice) {R : ℝ} (hR : 0<R) (s : Fin 2) : modeSpin s (collarOrbital S hR s) := by
  filter_upwards [collarOrbital_ae S hR s] with q h
  intro hs
  rw [h,ite_eq_right hs]

/-- A probability density supported in the ball of radius `R`, with spin `s`, has pairing one with
the cutoff of radius `R`, and it is supported where the cutoff of radius `2R` equals one. -/
theorem collar_mollifier_pair (S : Lattice) {R : ℝ} (hR : 0<R) (fit : 4*R < greenInjectivityRadius S)
    {η : Phys → ℝ} (hη : GreenSmear 1 η) (x : Phys) {r : ℝ} (hr : 0<r) (location : ‖x‖+r≤R)
    (s : Fin 2) :
    let a := spinMollifierAmplitude S hη x hr s
    let f := amplitudeMode S (a*a)
    inner ℂ f (collarOrbital S hR s) = 1 ∧
      ∀ᵐ t ∂spaceSpinMeasure S, collarField S (by positivity : 0<2*R) t.1 ≠ 1 → f t=0 := by
  intro a f
  let g := amplitudeMode S a
  have rfit : r < greenInjectivityRadius S := by linarith [norm_nonneg x]
  have covered (θ : Cell) (nz : densityAverageTest S hη x hr θ ≠ 0) :
      θ ∈ greenProjection S '' closedBall 0 R := by
    obtain ⟨z,hz,q⟩ := collar_average_support S hη x hr rfit θ nz
    refine ⟨z,mem_closedBall.mpr ?_,q⟩
    have tr := dist_triangle z x 0
    have d := mem_closedBall.mp hz
    simpa only [dist_zero_right] using (show dist z 0 ≤ R by simp only [dist_zero_right] at tr ⊢; linarith)
  have vals (t : Cell × Fin 2) (nz : a t≠0) :
      t.2=s ∧ collarField S hR t.1=1 ∧ collarField S (by positivity : 0<2*R) t.1=1 := by
    have sqn : (a t)^2 ≠ 0 := pow_ne_zero _ nz
    rw [show a t^2 = _ from spinMollifierAmplitude_sq S hη x hr s t] at sqn
    split_ifs at sqn with spin
    · exact ⟨spin,collarFields_eq_one S hR fit t.1 (covered _ sqn)⟩
    · exact False.elim (sqn rfl)
  refine ⟨?_,?_⟩
  · have equal : inner ℂ f (collarOrbital S hR s) = inner ℂ g g := by
      rw [L2.inner_def,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [amplitude_ae S (a*a),amplitude_ae S a,collarOrbital_ae S hR s] with t hf hg hw
      change inner ℂ (amplitudeMode S (a*a) t) (collarOrbital S hR s t) =
        inner ℂ (amplitudeMode S a t) (amplitudeMode S a t)
      rw [hf,hg,hw]
      by_cases az : a t = 0
      · simp [az]
      · obtain ⟨hs,one,_⟩ := vals t az
        simp [hs,one,RCLike.inner_apply]
        rw [← Complex.ofReal_pow, sq_abs]; push_cast; ring
    rw [equal,inner_self_eq_norm_sq_to_K,show ‖g‖ = 1 from spinMollifierAmplitude_unit S hη x hr s]
    norm_num
  · filter_upwards [amplitude_ae S (a*a)] with t h
    intro off
    have zero : a t=0 := by_contra fun nz => off (vals t nz).2.2
    change amplitudeMode S (a*a) t=0
    rw [h]
    simp [zero]

end ThermalCrystals.Spectator
