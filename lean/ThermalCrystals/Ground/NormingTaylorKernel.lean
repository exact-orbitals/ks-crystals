module

public import ThermalCrystals.Ground.NormingTaylorReproduction

/-! # Signed higher directional derivatives of compact radial averages -/

@[expose] public noncomputable section
open Metric Set MeasureTheory Filter
open scoped ContDiff Topology Convolution
namespace ThermalCrystals.Ground
open Interacting

private theorem convolution_first {f k : Phys → ℝ} (hf : LocallyIntegrable f volume)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) (x v : Phys) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] k) x v =
      ∫ t, f t * fderiv ℝ k (x-t) v := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  rw [(hc.hasFDerivAt_convolution_right L hf (hk.of_le (by simp)) x).fderiv]
  let D := L.precompR Phys
  have hi := (hc.fderiv (𝕜:=ℝ)).convolutionExists_right D hf (hk.continuous_fderiv (by simp)) x
  change (∫ t, D (f t) (fderiv ℝ k (x-t))) v=_
  exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi).symm

/-- All positive or zero order derivatives fall on the fixed compact kernel. No
growth condition at infinity is needed on the locally integrable scalar field. -/
theorem norming_convolution_tensor {f κ : Phys → ℝ} (hf : LocallyIntegrable f volume)
    (sm : ContDiff ℝ ∞ κ) (hc : HasCompactSupport κ) (d : ℕ) (dir : Fin d → Phys) (x : Phys) :
    iteratedFDeriv ℝ d (f ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] κ) x dir =
      ∫ t, f t * iteratedFDeriv ℝ d κ (x-t) dir := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    let L := ContinuousLinearMap.mul ℝ ℝ
    let v := Fin.tail dir
    let k := fun z => iteratedFDeriv ℝ d κ z v
    let Ev := ContinuousMultilinearMap.apply ℝ _ ℝ v
    have sk : ContDiff ℝ ∞ k := Ev.contDiff.comp (sm.iteratedFDeriv_right (by simp))
    have ck : HasCompactSupport k := (hc.iteratedFDeriv d).comp_left (g:=Ev) (map_zero _)
    have Sc : ContDiff ℝ ∞ (f ⋆[L,volume] κ) := hc.contDiff_convolution_right L hf sm
    have ds (y : Phys) := (Sc.iteratedFDeriv_right (i:=d) (m:=∞) (by simp)).differentiable (by simp) y
    have Eq : (fun y => iteratedFDeriv ℝ d (f ⋆[L,volume] κ) y v) = f ⋆[L,volume] k := funext fun y => ih v y
    rw [(ds x).iteratedFDeriv_succ_apply_left',Eq,convolution_first hf sk ck]
    apply integral_congr_ae
    filter_upwards with t
    rw [((sm.iteratedFDeriv_right (i:=d) (m:=∞) (by simp)).differentiable (by simp) (x-t)).iteratedFDeriv_succ_apply_left']

private theorem convolution_first_left {f κ : Phys → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hκ : ContDiff ℝ ∞ κ) (x v : Phys) :
    fderiv ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] κ) x v =
      ((fun z => fderiv ℝ f z v) ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] κ) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  rw [(hc.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hκ.continuous.locallyIntegrable x).fderiv]
  let D := L.precompL Phys
  have ik : LocallyIntegrable κ volume := hκ.continuous.locallyIntegrable
  have hi := (hc.fderiv (𝕜:=ℝ)).convolutionExists_left D (hf.continuous_fderiv (by simp)) ik x
  change (∫ t, D (fderiv ℝ f t) (κ (x-t))) v=_
  exact ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi).symm

/-- A radial mean up to a constant expresses every positive-order tensor as a
signed, compact average of the original gradient. The kernel is independent of
the potential and the background constant. -/
theorem norming_radial_tensor {P κ : Phys → ℝ} (sm : ContDiff ℝ ∞ P) {r : ℝ}
    (hκ : GreenSmear r κ) (C : ℝ) (mean : ∀ᶠ x : Phys in 𝓝 0,
      (∫ t, P (x+t) ∂twoHoleRadialLaw κ)=P x-C) (d : ℕ) (dir : Fin (d+1) → Phys) :
    iteratedFDeriv ℝ (d+1) P 0 dir =
      ∫ t in closedBall (0:Phys) r, fderiv ℝ P t (dir (Fin.last d))*
        iteratedFDeriv ℝ d κ (-t) (Fin.init dir) := by
  let b : ContDiffBump (0:Phys) := ⟨r+2,r+3,by linarith [hκ.radius_pos],by linarith⟩
  let p := fun t => b t*P t
  have sp : ContDiff ℝ ∞ p := b.contDiff.mul sm
  have cp : HasCompactSupport p := b.hasCompactSupport.mul_right
  let L := ContinuousLinearMap.mul ℝ ℝ
  have gid : (p ⋆[L,volume] κ) =ᶠ[𝓝 0] fun x => P x-C := by
    filter_upwards [mean,isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1))] with x he hx
    rw [←he,integral_twoHoleRadialLaw hκ]
    let f := fun t => κ t*P (x+t)
    have eq (t : Phys) : p t*κ (x-t) = f (t-x) := by
      have symm : κ (t-x)=κ (x-t) := hκ.radial _ _ (norm_sub_rev ..)
      simp only [f,add_sub_cancel,symm]
      by_cases h : κ (x-t)=0
      · simp [h]
      have bound := mem_ball_zero_iff.mp (hκ.support_ball h)
      have tx := norm_sub_le x (x-t)
      rw [sub_sub_cancel] at tx
      have bin : b t=1 := b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (show ‖t‖≤r+2 by
        linarith only [bound,tx,mem_ball_zero_iff.mp hx]))
      simp [p,bin,mul_comm]
    exact (integral_congr_ae (ae_of_all _ eq)).trans (integral_sub_right_eq_self f x)
  let v := dir (Fin.last d)
  let g := fun z => fderiv ℝ p z v
  have deriv : (fun y => fderiv ℝ P y v) =ᶠ[𝓝 0] g ⋆[L,volume] κ := by
    filter_upwards [gid.fderiv (𝕜:=ℝ)] with y he
    have e := congrArg (fun T : Phys →L[ℝ] ℝ => T v) he
    have cc : fderiv ℝ (fun _ : Phys => C) y=0 := (hasFDerivAt_const C y).fderiv
    rw [fderiv_fun_sub (sm.differentiable (by simp) _) (differentiableAt_const C),cc,sub_zero] at e
    exact e.symm.trans (convolution_first_left sp cp hκ.smooth y v)
  let E := ContinuousLinearMap.apply ℝ ℝ v
  have field : iteratedFDeriv ℝ (d+1) P 0 dir =
      iteratedFDeriv ℝ d (fun z => fderiv ℝ P z v) 0 (Fin.init dir) := by
    rw [iteratedFDeriv_succ_apply_right]
    change _ = iteratedFDeriv ℝ d (E ∘ fderiv ℝ P) 0 _
    rw [E.iteratedFDeriv_comp_left (sm.fderiv_right (m:=∞) (by simp)).contDiffAt (by simp)]
    rfl
  have cg : Continuous g := (sp.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [field,(deriv.iteratedFDeriv ℝ d).eq_of_nhds,norming_convolution_tensor cg.locallyIntegrable hκ.smooth hκ.hasCompactSupport]
  simp only [zero_sub]
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ closedBall (0:Phys) r
  · rw [indicator_of_mem ht]
    have interior : t ∈ ball (0:Phys) (r+2) := mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp ht])
    have eq : p =ᶠ[𝓝 t] P := by
      filter_upwards [isOpen_ball.mem_nhds interior] with u hu
      simp only [p,b.one_of_mem_closedBall (show u ∈ closedBall 0 b.rIn from ball_subset_closedBall hu),one_mul]
    rw [show g t=fderiv ℝ P t v from congrArg (fun T : Phys →L[ℝ] ℝ => T v) eq.fderiv_eq]
  · rw [indicator_of_notMem ht]
    have notSup : -t∉tsupport κ := by
      intro hs
      have hc := closure_minimal (hκ.support_ball.trans ball_subset_closedBall) isClosed_closedBall hs
      apply ht
      simpa only [mem_closedBall_zero_iff,norm_neg] using hc
    have hzero : iteratedFDeriv ℝ d κ (-t)=0 := by
      by_contra hn
      exact notSup (support_iteratedFDeriv_subset d hn)
    simp [hzero]
end ThermalCrystals.Ground
