import ThermalCrystals.Ground.ShortGauge

/-! Separate the receiver axis from a degree-raised Fourier reading. -/
noncomputable section
set_option autoImplicit false
open Metric Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- The receiver evaluation has a uniform half-order modulus. Multiplication
by the receiver gauge preserves the two little-o estimates. -/
private theorem receiver_gain {d : ℕ} (ζ : ℝ)
    (v : Chart d → MixedSobolev.ReceiverRow)
    (small : v =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ))
    (fixed : ∀ z : Chart d, v (z.1,0) = v z) :
    CentredGain (fun z => formGauge 0 ζ z * MixedSobolev.receiverValue (v z) z.2) := by
  obtain ⟨C,_,eval⟩ := receiverValue_holder
  have size (y : Chart d → Phys) :
      (fun z => MixedSobolev.receiverValue (v z) (y z)) =o[𝓝 0]
        fun z => ‖z.1‖ ^ (3/2 : ℝ) := by
    refine IsBigO.trans_isLittleO ?_ small
    exact IsBigO.of_bound C (Eventually.of_forall fun z => (eval (v z) (y z)).1)
  have osc : (fun z => MixedSobolev.receiverValue (v z) z.2 -
      MixedSobolev.receiverValue (v z) 0) =o[𝓝 0]
      fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ) := by
    refine IsBigO.trans_isLittleO ?_ (small.norm_left.mul_isBigO
      (isBigO_refl (fun z : Chart d => ‖z.2‖ ^ (1/2 : ℝ)) (𝓝 0)))
    refine IsBigO.of_bound C (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ ‖v z‖ * ‖z.2‖ ^ (1/2 : ℝ) by positivity),← mul_assoc]
    exact (eval (v z) z.2).2
  have cg : Continuous (formGauge (d := d) 0 ζ) := by unfold formGauge; fun_prop
  have bound := (cg.tendsto 0).isBigO_one ℝ
  refine ⟨(bound.mul_isLittleO (size Prod.snd)).congr_right (fun _ => one_mul _),?_⟩
  have first : (fun z : Chart d => formGauge 0 ζ z * (MixedSobolev.receiverValue (v z) z.2 -
      MixedSobolev.receiverValue (v z) 0)) =o[𝓝 0]
      fun z => ‖z.1‖ ^ (3/2 : ℝ) * ‖z.2‖ ^ (1/2 : ℝ) :=
    (bound.mul_isLittleO osc).congr_right fun _ => one_mul _
  have second := (size (fun _ => 0)).mul_isBigO (formGauge_modulus (d := d) 0 ζ)
  refine (first.add second).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [fixed z]
  ring

/-- Transfer along the chart unit vector after taking the even part. Only
the final identity needs the local radiality of the original reading. -/
theorem even_transfer {d : ℕ} {κ ζ L : ℝ} (W : MixedSobolev.Row (d+1))
    (rad : TagRadialOn (fun z => formGauge κ ζ z * MixedSobolev.representative W z)
      (ball 0 L)) :
    ∃ (π : Phys → ℂ) (ρ : Chart d → ℂ), Continuous π ∧ Continuous ρ ∧ CentredGain ρ ∧ (∀ y, ρ (0,y) = 0) ∧
      ∀ z ∈ ball (0 : Chart d) L,
        radialTransfer (d+1) d (fun w => formGauge κ ζ w * MixedSobolev.representative W w) z =
          (Real.exp (-(κ * ‖z.1‖)) : ℂ) * (π z.2 + ρ z) := by
  obtain ⟨V,_,even,read⟩ := exists_even_row (G := formGauge (d := d+1) κ ζ) rad
    (fun x y => by simp [formGauge])
    (fun _ => Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') W (fun _ _ => rfl)
  let m := fun z : Chart d => ‖z.1‖ • chartUnit (d+1)
  have cm : Continuous m := continuous_fst.norm.smul continuous_const
  have nm (z : Chart d) : ‖m z‖ = ‖z.1‖ := by
    simp [m,norm_smul,chartUnit]
  let S := MixedSobolev.representative V
  have cs : Continuous S := MixedSobolev.representative_continuous V
  let π := fun y : Phys => (Real.exp (-(ζ * ‖y‖)) : ℂ) * S (0,y)
  let ρ := fun z : Chart d => formGauge 0 ζ z * (S (m z,z.2) - S (0,z.2))
  refine ⟨π,ρ,?_,?_,?_,?_,?_⟩
  · simp only [π]
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
      (cs.comp (continuous_const.prodMk continuous_id))
  · have cg : Continuous (formGauge (d := d) 0 ζ) := by unfold formGauge; fun_prop
    simp only [ρ]
    exact cg.mul ((cs.comp (cm.prodMk continuous_snd)).sub
      (cs.comp (continuous_const.prodMk continuous_snd)))
  · let v := fun z : Chart d => MixedSobolev.tagProfile V (m z) - MixedSobolev.tagProfile V 0
    have hm : Tendsto m (𝓝 0) (𝓝 0) := by simpa [m] using cm.tendsto (0 : Chart d)
    have small : v =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) := by
      simpa only [v,Function.comp_def,nm] using
        (MixedSobolev.even_tagProfile_remainder V even).2.comp_tendsto hm
    simpa only [v,ρ,S,MixedSobolev.representative_eq_receiverValue,
      MixedSobolev.receiverValue_sub] using receiver_gain ζ v small (fun _ => rfl)
  · intro y
    simp [ρ,m]
  · intro z hz
    have fit : (m z,z.2) ∈ ball (0 : Chart (d+1)) L := by
      simpa only [mem_ball_zero_iff,Prod.norm_def,nm] using hz
    refine (read _ fit).trans ?_
    change formGauge κ ζ (m z,z.2) * S (m z,z.2) = _
    simp only [π,ρ,formGauge,nm,neg_zero,zero_mul,zero_sub,neg_mul]
    rw [sub_eq_add_neg (-(κ * ‖z.1‖)),Real.exp_add,Complex.ofReal_mul]
    ring

end ThermalCrystals.Ground.JOrigin
