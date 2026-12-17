import ThermalCrystals.Ground.ShortGauge

noncomputable section
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.JOrigin
open AxisBootstrap

/-- Two extra powers of the tag radius give centred gain in any transferred
degree. At fixed tag coordinate only the receiver profile and gauge vary. -/
theorem high_gain (q : ℕ) {e : ℕ} (κ ζ : ℝ) (W : MixedSobolev.Row e) :
    let f := fun z : Chart q => ((‖z.1‖^2 : ℝ) : ℂ) *
      radialTransfer e q (fun w => formGauge κ ζ w * MixedSobolev.representative W w) z
    Continuous f ∧ CentredGain f := by
  let m := fun z : Chart q => ‖z.1‖ • chartUnit e
  let T := fun z : Chart q => (m z, z.2)
  let G := fun z : Chart q => formGauge κ ζ (T z)
  let S := fun z : Chart q => MixedSobolev.representative W (T z)
  let R := fun z : Chart q => ((‖z.1‖ ^ 2 : ℝ) : ℂ)
  have cm : Continuous m := continuous_fst.norm.smul continuous_const
  have ct : Continuous T := cm.prodMk continuous_snd
  have ht : Tendsto T (𝓝 0) (𝓝 0) := ct.tendsto' 0 0 (by ext <;> simp [T,m])
  have cg : Continuous G := by
    have c : Continuous (formGauge (d := e) κ ζ) := by unfold formGauge; fun_prop
    exact c.comp ct
  have cs : Continuous S := (MixedSobolev.representative_continuous W).comp ct
  have cr : Continuous R := by unfold R; fun_prop
  change Continuous (fun z => R z * (G z * S z)) ∧ CentredGain (fun z => R z * (G z * S z))
  refine ⟨cr.mul (cg.mul cs), ?_⟩
  have small : R =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) := by
    have half : Tendsto (fun z : Chart q => ‖z.1‖ ^ (1/2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have hc := (continuous_fst.norm : Continuous fun z : Chart q => ‖z.1‖).rpow_const
        (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1/2))
      simpa [Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0)] using hc.tendsto 0
    have ho := ((isLittleO_one_iff ℝ).mpr half).mul_isBigO
      (isBigO_refl (fun z : Chart q => ‖z.1‖ ^ (3/2 : ℝ)) (𝓝 0))
    apply IsLittleO.of_norm_left
    refine ho.norm_left.congr' (Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => by simp)
    simp only [R]
    rw [Complex.norm_real, ← Real.rpow_add' (norm_nonneg _) (by norm_num),
      show (1/2 : ℝ) + 3/2 = 2 by norm_num, Real.rpow_two]
  have weighted (u : Chart q → ℂ) (cu : Continuous u) :
      (fun z => R z * u z) =o[𝓝 0] fun z => ‖z.1‖ ^ (3/2 : ℝ) :=
    (small.mul_isBigO ((cu.tendsto 0).isBigO_one ℝ)).congr_right fun _ => mul_one _
  refine ⟨weighted _ (cg.mul cs), ?_⟩
  have gauge : (fun z : Chart q => G z - G (z.1,0)) =O[𝓝 0]
      fun z => ‖z.2‖ ^ (1/2 : ℝ) :=
    (formGauge_modulus (d := e) κ ζ).comp_tendsto ht
  have osc : (fun z : Chart q => S z - S (z.1,0)) =O[𝓝 0]
      fun z => ‖z.2‖ ^ (1/2 : ℝ) := by
    let v := fun z : Chart q => MixedSobolev.tagProfile W (m z)
    have cv : Continuous v := (MixedSobolev.tagProfile_critical W).2.1.comp cm
    obtain ⟨C,hC,eval⟩ := receiverValue_holder
    refine IsBigO.of_bound (C * (‖v 0‖ + 1)) ?_
    filter_upwards [(cv.norm.tendsto 0).eventually (ge_mem_nhds (lt_add_one _))] with z hz
    change ‖MixedSobolev.representative W (m z,z.2) -
      MixedSobolev.representative W (m z,0)‖ ≤ _
    rw [MixedSobolev.representative_eq_receiverValue,
      MixedSobolev.representative_eq_receiverValue,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact (eval (v z) z.2).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hC) (by positivity))
  have cs₀ : Continuous (fun z : Chart q => S (z.1,0)) :=
    cs.comp (continuous_fst.prodMk continuous_const)
  have first := (weighted G cg).mul_isBigO osc
  have second := (weighted _ cs₀).mul_isBigO gauge
  refine (first.add second).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [R]
  ring

end ThermalCrystals.Ground.JOrigin
