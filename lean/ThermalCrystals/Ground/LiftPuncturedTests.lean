import ThermalCrystals.Ground.LiftPunctureGate
import ThermalCrystals.Ground.LiftPhysicalDriftBudget

/-! # Compact tests away from the lifted origin are dense for first derivatives -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ}

private theorem divRadius_memLp (hn : 2<n) (φ : Space n → ℝ) (hp : Continuous φ) (hc : HasCompactSupport φ) :
    MemLp (fun x => |φ x| * ‖x‖⁻¹) 2 volume := by
  have : NeZero n := ⟨by omega⟩
  let v := fun x : Space n => (‖x‖⁻¹)^2
  have loc : LocallyIntegrable v volume := by
    have d₀ : 1≤Module.finrank ℝ (Space n) := by simp only [Space,finrank_euclideanSpace_fin]; omega
    have d₂ : (2:ℝ)<Module.finrank ℝ (Space n) := by simp only [Space,finrank_euclideanSpace_fin]; exact_mod_cast hn
    apply locallyIntegrable_of_norm_le_rpow (C:=1) d₀ d₂ _ (by dsimp [v]; fun_prop)
    filter_upwards with x
    simp [v,Real.rpow_neg (norm_nonneg x),inv_pow]
  have p : Integrable (fun x => (φ x*φ x) • v x) :=
    loc.integrable_smul_left_of_hasCompactSupport (hp.mul hp) hc.mul_right
  apply (memLp_two_iff_integrable_sq_norm (by fun_prop : AEStronglyMeasurable (fun x : Space n => |φ x| * ‖x‖⁻¹) volume)).2
  apply p.congr
  filter_upwards with x
  simp [v,Real.norm_eq_abs,mul_pow,sq_abs,←sq]

private theorem toLp_limit {s : ℕ → Space n → ℝ} {f B : Space n → ℝ}
    (ms : ∀ m, MemLp (s m) 2 volume) (mf : MemLp f 2 volume) (mb : MemLp B 2 volume)
    (bound : ∀ m, ∀ᵐ x ∂volume, |s m x-f x| ≤ B x)
    (ev : ∀ᵐ x ∂volume, (fun m => s m x)=ᶠ[atTop] fun _ => f x) :
    Tendsto (fun m => (ms m).toLp (s m)) atTop (𝓝 (mf.toLp f)) := by
  have dom : Integrable (fun x => ‖B x‖^2) := (memLp_two_iff_integrable_sq_norm mb.aestronglyMeasurable).mp mb
  have lim : Tendsto (fun m => ∫ x, (s m x-f x)^2) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => ‖B x‖^2)
      (F:=fun m x => (s m x-f x)^2) (f:=fun _ => (0:ℝ))
      (fun m => (((ms m).aestronglyMeasurable.aemeasurable.sub mf.aestronglyMeasurable.aemeasurable).pow_const 2).aestronglyMeasurable) dom
      (fun m => (bound m).mono (fun x hx => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,←sq_abs (s m x-f x)]
        exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hx.trans (le_abs_self _)))) (by
        filter_upwards [ev] with x hx
        exact tendsto_const_nhds.congr' (hx.mono (fun m hm => by simp [hm])))
    simpa only [integral_zero] using h
  have norm2 (m : ℕ) : ‖(ms m).toLp (s m)-mf.toLp f‖^2=(∫ x, (s m x-f x)^2) := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((ms m).toLp (s m)) (mf.toLp f),(ms m).coeFn_toLp,mf.coeFn_toLp] with x a b c
    simp only [a,Pi.sub_apply,b,c,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have result := (Real.continuous_sqrt.tendsto 0).comp lim
  simpa only [Function.comp_def,←norm2,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using result

open private zero_germ unitBump from ThermalCrystals.Ground.LiftPunctureGate

/-- One sequence preserves compact support inside the chart and converges in
L² for the test and every Cartesian derivative. It also preserves radiality. -/
theorem punctured_test_approximation (hn : 2<n) (φ : Space n → ℝ) (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ s : ℕ → Cutoff n, (∀ m, tsupport (⇑(s m))⊆tsupport φ ∧ 0∉tsupport (⇑(s m))) ∧
    (∀ m, ∀ x y, ‖x‖=‖y‖ → φ x=φ y → s m x=s m y) ∧
    Tendsto (fun m => jetColumn (⇑(s m))) atTop (𝓝 (jetColumn φ)) ∧
    ∀ v : Space n, Tendsto (fun m => jetColumn (fun x => fderiv ℝ (⇑(s m)) x v))
      atTop (𝓝 (jetColumn (fun x => fderiv ℝ φ x v))) := by
  have : NeZero n := ⟨by omega⟩
  let s (m : ℕ) : Cutoff n := ⟨fun x => punctureGate m x*φ x,(punctureGate_smooth m).mul hs,hc.mul_left,fun _ _ => trivial⟩
  have eq (m : ℕ) (x : Space n) : s m x=punctureGate m x*φ x := rfl
  have ev (x : Space n) (hx : x≠0) : ∀ᶠ m : ℕ in atTop, (⇑(s m))=ᶠ[𝓝 x] φ :=
    (punctureGate_eventually hx).mono (fun m hm => hm.mono (fun y hy => by rw [eq,hy,one_mul]))
  have g0 (m : ℕ) (x : Space n) : |punctureGate m x-1|≤1 := by
    simp only [punctureGate,sub_sub_cancel_left,abs_neg,abs_of_nonneg unitBump.nonneg]
    exact unitBump.le_one
  have der (m : ℕ) (x v : Space n) : fderiv ℝ (⇑(s m)) x v=
      punctureGate m x * fderiv ℝ φ x v + φ x * fderiv ℝ (punctureGate m) x v := by
    change fderiv ℝ (fun z => punctureGate m z*φ z) x v=_
    rw [fderiv_fun_mul ((punctureGate_smooth m).differentiable (by simp) x) (hs.differentiable (by simp) x)]
    simp
  have val := hs.continuous.memLp_of_hasCompactSupport (μ:=volume) (p:=2) hc
  have mt (m : ℕ) := (s m).continuous.memLp_of_hasCompactSupport (μ:=volume) (p:=2) (s m).hasCompactSupport
  refine ⟨s,fun m => ⟨tsupport_mul_subset_right,notMem_tsupport_iff_eventuallyEq.mpr
    ((zero_germ (n:=n) m).mono (fun x h => by rw [eq,h,zero_mul]; rfl))⟩,
    fun m x y h q => by simp only [eq,punctureGate,h,q],?_,?_⟩
  · have h := toLp_limit mt val val.norm (fun m => ae_of_all _ (fun x => by
      change |punctureGate m x*φ x-φ x|≤‖φ x‖
      rw [←sub_one_mul,abs_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (g0 m x))) (by
        filter_upwards [volume.ae_ne (0:Space n)] with x hx
        exact (ev x hx).mono (fun m hm => hm.eq_of_nhds))
    simpa only [jetColumn,dite_eq_left (mt _),dite_eq_left val] using h
  · intro v
    let p := fun x => fderiv ℝ φ x v
    have mp : MemLp p 2 volume := ((hs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
    let q := fun m x => fderiv ℝ (⇑(s m)) x v
    have mq (m : ℕ) : MemLp (q m) 2 volume := (((s m).contDiff.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport ((s m).hasCompactSupport.fderiv_apply ℝ v)
    obtain ⟨C,C0,db⟩ := punctureGate_derivative_bound
    let B := fun x => |p x|+(C*‖v‖)*(|φ x| * ‖x‖⁻¹)
    have mb : MemLp B 2 volume := mp.norm.add ((divRadius_memLp hn φ hs.continuous hc).const_mul _)
    have bound (m : ℕ) : ∀ᵐ x ∂volume, |q m x-p x|≤B x := by
      filter_upwards [volume.ae_ne (0:Space n)] with x hx
      have a := mul_le_mul_of_nonneg_right (g0 m x) (abs_nonneg (p x))
      have b := mul_le_mul_of_nonneg_left (db n m x v hx) (abs_nonneg (φ x))
      change |fderiv ℝ (⇑(s m)) x v-p x|≤_
      rw [der,show punctureGate m x*fderiv ℝ φ x v+φ x*fderiv ℝ (punctureGate m) x v-p x=
          (punctureGate m x-1)*p x+φ x*fderiv ℝ (punctureGate m) x v by dsimp [p]; ring]
      apply (abs_add_le ..).trans
      simp only [abs_mul,one_mul] at a ⊢
      dsimp only [B]
      linarith only [a,show |φ x| * |fderiv ℝ (punctureGate m) x v|≤(C*‖v‖)*(|φ x| * ‖x‖⁻¹) from b.trans_eq (by ring)]
    have h := toLp_limit mq mp mb bound (by
      filter_upwards [volume.ae_ne (0:Space n)] with x hx
      exact (ev x hx).mono (fun m hm => congrArg (fun L : Space n →L[ℝ] ℝ => L v) hm.fderiv_eq))
    simpa only [q,p,jetColumn,dite_eq_left (mq _),dite_eq_left mp] using h

end ThermalCrystals.Ground.LiftRegularity
