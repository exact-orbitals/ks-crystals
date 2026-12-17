import ThermalCrystals.QuotientLevelSmallnessSobolev

/-! One physical-ball level step, using the actual local weak derivatives and Caccioppoli estimate. -/
open MeasureTheory Filter Set Topology Metric
open scoped InnerProductSpace ENNReal
noncomputable section
namespace ThermalCrystals.Interior
open RealAnalysis.C2WeakGradient RealAnalysis.H1 CoulombSystems

def superlevel (c : Phys) (r : ℝ) (U : Phys → ℝ) (k : ℝ) : Set Phys :=
  ball c r ∩ {x | k < U x}

theorem superlevel_finite (c : Phys) (r : ℝ) (U : Phys → ℝ) (k : ℝ) :
    volume (superlevel c r U k) < ∞ :=
  (measure_mono inter_subset_left).trans_lt measure_ball_lt_top

private theorem superlevel_null {c : Phys} {R r k : ℝ} {U : Phys → ℝ} (hr : r ≤ R)
    (hu : MemLp U 2 (volume.restrict (ball c R))) :
    NullMeasurableSet (superlevel c r U k) volume := by
  let B := ball c R
  have hu' : MemLp (B.indicator U) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hu
  have he : superlevel c r U k = ball c r ∩ {x | k < B.indicator U x} := by
    ext x
    by_cases hx : x ∈ ball c r
    · have heq : B.indicator U x = U x := indicator_of_mem (ball_subset_ball hr hx) _
      simp [superlevel,hx,heq]
    · simp [superlevel,hx]
  rw [he]
  exact measurableSet_ball.nullMeasurableSet.inter
    (nullMeasurableSet_lt aemeasurable_const hu'.aestronglyMeasurable.aemeasurable)

private theorem segment_integral {s : Set Phys} (hs : NullMeasurableSet s volume)
    (C : ℝ) : (∫ x, s.indicator (fun _ => C) x) = C * volume.real s := by
  rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul,mul_comm]

private theorem sixth_mass {f : Phys → ℝ} (hf : MemLp f 6 volume) :
    (∫ x, ‖f x‖^6) = (eLpNorm f 6 volume).toReal^6 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _),
    ← Real.rpow_natCast,← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

private theorem cutoff_gradient_sq (q z : ℝ) (G V : Phys) (hq : q ∈ Icc 0 1) (hz : 0 ≤ z) :
    ‖q^2 • G + (2*q*z) • V‖^2 ≤ 2*(q^2*‖G‖^2) + 8*(z^2*‖V‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (q^2 • G) ((2*q*z) • V)) 2
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg q),
    abs_of_nonneg (by positivity [hq.1] : 0 ≤ 2*q*z)] at h
  have hq' : q^2 ≤ q := by nlinarith only [mul_nonneg hq.1 (sub_nonneg.mpr hq.2)]
  have h₁ := mul_le_mul_of_nonneg_right hq' (norm_nonneg G)
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq.2 hz) (norm_nonneg V)
  have h₃ : q^2*‖G‖ + 2*q*z*‖V‖ ≤ q*‖G‖ + 2*z*‖V‖ := by linarith only [h₁,h₂]
  have h₄ := pow_le_pow_left₀ (by positivity [hq.1] : 0 ≤ q^2*‖G‖ + 2*q*z*‖V‖) h₃ 2
  nlinarith only [h,h₄,sq_nonneg (q*‖G‖ - 2*z*‖V‖)]

theorem level_step {c : Phys} {R r t ell Λ K k l H M S : ℝ} {U : Phys → ℝ}
    {D : Fin 3 → Phys → ℝ} (hpart : ∀ i, HasWeakPartialOn U (D i) (ball c R) i)
    (hEnergy : BallLevelEnergy c R U D ell Λ K) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hK : 0 ≤ K) (htr : t ≤ r) (hrR : r ≤ R) (hH : 0 ≤ H) (hkl : k < l)
    (hcap : ∀ᵐ x ∂volume.restrict (ball c r), U x ≤ k+H)
    {q : Phys → ℝ} (hq : q ∈ testFns (ball c r))
    (hq01 : ∀ x, q x ∈ Icc 0 1) (hqOne : ∀ x ∈ ball c t, q x = 1)
    (_hM : 0 ≤ M) (hqM : ∀ x, ‖gradient q x‖ ≤ M) (hS : 0 ≤ S)
    (hSob : ∀ {u : Phys → ℝ} {G : Phys → Phys}, IsH1Gradient u G → HasCompactSupport u →
      MemLp u 6 volume ∧ (eLpNorm u 6 volume).toReal^2 ≤ S*(∫ x, ‖G x‖^2)) :
    (l-k)^6 * volume.real (superlevel c t U l) ≤
      (S*((8*Λ/ell+8)*H^2*M^2 + (4*K/ell)*H)*volume.real (superlevel c r U k))^3 := by
  classical
  let B := ball c R
  let w := B.indicator (fun x => U x-k)
  let z := fun x => max (w x) 0
  let G := derivativeField (fun i => B.indicator (D i))
  let η := fun x => q x^2*z x
  let J := fun x => if 0 < w x then q x^2 • G x + (2*q x*z x) • gradient q x else 0
  let A := superlevel c r U k
  let A' := superlevel c t U l
  have hA : NullMeasurableSet A volume := superlevel_null hrR (hpart 0).1
  have hA' : NullMeasurableSet A' volume := superlevel_null (htr.trans hrR) (hpart 0).1
  have hfA : volume A ≠ ∞ := (superlevel_finite ..).ne
  have hqb := testFns_mono (ball_subset_ball hrR) hq
  have hη : IsH1Gradient η J := level_cutoff_h1 hpart hqb
  have supη : Function.support η ⊆ Function.support q := by
    intro x hx hq0
    exact hx (by simp [η,hq0])
  obtain ⟨h6,hsix⟩ := hSob hη (hq.2.1.mono supη)
  have hE := hEnergy k q hqb
  let X := fun x => if 0 < w x then q x^2*‖G x‖^2 else 0
  let Y := fun x => z x^2*‖gradient q x‖^2
  change ell*(∫ x, X x) ≤ 4*Λ*(∫ x, Y x) + 2*K*(∫ x, η x) at hE
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hw : MemLp w 2 volume := (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr
    ((hpart 0).1.sub (memLp_const k (μ := volume.restrict B)))
  have hz : MemLp z 2 volume := hw.pos_part
  have hg : MemLp G 2 volume := field_mem (fun i =>
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr (hpart i).2.1)
  have hgb := (ProbeFree.test_gradient_continuous (testFns_mono (subset_univ _) hq)).memLp_top_of_hasCompactSupport
    (ProbeFree.test_gradient_hasCompactSupport (testFns_mono (subset_univ _) hq)) volume
  have hX : Integrable X volume := by
    have hd : MemLp (fun x => q x*‖G x‖) 2 volume :=
      (hq.1.continuous.memLp_top_of_hasCompactSupport hq.2.1 volume).fun_mul hg.norm
    have hi := hd.integrable_sq.indicator₀ (nullMeasurableSet_lt (aemeasurable_const (b:=(0:ℝ))) hw.aestronglyMeasurable.aemeasurable)
    convert hi using 1
    funext x; by_cases hx : 0 < w x <;> simp [X,Set.indicator,hx,mul_pow]
  have hY : Integrable Y volume := by
    have hi : MemLp (fun x => z x*‖gradient q x‖) 2 volume := hz.fun_mul hgb.norm
    simpa only [Y,mul_pow] using hi.integrable_sq
  have hgrad : (∫ x, ‖J x‖^2) ≤ 2*(∫ x, X x) + 8*(∫ x, Y x) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_add (hX.const_mul _) (hY.const_mul _)]
    apply integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) ((hX.const_mul _).add (hY.const_mul _))
    apply ae_of_all; intro x
    by_cases hx : 0 < w x
    · simpa only [J,X,Y,Pi.add_apply,ite_eq_left hx] using cutoff_gradient_sq (q x) (z x) (G x) (gradient q x)
        (hq01 x) (le_max_right ..)
    · simp [J,X,Y,z,hx,max_eq_right (le_of_not_gt hx)]
  have caps : ∀ᵐ x ∂volume, Y x ≤ A.indicator (fun _ => H^2*M^2) x ∧ η x ≤ A.indicator (fun _ => H) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp hcap] with x hx
    by_cases hr : x ∈ ball c r
    · have hwx : w x = U x-k := indicator_of_mem (ball_subset_ball hrR hr) _
      by_cases hk : k < U x
      · have hax : x ∈ A := ⟨hr,hk⟩
        have hz0 : 0 ≤ z x := le_max_right ..
        have hzH : z x ≤ H := by dsimp [z]; rw [hwx]; exact max_le (by linarith [hx hr]) hH
        simp only [indicator_of_mem hax, Y, η]
        refine ⟨mul_le_mul (pow_le_pow_left₀ hz0 hzH _) (pow_le_pow_left₀ (norm_nonneg _) (hqM x) _) (sq_nonneg _) (sq_nonneg _),?_⟩
        have hq1 := pow_le_pow_left₀ (hq01 x).1 (hq01 x).2 2
        nlinarith only [mul_le_mul_of_nonneg_right hq1 hz0,hzH]
      · have hz0 : z x = 0 := by simp [z,hwx,max_eq_right (sub_nonpos.mpr (le_of_not_gt hk))]
        have hax : x ∉ A := fun h => hk h.2
        simp [η,Y,hz0,indicator_of_notMem hax]
    · have ht : x ∉ tsupport q := fun h => hr (hq.2.2 h)
      have hax : x ∉ A := fun h => hr h.1
      have hq0 := image_eq_zero_of_notMem_tsupport ht
      have hg0 : gradient q x = 0 := by simp [gradient,fderiv_of_notMem_tsupport ℝ ht]
      simp [η,Y,hq0,hg0,indicator_of_notMem hax]
  have hYcap : (∫ x, Y x) ≤ H^2*M^2*volume.real A := by
    rw [← segment_integral hA]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ((integrable_indicator_iff₀ hA).mpr (integrableOn_const hfA)) (caps.mono fun _ hx => hx.1)
  have hηcap : (∫ x, η x) ≤ H*volume.real A := by
    rw [← segment_integral hA]
    exact integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (le_max_right ..))
      ((integrable_indicator_iff₀ hA).mpr (integrableOn_const hfA)) (caps.mono fun _ hx => hx.2)
  have hEg : (∫ x, ‖J x‖^2) ≤ ((8*Λ/ell+8)*H^2*M^2 + (4*K/ell)*H)*volume.real A := by
    have hXb : (∫ x, X x) ≤ (4*Λ*(H^2*M^2*volume.real A)+2*K*(H*volume.real A))/ell := by
      apply (le_div_iff₀ hell).mpr
      linarith only [hE, mul_le_mul_of_nonneg_left hYcap (by positivity : 0≤4*Λ),
        mul_le_mul_of_nonneg_left hηcap (by positivity : 0≤2*K)]
    calc
      _ ≤ 2*((4*Λ*(H^2*M^2*volume.real A)+2*K*(H*volume.real A))/ell)+8*(H^2*M^2*volume.real A) := by linarith only [hgrad,hXb,hYcap]
      _ = _ := by ring
  have hmeasure : (l-k)^6*volume.real A' ≤ ∫ x, ‖η x‖^6 := by
    rw [← segment_integral hA']
    apply integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (s := A') (f := fun _ => (l-k)^6) (fun _ _ => by positivity) x) (h6.integrable_norm_pow (p := 6) (by decide))
    · apply ae_of_all; intro x
      change A'.indicator (fun _ => (l-k)^6) x ≤ ‖η x‖^6
      by_cases hx : x ∈ A'
      · have hwx : w x = U x-k := indicator_of_mem (ball_subset_ball (htr.trans hrR) hx.1) _
        rw [indicator_of_mem hx]
        have hx' : l-k ≤ ‖η x‖ := by
          rw [show η x = U x-k by simp [η,z,hwx,hqOne x hx.1,max_eq_left (sub_nonneg.mpr (hkl.trans hx.2).le)]]
          exact (sub_le_sub_right hx.2.le k).trans (le_abs_self _)
        exact pow_le_pow_left₀ (sub_nonneg.mpr hkl.le) hx' _
      · simp [indicator_of_notMem hx]
  rw [sixth_mass h6] at hmeasure
  have hfinal := pow_le_pow_left₀ (sq_nonneg _) (hsix.trans (mul_le_mul_of_nonneg_left hEg hS)) 3
  convert hmeasure.trans_eq (by ring : (eLpNorm η 6 volume).toReal^6 = ((eLpNorm η 6 volume).toReal^2)^3) |>.trans hfinal using 1; ring

end ThermalCrystals.Interior
