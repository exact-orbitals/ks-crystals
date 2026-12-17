import ThermalCrystals.Ground.AngularHardyTransferRadial
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Measure.OpenPos
import ThermalCrystals.Ground.GenericConormalWeak
import ThermalCrystals.Ground.GenericConormalTraceSphere

/-!
# Dilation trace of the angular coefficients on the chart (2B, T3)

`angCoeff_radial_weak` needs a full weak Cartesian gradient. For T3 only the dilation (conormal)
weak derivative on an open set containing the shell is available. The dilation test of the radial
test function `η(|x|) p(x)` (`p` a homogeneous harmonic polynomial of degree `k`) is
`(r η'(r) + (k + 3) η(r)) p(x)`, the same scalar as the divergence of `x η p`. So every angular
coefficient has the radial weak derivative `r⁻¹ · angCoeff k h` (`angCoeff_radial_of_dilation`).

The logarithmic Sobolev estimate only reads the dilation equation on its outer annulus
(`angCoeff_log_of_dilation_on`, `angular_shell_trace_of_dilation_on`). In particular the column
need not satisfy a distributional equation beyond the chart or across its cutoff boundary.
-/

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal ContDiff Topology InnerProductSpace

namespace ThermalCrystals.Ground

open Module MvPolynomial

open ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem tsupport_radTest_subset (η : ℝ → ℝ) (p : Poly3) :
    tsupport (radTest η p) ⊆ {x : Phys | ‖x‖ ∈ tsupport η} := by
  have h1 : tsupport (radTest η p) ⊆ tsupport (fun x : Phys => η ‖x‖) := by
    apply closure_mono
    intro x hx
    simp only [Function.mem_support, radTest] at hx ⊢
    exact left_ne_zero_of_mul hx
  refine h1.trans ?_
  apply closure_minimal _ ((isClosed_tsupport η).preimage continuous_norm)
  intro x hx
  exact subset_tsupport η hx

private theorem dilation_radTest {d : ℕ} {p : Poly3} (hp : p.IsHomogeneous d)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : tsupport η ⊆ Ioi 0) (hc : HasCompactSupport η)
    (x : Phys) (hx : x ≠ 0) :
    ConormalGenerator.dilation.testDerivative (radTest η p) x + ConormalGenerator.dilation.div * radTest η p x =
      (deriv η ‖x‖ * ‖x‖ + (3 + d : ℝ) * η ‖x‖) * peval p x := by
  have he := peval_euler hp x
  have hn := EuclideanSpace.real_norm_sq_eq x
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hco : ∀ j : Fin 3, ConormalGenerator.coeff .dilation j x = x j := fun j => rfl
  simp only [ConormalGenerator.testDerivative, ConormalGenerator.div_dilation, hco, fderiv_radTest hη hs hc, radTest]
  have h1 : ∑ j : Fin 3, x j * (deriv η ‖x‖ * (x j / ‖x‖) * peval p x + η ‖x‖ * peval (pderiv j p) x) =
      deriv η ‖x‖ * peval p x * (∑ j : Fin 3, (x j)^2) / ‖x‖ + η ‖x‖ * ∑ j : Fin 3, x j * peval (pderiv j p) x := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [h1, he, ← hn]
  field_simp
  ring

/-- **Radial weak derivative of an angular coefficient from a dilation weak derivative.** -/
theorem angCoeff_radial_of_dilation {f h : Phys → H} (hf : LocallyIntegrable f volume)
    (hh : LocallyIntegrable h volume) {Ω : Set Phys}
    (hw : ConormalGenerator.dilation.WeakDerivativeOn Ω f h) (k : SphIdx)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ioi 0)
    (hΩ : ∀ x : Phys, ‖x‖ ∈ tsupport ψ → x ∈ Ω) :
    (∫ r, deriv ψ r • angCoeff k f r) = -∫ r, ψ r • ((r⁻¹ : ℝ) • angCoeff k h r) := by
  let p := Ypoly k
  have hp : p.IsHomogeneous k.1 := isHomogeneous_sphHarmPoly k.1 k.2
  let η (r : ℝ) := ψ r / r ^ (k.1 + 3)
  obtain ⟨hd, hcs, hsub⟩ := div_pow_radial_test hψ hc hs (k.1 + 3)
  let V := radTest η p
  have hV : ContDiff ℝ ∞ V := contDiff_radTest hd hsub hcs p
  have hVc : HasCompactSupport V := hasCompactSupport_radTest hsub hcs p
  have hηψ : tsupport η ⊆ tsupport ψ := by
    apply closure_mono
    intro r hr; simp only [Function.mem_support, η] at hr ⊢
    intro h0; exact hr (by simp [h0])
  have hVΩ : tsupport V ⊆ Ω := fun x hx => hΩ x (hηψ (tsupport_radTest_subset η p hx))
  have hweak := hw V hV hVc hVΩ
  -- integrability
  let L := fun x : Phys => ConormalGenerator.dilation.testDerivative V x + ConormalGenerator.dilation.div * V x
  have hLc : Continuous L := by
    have h1 : Continuous fun x => ConormalGenerator.dilation.testDerivative V x := by
      unfold ConormalGenerator.testDerivative
      exact continuous_finsetSum _ fun j _ =>
        ((ConormalGenerator.coeff _ j).continuous).mul
          ((hV.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact h1.add (continuous_const.mul hV.continuous)
  have hLs : HasCompactSupport L := by
    refine hVc.mono' fun x hx => ?_
    by_contra hnot
    apply hx
    have hV0 : V x = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hF0 : fderiv ℝ V x = 0 := by
      by_contra hF
      exact hnot (support_fderiv_subset ℝ hF)
    simp only [L, ConormalGenerator.testDerivative, hF0, hV0, ContinuousLinearMap.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
  have iL : Integrable (fun x => L x • f x) := hf.integrable_smul_left_of_hasCompactSupport hLc hLs
  have iR : Integrable (fun x => V x • h x) := hh.integrable_smul_left_of_hasCompactSupport hV.continuous hVc
  have hleft := integral_polar iL
  have hright := integral_polar iR
  have hn {r : ℝ} (hr : 0 < r) (u : sphere (0 : Phys) 1) : ‖r • (u : Phys)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, norm_eq_of_mem_sphere u, mul_one]
  have hne {r : ℝ} (hr : 0 < r) (u : sphere (0 : Phys) 1) : r • (u : Phys) ≠ 0 := by
    intro h0; have := hn hr u; rw [h0, norm_zero] at this; exact hr.ne' this.symm
  have hpoint {r : ℝ} (hr : 0 < r) :
      r^2 * ((deriv η r * r + (3 + k.1 : ℝ) * η r) * r^k.1) = deriv ψ r := by
    have h := div_pow_radial_deriv hψ (k.1+3) hr
    change r ^ (k.1 + 3 + 1) * deriv η r + _ * r ^ (k.1 + 3) * η r = _ at h
    simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_ofNat] at h
    apply (mul_left_cancel₀ hr.ne')
    linear_combination h
  have hscalar {r : ℝ} (hr : 0 < r) : r ^ 2 * (η r * r ^ k.1) = ψ r * r⁻¹ := by
    dsimp [η]
    rw [pow_add]
    field_simp
  have hL (r : ℝ) (hr : r ∈ Ioi 0) :
      r ^ 2 • (∫ u : sphere (0 : Phys) 1, L (r • (u : Phys)) • f (r • (u : Phys)) ∂sphMeasure) =
        deriv ψ r • angCoeff k f r := by
    rw [← integral_smul, angCoeff, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hd' : L (r • (u : Phys)) = _ := dilation_radTest hp hd hsub hcs (r • (u : Phys)) (hne hr u)
    simp only
    rw [hd']
    simp only [hn hr, peval_smul hp, smul_smul]
    change _ • f _ = (deriv ψ r * peval p u) • f _
    congr 1
    linear_combination peval p u * hpoint hr
  have hR (r : ℝ) (hr : r ∈ Ioi 0) :
      r ^ 2 • (∫ u : sphere (0 : Phys) 1, V (r • (u : Phys)) • h (r • (u : Phys)) ∂sphMeasure) =
        ψ r • ((r⁻¹ : ℝ) • angCoeff k h r) := by
    rw [← integral_smul, angCoeff, ← integral_smul, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [V, radTest, hn hr, peval_smul hp, smul_smul]
    change _ • h _ = (ψ r * (r⁻¹ * peval p u)) • h _
    congr 1
    linear_combination peval p u * hscalar hr
  have e1 : (∫ x, L x • f x) = ∫ r, deriv ψ r • angCoeff k f r := by
    rw [hleft, setIntegral_congr_fun measurableSet_Ioi hL, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs (tsupport_deriv_subset h))), zero_smul]
  have e2 : (∫ x, V x • h x) = ∫ r, ψ r • ((r⁻¹ : ℝ) • angCoeff k h r) := by
    rw [hright, setIntegral_congr_fun measurableSet_Ioi hR, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro r hr
    rw [image_eq_zero_of_notMem_tsupport (fun h => hr (hs h)), zero_smul]
  rw [← e1, ← e2]
  exact hweak

end ThermalCrystals.Ground

namespace ThermalCrystals.Ground.ColumnEngine

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A log test supported in `I` uses only physical radial tests supported in `exp '' I`. -/
theorem log_derivative_of_radial_on {u b : ℝ → H} (I : Set ℝ)
    (weak : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 → tsupport ψ ⊆ Real.exp '' I →
      (∫ r, deriv ψ r • u r) = -∫ r, ψ r • b r) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I →
      (∫ s, deriv φ s • u (Real.exp s)) = -∫ s, φ s • (Real.exp s • b (Real.exp s)) := by
  intro φ hφ hc hφI
  let p := (Ioi (0:ℝ)).indicator (φ ∘ Real.log)
  have hm := hc.image Real.continuous_exp
  have hsub : tsupport p ⊆ Real.exp '' tsupport φ := by
    apply closure_minimal _ hm.isClosed
    intro r hr
    by_cases h : 0 < r
    · refine ⟨Real.log r, subset_tsupport _ ?_,Real.exp_log h⟩
      change φ (Real.log r) ≠ 0
      change (Ioi (0:ℝ)).indicator (φ ∘ Real.log) r ≠ 0 at hr
      simpa only [indicator_of_mem (show r ∈ Ioi (0:ℝ) from h),Function.comp_apply] using hr
    · exfalso
      exact hr (indicator_of_notMem h _)
  have hpI : tsupport p ⊆ Ioi 0 := hsub.trans (by rintro _ ⟨s,_,rfl⟩; exact Real.exp_pos _)
  have hp (r : ℝ) (hr : 0 < r) : p =ᶠ[𝓝 r] φ ∘ Real.log := by
    filter_upwards [isOpen_Ioi.mem_nhds (show r ∈ Ioi (0:ℝ) from hr)] with t ht using indicator_of_mem ht _
  have hs : ContDiff ℝ ∞ p := by
    rw [contDiff_iff_contDiffAt]
    intro r
    by_cases hr : 0 < r
    · exact ((hφ.contDiffAt).comp r (Real.contDiffAt_log.mpr hr.ne')).congr_of_eventuallyEq (hp r hr)
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset ((isClosed_tsupport p).isOpen_compl.mem_nhds (fun hx => hr (hpI hx)))
          fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  have hcap : HasCompactSupport p := hm.of_isClosed_subset (isClosed_tsupport _) hsub
  have hd (r : ℝ) (hr : 0 < r) : deriv p r = deriv φ (Real.log r) * r⁻¹ :=
    (((hφ.differentiable (by simp) _).hasDerivAt.comp r (Real.hasDerivAt_log hr.ne')).congr_of_eventuallyEq (hp r hr)).deriv
  have hpI' : tsupport p ⊆ Real.exp '' I := hsub.trans (Set.image_mono hφI)
  have h := weak p hs hcap hpI hpI'
  have hL : (∫ r, deriv p r • u r) = ∫ s, deriv φ s • u (Real.exp s) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun r hr => by
      simp [image_eq_zero_of_notMem_tsupport fun hx => hr (hpI (tsupport_deriv_subset hx))]),
      ←integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with s
    rw [hd _ (Real.exp_pos _),Real.log_exp,smul_smul,mul_comm (deriv φ s),←mul_assoc,
      mul_inv_cancel₀ (Real.exp_ne_zero s),one_mul]
  have hR : (∫ r, p r • b r) = ∫ s, φ s • (Real.exp s • b (Real.exp s)) := by
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ)) (fun r hr => by
      simp [p,indicator_of_notMem hr]),←integral_comp_exp]
    apply integral_congr_ae
    filter_upwards with s
    simp only [p,indicator_of_mem (show Real.exp s ∈ Ioi (0:ℝ) from Real.exp_pos s),Function.comp_apply,Real.log_exp,smul_comm (Real.exp s)]
  rwa [hL,hR] at h

/-- An angular coefficient differentiates in log radius on any shell inside the weak row. -/
theorem angCoeff_log_of_dilation_on {f h : Phys → H} (hf : LocallyIntegrable f volume)
    (hh : LocallyIntegrable h volume) {Ω : Set Phys}
    (hw : ConormalGenerator.dilation.WeakDerivativeOn Ω f h) (k : SphIdx) (I : Set ℝ)
    (hΩ : ∀ x : Phys, ‖x‖ ∈ Real.exp '' I → x ∈ Ω)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hφI : tsupport φ ⊆ I) :
    (∫ s, deriv φ s • angCoeff k f (Real.exp s)) = -∫ s, φ s • angCoeff k h (Real.exp s) := by
  have hw' := log_derivative_of_radial_on (u := angCoeff k f)
    (b := fun r => (r⁻¹ : ℝ) • angCoeff k h r) I
    (fun ψ hψ hcψ hs hsi =>
      angCoeff_radial_of_dilation hf hh hw k ψ hψ hcψ hs (fun x hx => hΩ x (hsi hx)))
    φ hφ hc hφI
  rw [hw']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [smul_smul, mul_inv_cancel₀ (Real.exp_pos s).ne', one_smul]

private theorem exp_logShell_mem_annulus (t : ℝ) (ht : 0 < t) {r : ℝ}
    (hr : r ∈ Real.exp '' Ioo (Real.log t - Real.log 2) (Real.log t + Real.log 2)) :
    t/2 < r ∧ r < 2*t := by
  obtain ⟨s, hs, rfl⟩ := hr
  constructor
  · have h := Real.exp_lt_exp.mpr hs.1
    simpa only [Real.exp_sub, Real.exp_log ht, Real.exp_log (by norm_num : (0:ℝ) < 2)] using h
  · have h := Real.exp_lt_exp.mpr hs.2
    simpa only [Real.exp_add, Real.exp_log ht, Real.exp_log (by norm_num : (0:ℝ) < 2),
      mul_comm t (2:ℝ)] using h

private def shellSphereMass (u : Phys → H) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ w : sphere (0:Phys) 1, ‖u (r • (w:Phys))‖ₑ^2 ∂sphMeasure

private theorem shellLogParseval [TopologicalSpace.SeparableSpace H] (u : Lp H 2 (volume : Measure Phys)) :
    ∀ᵐ s ∂(volume : Measure ℝ), (∑' e, ‖angCoeff e u (Real.exp s)‖ₑ^2) = shellSphereMass (fun x => u x) (Real.exp s) := by
  apply ae_exp_of_ae (P := fun r => (∑' e, ‖angCoeff e (fun x => u x) r‖ₑ^2) = shellSphereMass (fun x => u x) r)
  have hl : MemLp (fun x => u x) 2 (volume : Measure Phys) := Lp.memLp u
  filter_upwards [ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
    ((memLp_two_iff_lintegral hl.aestronglyMeasurable).mp hl)] with r hr
  exact parseval_sphere hr

/-- The dilation trace is local to the annulus on which its shell energy is measured. -/
theorem angular_shell_trace_of_dilation_on :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [TopologicalSpace.SeparableSpace K]
      (u h : Lp K 2 (volume : Measure Phys)) {Ω : Set Phys},
      ConormalGenerator.dilation.WeakDerivativeOn Ω u h →
      ∀ t : ℝ, 0 < t → ({x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ⊆ Ω) → ∀ᵐ s ∂volume.restrict (Ioo (Real.log t-Real.log 2/2) (Real.log t+Real.log 2/2)),
      (∫⁻ w : sphere (0:Phys) 1, ‖u (Real.exp s • (w:Phys))‖ₑ^2 ∂sphMeasure) ≤
        C*ENNReal.ofReal (8/t^3)* ((∫⁻ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ‖u x‖ₑ^2)+
        ∫⁻ x in {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}, ‖h x‖ₑ^2) := by
  obtain ⟨C,hC,htrace⟩ := conormal_logShell_trace_sum (Real.log_pos (by norm_num : (1:ℝ)<2))
  refine ⟨C,hC,?_⟩
  intro B _ _ _ _ u h Ω hw t ht hΩ
  let I := Ioo (Real.log t-Real.log 2) (Real.log t+Real.log 2)
  let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
  let a (e : SphIdx) (s : ℝ) := angCoeff e u (Real.exp s)
  let b (e : SphIdx) (s : ℝ) := angCoeff e h (Real.exp s)
  have smA (e : SphIdx) : StronglyMeasurable (a e) :=
    (stronglyMeasurable_angCoeff e (Lp.stronglyMeasurable u)).comp_measurable Real.measurable_exp
  have smB (e : SphIdx) : StronglyMeasurable (b e) :=
    (stronglyMeasurable_angCoeff e (Lp.stronglyMeasurable h)).comp_measurable Real.measurable_exp
  have pa := shellLogParseval u
  have pb := shellLogParseval h
  have bound (P : Phys → B) (sm : StronglyMeasurable P) :
      (∫⁻ s in I, shellSphereMass P (Real.exp s)) ≤ ENNReal.ofReal (8/t^3)*∫⁻ x in A, ‖P x‖ₑ^2 :=
    logShell_energy_le (sm.eNorm.pow_const 2) t ht
  let K := ENNReal.ofReal (8/t^3)
  have hL {v : SphIdx → ℝ → B} (P : Phys → B) (sm : StronglyMeasurable P)
      (hv : ∀ᵐ s ∂(volume : Measure ℝ), (∑' e, ‖v e s‖ₑ^2) = shellSphereMass P (Real.exp s)) :
      (∫⁻ s in I, ∑' e, ‖v e s‖ₑ^2) ≤ K*∫⁻ x in A, ‖P x‖ₑ^2 :=
    (lintegral_congr_ae (ae_restrict_of_ae hv)).le.trans (bound P sm)
  have h₁ := hL _ (Lp.stronglyMeasurable u) pa
  have h₂ := hL _ (Lp.stronglyMeasurable h) pb
  have mem {v : SphIdx → ℝ → B} (sm : ∀ e, StronglyMeasurable (v e)) {B' : ℝ≥0∞}
      (hb : (∫⁻ s in I, ∑' e, ‖v e s‖ₑ^2) ≤ B') (hB : B' < ⊤) (e : SphIdx) : MemLp (v e) 2 (volume.restrict I) :=
    (memLp_two_iff_lintegral (sm e).aestronglyMeasurable).mpr
      ((lintegral_mono (fun s => le_tsum (fun i => ‖v i s‖ₑ^2) e)).trans_lt (hb.trans_lt hB))
  have fin (w : Lp B 2 (volume : Measure Phys)) : (∫⁻ x in A, ‖w x‖ₑ^2) < ⊤ :=
    (setLIntegral_le_lintegral (μ := (volume : Measure Phys)) A (fun x => ‖w x‖ₑ^2)).trans_lt
      ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable w)).mp (Lp.memLp w))
  have hT := htrace (Real.log t) a b (mem smA h₁ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fin u)))
    (mem smB h₂ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (fin h)))
    (fun e φ hφ hc hφI => angCoeff_log_of_dilation_on ((Lp.memLp u).locallyIntegrable (by norm_num))
      ((Lp.memLp h).locallyIntegrable (by norm_num)) hw e I
      (fun x hx => hΩ (exp_logShell_mem_annulus t ht hx)) φ hφ hc hφI)
  filter_upwards [hT, ae_restrict_of_ae pa] with s hs hp
  rw [hp] at hs
  exact hs.trans ((mul_le_mul_right (add_le_add h₁ h₂) C).trans_eq (by dsimp only [K]; rw [←mul_add,mul_assoc]))

/-- A single dilation row and its normalized shell bounds give the almost-everywhere
sphere bound throughout the half-chart. The rational log centres make the exceptional set
independent of the shell used at a radius. -/
theorem angular_halfChart_trace_of_dilation :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [TopologicalSpace.SeparableSpace K] (u h : Lp K 2 (volume : Measure Phys))
        {R b B : ℝ}, 0 ≤ b → 0 ≤ B →
        ConormalGenerator.dilation.WeakDerivativeOn (ball (0 : Phys) R \ {0}) u h →
        (∀ t : ℝ, 0 < t → t ≤ R / 2 →
          let A := {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t}
          (∫⁻ x in A, ‖u x‖ₑ^2) + (∫⁻ x in A, ‖h x‖ₑ^2) ≤
            ENNReal.ofReal (B * t^3 * t^b)) →
        ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc 0 (R/2)),
          (∫⁻ w : sphere (0 : Phys) 1, ‖u (r • (w : Phys))‖ₑ^2 ∂sphMeasure) ≤
            C * ENNReal.ofReal (B * 2^b * r^b) := by
  obtain ⟨C, hC, htrace⟩ := angular_shell_trace_of_dilation_on
  refine ⟨C * 8, ENNReal.mul_ne_top hC (by norm_num), ?_⟩
  intro K _ _ _ _ u h R b B hb hB hw hshell
  let L : ℝ := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have allShells (q : ℚ) :
      ∀ᵐ s ∂(volume : Measure ℝ), Real.exp (q : ℝ) ≤ R/2 →
      s ∈ Ioo ((q : ℝ)-L/2) ((q : ℝ)+L/2) →
      shellSphereMass (fun x => u x) (Real.exp s) ≤
        (C * 8) * ENNReal.ofReal (B * 2^b * (Real.exp s)^b) := by
    let t : ℝ := Real.exp (q : ℝ)
    have ht : 0 < t := Real.exp_pos _
    by_cases htR : t ≤ R/2
    · have hsub : {x : Phys | t/2 < ‖x‖ ∧ ‖x‖ < 2*t} ⊆ ball (0 : Phys) R \ {0} := by
        intro x hx
        change t/2 < ‖x‖ ∧ ‖x‖ < 2*t at hx
        refine ⟨mem_ball_zero_iff.mpr (by linarith [hx.2]), ?_⟩
        intro h0
        rw [Set.mem_singleton_iff.mp h0, norm_zero] at hx
        linarith [hx.1]
      have hlocal := htrace u h hw t ht hsub
      rw [ae_restrict_iff' measurableSet_Ioo] at hlocal
      filter_upwards [hlocal] with s hloc _ hs
      have hs' : Real.log t - Real.log 2 < s := by
        rw [show Real.log t = (q : ℝ) from Real.log_exp _]
        linarith [hs.1]
      have hts : t ≤ 2 * Real.exp s := by
        have e := Real.exp_lt_exp.mpr hs'
        rw [Real.exp_sub, Real.exp_log ht, Real.exp_log (by norm_num : (0:ℝ) < 2)] at e
        linarith
      have he := Real.rpow_le_rpow ht.le hts hb
      have hbound : (8 / t^3) * (B * t^3 * t^b) ≤ 8 * (B * 2^b * (Real.exp s)^b) := by
        rw [show (8 / t^3) * (B * t^3 * t^b) = 8 * B * t^b by field_simp [ht.ne'] <;> ring]
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.exp_pos s).le] at he
        calc
          8 * B * t^b ≤ 8 * B * (2^b * (Real.exp s)^b) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          _ = 8 * (B * 2^b * (Real.exp s)^b) := by ring
      have hs'' : s ∈ Ioo (Real.log t - Real.log 2/2) (Real.log t + Real.log 2/2) := by
        simpa only [t, L, Real.log_exp] using hs
      calc
        _ ≤ C * ENNReal.ofReal (8/t^3) * ENNReal.ofReal (B * t^3 * t^b) :=
          (hloc hs'').trans (mul_le_mul_right (hshell t ht htR) _)
        _ ≤ (C * 8) * ENNReal.ofReal (B * 2^b * (Real.exp s)^b) := by
          have e8 : ENNReal.ofReal (8 : ℝ) = 8 := by norm_num
          calc
            _ = C * ENNReal.ofReal ((8 / t^3) * (B * t^3 * t^b)) := by
              rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ 8 / t^3)]
            _ ≤ C * ENNReal.ofReal (8 * (B * 2^b * (Real.exp s)^b)) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hbound) _
            _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), e8, ← mul_assoc]
    · exact .of_forall fun _ h => (htR h).elim
  have logBound : ∀ᵐ s ∂(volume : Measure ℝ), Real.exp s < R/2 →
      shellSphereMass (fun x => u x) (Real.exp s) ≤
        (C * 8) * ENNReal.ofReal (B * 2^b * (Real.exp s)^b) := by
    filter_upwards [ae_all_iff.2 allShells] with s hs hsR
    have hR : 0 < R/2 := (Real.exp_pos s).trans hsR
    have hslog : s < Real.log (R/2) := by
      apply Real.exp_lt_exp.mp
      simpa only [Real.exp_log hR] using hsR
    obtain ⟨q, hsq, hq⟩ := exists_rat_btwn (lt_min (by linarith : s < s + L/2) hslog)
    have hqr : Real.exp (q : ℝ) ≤ R/2 := by
      rw [← Real.exp_log hR]
      exact Real.exp_le_exp.mpr ((lt_of_lt_of_le hq (min_le_right _ _)).le)
    exact hs q hqr
      ⟨by linarith [lt_of_lt_of_le hq (min_le_left (s+L/2) (Real.log (R/2)))],
       by linarith⟩
  have radial := ae_pos_of_ae_exp (P := fun r => r < R/2 →
    shellSphereMass (fun x => u x) r ≤ (C * 8) * ENNReal.ofReal (B * 2^b * r^b)) logBound
  have radial' := ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0:ℝ) (R/2) ⊆ Ioi 0 from fun _ hx => hx.1) radial
  filter_upwards [radial', ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (R/2))] with r hr hm hne
  exact hr (lt_of_le_of_ne hm.2 hne)

end ThermalCrystals.Ground.ColumnEngine
