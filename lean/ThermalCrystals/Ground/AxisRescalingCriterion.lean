module

public import ThermalCrystals.Ground.AxisRescalingNormalizedCompactness
public import ThermalCrystals.Ground.AxisRescalingAxialReconstruction
public import ThermalCrystals.Ground.AxisRescalingRecordSequence
public import ThermalCrystals.Ground.AxisRescalingRecordLimit

/-! The axis of a radial two-pole solution determines its leading polynomial profile. -/

@[expose] public noncomputable section
open Set Metric MeasureTheory Filter Asymptotics
open scoped Topology
namespace ThermalCrystals.Ground.AxisBootstrap

private theorem tagRadial_limit {d : ℕ} {u H : Chart d → ℂ} {T : ℝ}
    (hT : 0 < T) (hrad : TagRadialOn u (closedBall 0 T)) {t c : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝[>] 0))
    (hlim : ∀ R : ℝ, TendstoUniformlyOn (fun i z => (c i)⁻¹ • u (t i•z)) H atTop
      (closedBall (0 : Chart d) R)) : TagRadialOn H univ := by
  intro x x' y _ hxx'
  let z : Chart d := (x,y)
  let z' : Chart d := (x',y)
  have hz : z ∈ closedBall (0 : Chart d) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
  have hz' : z' ∈ closedBall (0 : Chart d) ‖z'‖ := mem_closedBall_zero_iff.mpr le_rfl
  have h₁ := (hlim ‖z‖).tendsto_at hz
  have h₂ := (hlim ‖z'‖).tendsto_at hz'
  have hT0 : Tendsto (fun i => t i*‖z‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using (htlim.mono_right nhdsWithin_le_nhds).mul_const ‖z‖
  have he : (fun i => (c i)⁻¹ • u (t i•z')) =ᶠ[atTop] (fun i => (c i)⁻¹ • u (t i•z)) := by
    filter_upwards [hT0.eventually_lt_const hT] with i hi
    have htz : t i•z ∈ closedBall 0 T := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ht i).le]
      exact hi.le
    congr 1
    change u (t i•x',t i•y) = u (t i•x,t i•y)
    symm
    apply hrad _ _ _ htz
    simp only [norm_smul]
    change ‖t i‖ * ‖x‖ = ‖t i‖ * ‖x'‖
    rw [hxx']
  exact tendsto_nhds_unique h₁ (h₂.congr' he)

private theorem bounded_profile {d : ℕ} {u : Chart d → ℂ} {T b K : ℝ}
    (hcont : ContinuousOn u (closedBall 0 T))
    (hm : ∀ s ∈ Ioc (0:ℝ) T, chartMaximum u s ≤ K*s^b)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝[>] 0))
    (R : ℝ) (hR : 0 < R) (hT : 0 < T) :
    ∀ᶠ i in atTop, ∀ z ∈ closedBall (0 : Chart d) R, ‖((t i)^b)⁻¹ • u (t i•z)‖ ≤ K*R^b := by
  have hT0 : Tendsto (fun i => t i*R) atTop (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using (htlim.mono_right nhdsWithin_le_nhds).mul_const R
  filter_upwards [hT0.eventually_lt_const hT] with i hi z hz
  have hp := Real.rpow_pos_of_pos (ht i) b
  have hR' := mul_pos (ht i) hR
  have hz' : t i • z ∈ closedBall 0 (t i*R) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ht i).le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (ht i).le
  obtain ⟨_, _, _, hmax⟩ := chartMaximum_attained hcont hR'.le hi.le
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ ((t i)^b)⁻¹ * (K*(t i*R)^b) := mul_le_mul_of_nonneg_left
      ((hmax _ hz').trans (hm _ ⟨hR',hi.le⟩)) (inv_nonneg.mpr hp.le)
    _ = _ := by rw [Real.mul_rpow (ht i).le hR.le]; field_simp [hp.ne']

private theorem bounded_harmonic_limit_data {d : ℕ} {u H : Chart d → ℂ} {T b K : ℝ}
    (hT : 0 < T)
    (hcont : ContinuousOn u (closedBall 0 T))
    (hrad : TagRadialOn u (closedBall 0 T))
    (hm : ∀ s ∈ Ioc (0:ℝ) T, chartMaximum u s ≤ K*s^b)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝[>] 0))
    {pax : Dim 1 → ℂ}
    (haxis : ∀ y : Dim 1, Tendsto (fun s : ℝ => (s^b)⁻¹ • u (0,s • y))
      (𝓝[>] 0) (𝓝 (pax y)))
    (hlim : ∀ R : ℝ, TendstoUniformlyOn (fun i z => ((t i)^b)⁻¹ • u (t i•z)) H atTop
      (closedBall (0 : Chart d) R)) :
    TagRadialOn H univ ∧ (∀ z, ‖H z‖ ≤ K*(1+‖z‖)^b) ∧ ∀ y, H (0,y) = pax y := by
  refine ⟨tagRadial_limit hT hrad ht htlim hlim, ?_, ?_⟩
  · intro z
    let R := 1+‖z‖
    have hR : 0 < R := by dsimp [R]; positivity
    have hz : z ∈ closedBall (0 : Chart d) R := mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)
    exact le_of_tendsto ((hlim R).tendsto_at hz).norm
      ((bounded_profile hcont hm ht htlim R hR hT).mono fun _ hi => hi z hz)
  · intro y
    let z : Chart d := (0,y)
    have hz : z ∈ closedBall (0 : Chart d) ‖z‖ := mem_closedBall_zero_iff.mpr le_rfl
    apply tendsto_nhds_unique ((hlim ‖z‖).tendsto_at hz)
    apply ((haxis y).comp htlim).congr
    intro i
    change ((t i)^b)⁻¹ • u (0,t i • y) = ((t i)^b)⁻¹ • u (t i • z)
    simp only [z, Prod.smul_mk, smul_zero]

private theorem small_positive_sequence {T : ℝ} {P : ℝ → Prop}
    (h : ∀ r > (0:ℝ), ∃ t ∈ Ioc (0:ℝ) T, t < r ∧ P t) :
    ∃ t : ℕ → ℝ, (∀ i, t i ∈ Ioc (0:ℝ) T) ∧ Tendsto t atTop (𝓝[>] 0) ∧ ∀ i, P (t i) := by
  have H (i : ℕ) := h (((i:ℝ)+1)⁻¹) (inv_pos.mpr (by positivity))
  choose t ht hs hp using H
  have hn : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl : Tendsto t atTop (𝓝 (0:ℝ)) :=
    squeeze_zero (fun i => (ht i).1.le) (fun i => (hs i).le) hn.inv_tendsto_atTop
  exact ⟨t, ht, tendsto_nhdsWithin_iff.mpr ⟨hl, .of_forall fun i => (ht i).1⟩, hp⟩

/-- The limit of `s^(-b) f(s y)` as `s ↓ 0` is homogeneous of degree `b`. -/
private theorem ray_limit_homogeneous {f p : Dim 1 → ℂ} {b : ℝ}
    (h : ∀ y, Tendsto (fun s : ℝ => (s^b)⁻¹ • f (s • y)) (𝓝[>] 0) (𝓝 (p y)))
    {t : ℝ} (ht : 0 < t) (y : Dim 1) : p (t • y) = t^b • p y := by
  have scale : Tendsto (fun s : ℝ => s*t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((continuous_mul_const t).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (t • y)) ((((h y).comp scale).const_smul (t^b)).congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
  rw [Function.comp_apply, Real.mul_rpow hs.le ht.le, mul_inv, smul_smul, mul_left_comm,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht b).ne', mul_one, smul_smul]

/-- An equation with two Coulomb poles. Let `u` be continuous near the origin and radial in the
first variable, with a source that is small of order `T^(b-2)` apart from the poles. If the limit
`pax y` of `s^(-b) u(0, s y)` exists for every `y`, then it is the value at `X = 0` of a polynomial
of degree at most `b`, it is homogeneous of degree `b`, and if it is zero, then `u = o(T^b)`. -/
theorem axis_rescaling_criterion_with_polynomial {d : ℕ} {u g W : Chart d → ℂ}
    {T Z ζ b : ℝ} (hT : 0 < T) (hb : 2 ≤ b)
    (hcont : ContinuousOn u (closedBall 0 T)) (hrad : TagRadialOn u (closedBall 0 T))
    (hpde : WeakPoissonOn (ball 0 T) u (combinedSource Z ζ u g W))
    (hf : IntegrableOn (combinedSource Z ζ u g W) (ball 0 T))
    (hg : ∀ δ > (0:ℝ), ∃ r > (0:ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ*radius z^(b-2))
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∃ r > (0:ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r), ‖W z‖ ≤ C*radius z^b*poles z)
    {pax : Dim 1 → ℂ}
    (haxis : ∀ y : Dim 1, Tendsto (fun s : ℝ => (s^b)⁻¹ • u (0,s • y))
      (𝓝[>] 0) (𝓝 (pax y))) :
    (∃ H : Chart d → ℂ,
      (∀ z, H z = polynomial (fun k => iteratedFDeriv ℝ k H 0) ⌊b⌋₊ z) ∧
      ∀ y : Dim 1, H (0,y) = pax y) ∧
      (∀ t : ℝ, 0 < t → ∀ y, pax (t • y) = t^b • pax y) ∧
      ((∀ y, pax y = 0) → u =o[𝓝 0] fun z => radius z^b) := by
  have hb0 : 0 ≤ b := by linarith
  by_cases hbad : ∀ B : ℝ, ∃ t ∈ Ioc (0:ℝ) T, B < chartMaximum u t/t^b
  · obtain ⟨t, ht, htlim, hgrow, hratio, hcm, hbound, hunit⟩ :=
      exists_chartMaximum_record_sequence hT hcont hbad
    have hB (R : ℝ) (_ : 0 < R) : ∃ M ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ ball (0 : Chart d) R,
        ‖(chartMaximum u (t i))⁻¹ • u (t i•z)‖ ≤ M := by
      let R' := max 1 R
      refine ⟨R'^b, Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) b, ?_⟩
      filter_upwards [hgrow.eventually_ge_atTop R'] with i hi z hz
      exact hbound i R' ⟨le_max_left _ _, hi⟩ z
        (ball_subset_closedBall (ball_subset_ball (le_max_right _ _) hz))
    obtain ⟨H, σ, hs, hlim, hH⟩ := normalized_two_pole_compactness hT hb hcont hpde hf hg hC hW
      (fun i => (ht i).1) htlim (.of_forall fun i => (hcm i).2) hB
    obtain ⟨hG, hA, hN⟩ := record_limit_properties hb0 (fun i => (ht i).1)
      htlim hgrow hratio hbound hunit haxis hs hlim
    have hR := tagRadial_limit hT hrad (fun i => (ht (σ i)).1) (htlim.comp hs.tendsto_atTop) hlim
    exact (hN (global_harmonic_zero_of_zero_axis H.continuous hH hb0 zero_le_one
      (fun z => by simpa only [one_mul] using hG z) hR hA)).elim
  push Not at hbad
  obtain ⟨B, hB⟩ := hbad
  let K := max 0 B
  have hK : 0 ≤ K := le_max_left _ _
  have hm (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : chartMaximum u t ≤ K*t^b :=
    ((div_le_iff₀ (Real.rpow_pos_of_pos ht.1 b)).mp ((hB t ht).trans (le_max_right _ _)))
  have extract {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (hl : Tendsto t atTop (𝓝[>] 0)) :
      ∃ H : C(Chart d,ℂ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ R : ℝ, TendstoUniformlyOn (fun i z => ((t (σ i))^b)⁻¹ • u (t (σ i)•z))
          H atTop (closedBall (0 : Chart d) R)) ∧
        (∀ R : ℝ, WeakPoissonOn (ball 0 R) H 0) ∧ TagRadialOn H univ ∧
        (∀ z, ‖H z‖ ≤ K*(1+‖z‖)^b) ∧ ∀ y, H (0,y) = pax y := by
    have hbounded (R : ℝ) (hR : 0 < R) :
        ∃ M ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ ball (0 : Chart d) R,
          ‖((t i)^b)⁻¹ • u (t i•z)‖ ≤ M :=
      ⟨K*R^b, mul_nonneg hK (Real.rpow_nonneg hR.le b),
        (bounded_profile hcont hm ht hl R hR hT).mono fun _ hi z hz => hi z (ball_subset_closedBall hz)⟩
    obtain ⟨H, σ, hs, hu, hH⟩ := normalized_two_pole_compactness hT hb hcont hpde hf hg hC hW
      ht hl (.of_forall fun _ => le_rfl) hbounded
    obtain ⟨hrad', hG, hA⟩ :=
      bounded_harmonic_limit_data hT hcont hrad hm (fun i => ht (σ i))
        (hl.comp hs.tendsto_atTop) haxis hu
    exact ⟨H, σ, hs, hu, hH, hrad', hG, hA⟩
  obtain ⟨t, ht, hl, _⟩ := small_positive_sequence (P := fun _ => True) (fun r hr =>
    ⟨min (r/2) T, ⟨lt_min (half_pos hr) hT, min_le_right _ _⟩,
      (min_le_left _ _).trans_lt (half_lt_self hr), trivial⟩)
  obtain ⟨H, _, _, _, hH, _, hG, hA⟩ := extract (fun i => (ht i).1) hl
  refine ⟨⟨H, global_harmonic_eq_axis_polynomial H.continuous hH hb0 hK hG, hA⟩, fun t ht y => ray_limit_homogeneous (f := fun y => u (0,y)) haxis ht y,
    fun hAx => ?_⟩
  have close (ε : ℝ) (hε : 0 < ε) :
      ∃ r > (0:ℝ), ∀ s ∈ Ioc (0:ℝ) T, s < r → chartMaximum u s ≤ ε*s^b := by
    by_contra! hn
    obtain ⟨t', ht', hl', hbig⟩ := small_positive_sequence hn
    obtain ⟨H', σ', _, huv, hh, hr, hg', hA'⟩ := extract (fun i => (ht' i).1) hl'
    have Hzero : (H' : Chart d → ℂ) = 0 :=
      global_harmonic_zero_of_zero_axis H'.continuous hh hb0 hK hg' hr
        (fun y => (hA' y).trans (hAx y))
    obtain ⟨i, hi⟩ := ((Metric.tendstoUniformlyOn_iff.mp (huv 1)) ε hε).exists
    let s := t' (σ' i)
    have hs := ht' (σ' i)
    obtain ⟨z, hz, hm', _⟩ := chartMaximum_attained hcont hs.1.le hs.2
    have hzi : s⁻¹ • z ∈ closedBall (0 : Chart d) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le)]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz)
        (inv_nonneg.mpr hs.1.le)).trans_eq (inv_mul_cancel₀ hs.1.ne')
    have hin := hi (s⁻¹ • z) hzi
    have hp := Real.rpow_pos_of_pos hs.1 b
    have hsz : s • (s⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ hs.1.ne', one_smul]
    change dist ((H' : Chart d → ℂ) (s⁻¹ • z)) ((s^b)⁻¹ • u (s • (s⁻¹ • z))) < ε at hin
    rw [Hzero, Pi.zero_apply, dist_zero_left, hsz, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), hm', ← div_eq_inv_mul, div_lt_iff₀ hp] at hin
    exact (not_lt_of_ge (hbig (σ' i)).le) hin
  have hzero : u 0 = 0 := by
    have hpow : Tendsto (fun i => K*(t i)^b) atTop (𝓝 0) := by
      have hpos : 0 < b := by linarith
      simpa only [Real.zero_rpow hpos.ne', mul_zero, Function.comp_apply] using
        (((Real.continuous_rpow_const hb0).continuousAt (x := 0)).tendsto.comp
          (hl.mono_right nhdsWithin_le_nhds)).const_mul K
    apply norm_eq_zero.mp
    apply le_antisymm ?_ (norm_nonneg _)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hpow
    intro i
    obtain ⟨_, _, _, hx⟩ := chartMaximum_attained hcont (ht i).1.le (ht i).2
    exact (hx 0 (mem_closedBall_zero_iff.mpr (by simpa using (ht i).1.le))).trans (hm _ (ht i))
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨r, hr, hsmall⟩ := close ε hε
  filter_upwards [ball_mem_nhds (0 : Chart d) (lt_min hr hT)] with z hz
  by_cases hz0 : z=0
  · rw [hz0, hzero, norm_zero]
    positivity
  · have hz' := mem_ball_zero_iff.mp hz
    have hp := norm_pos_iff.mpr hz0
    have hT' := hz'.le.trans (min_le_right r T)
    obtain ⟨_, _, _, hx⟩ := chartMaximum_attained hcont hp.le hT'
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (radius_nonneg z) _)]
    exact (hx z (mem_closedBall_zero_iff.mpr le_rfl)).trans
      ((hsmall ‖z‖ ⟨hp,hT'⟩ (hz'.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le (norm_le_radius z) hb0) hε.le))

/-- The same with less: the limit on the axis is analytic, and if it is zero, then `u = o(T^b)`. -/
theorem axis_rescaling_criterion {d : ℕ} {u g W : Chart d → ℂ}
    {T Z ζ b : ℝ} (hT : 0 < T) (hb : 2 ≤ b)
    (hcont : ContinuousOn u (closedBall 0 T)) (hrad : TagRadialOn u (closedBall 0 T))
    (hpde : WeakPoissonOn (ball 0 T) u (combinedSource Z ζ u g W))
    (hf : IntegrableOn (combinedSource Z ζ u g W) (ball 0 T))
    (hg : ∀ δ > (0:ℝ), ∃ r > (0:ℝ),
      ∀ᵐ z ∂volume.restrict (ball 0 r), ‖g z‖ ≤ δ*radius z^(b-2))
    {C : ℝ} (hC : 0 ≤ C)
    (hW : ∃ r > (0:ℝ), ∀ᵐ z ∂volume.restrict (ball 0 r), ‖W z‖ ≤ C*radius z^b*poles z)
    {pax : Dim 1 → ℂ}
    (haxis : ∀ y : Dim 1, Tendsto (fun s : ℝ => (s^b)⁻¹ • u (0,s • y))
      (𝓝[>] 0) (𝓝 (pax y))) :
    (∀ y : Dim 1, AnalyticAt ℝ pax y) ∧
      ((∀ y, pax y = 0) → u =o[𝓝 0] fun z => radius z^b) := by
  obtain ⟨⟨H, hpoly, hA⟩, -, hzero⟩ :=
    axis_rescaling_criterion_with_polynomial hT hb hcont hrad hpde hf hg hC hW haxis
  refine ⟨fun y => ?_, hzero⟩
  have ha := axis_analytic_of_polynomial hpoly y
  rwa [show (fun w : Dim 1 => H (0,w)) = pax from funext hA] at ha

end ThermalCrystals.Ground.AxisBootstrap
