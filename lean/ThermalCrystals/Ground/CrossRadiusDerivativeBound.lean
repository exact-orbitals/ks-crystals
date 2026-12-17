import ThermalCrystals.Ground.CrossRadiusGlue
import ThermalCrystals.Ground.CrossRadiusAlgebra
import ThermalCrystals.Ground.FrequencyCeilingAssembly

/-!
# The finite-volume cross-radius derivative bound (cross-radius item (a))
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff ComplexConjugate Laplacian

namespace ThermalCrystals.Ground

open PhysicalBoundary PhysicalSpectator SlotHarmonic

open private test_contDiff test_hasCompactSupport radial_eq_zero_of_mem compactPrimitive_tsupport
  from ThermalCrystals.Ground.CompactPrimitive


variable {Λ : Lattice}

/-- A smooth profile supported in `[r₁, r₂]` vanishes at every `t ≥ r₂`. -/
theorem crossRadius_eta_zero {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : Continuous η)
    (hs : tsupport η ⊆ Icc r₁ r₂) {t : ℝ} (ht : r₂ ≤ t) : η t = 0 := by
  by_contra hne
  have hopen : IsOpen {x : ℝ | η x ≠ 0} := isOpen_ne_fun hη continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hne
  have hx : t + ε / 2 ∈ ball t ε := by
    rw [mem_ball, Real.dist_eq]
    rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith
  have hne' : η (t + ε / 2) ≠ 0 := hball hx
  have := (hs (subset_tsupport η hne')).2
  linarith

/-- The compact primitive vanishes outside the open ball of radius `r₂`. -/
theorem crossRadius_primitive_zero {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) {y : Phys} (hy : r₂ ≤ ‖y‖) :
    compactPrimitive m P η r₂ y = 0 := by
  simp [compactPrimitive, radial_eq_zero_of_mem hs hy]

/-- The angular test vanishes outside the open ball of radius `r₂`. -/
theorem crossRadius_test_zero {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : Continuous η) (hs : tsupport η ⊆ Icc r₁ r₂) {y : Phys} (hy : r₂ ≤ ‖y‖) :
    compactPrimitiveTest m P η y = 0 := by
  simp [compactPrimitiveTest, crossRadius_eta_zero hη hs hy]

/-- A real test supported in the ball of radius `r₂ ≤ 1`, dilated to radius `t ≤ ρ`. -/
theorem crossRadius_scaled_test {χ : Phys → ℝ} {r₂ : ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ closedBall (0 : Phys) r₂)
    (hz : ∀ y : Phys, r₂ ≤ ‖y‖ → χ y = 0) (hr₂ : r₂ ≤ 1) {t ρ : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) :
    IsTest (fun x : Space => ((χ (t⁻¹ • x) : ℝ) : ℂ)) ∧
      tsupport (fun x : Space => ((χ (t⁻¹ • x) : ℝ) : ℂ)) ⊆ closedBall 0 ρ ∧
      ∀ x : Space, x ∉ ball (0 : Phys) ρ → ((χ (t⁻¹ • x) : ℝ) : ℂ) = 0 := by
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp (hχs.comp (contDiff_const_smul t⁻¹)), ?_⟩, ?_, ?_⟩
  · have h1 : HasCompactSupport (fun x : Phys => χ (t⁻¹ • x)) :=
      hχc.comp_smul (inv_ne_zero ht.ne')
    exact h1.comp_left (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero
  · have h0 : tsupport (fun x : Space => ((χ (t⁻¹ • x) : ℝ) : ℂ)) ⊆
        tsupport (fun x : Phys => χ (t⁻¹ • x)) :=
      tsupport_comp_subset (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero _
    have h1 : tsupport (fun x : Phys => χ (t⁻¹ • x)) ⊆
        (fun x : Phys => t⁻¹ • x) ⁻¹' tsupport χ :=
      closure_minimal (fun y hy => subset_tsupport _ hy)
        ((isClosed_tsupport _).preimage (continuous_const_smul _))
    intro x hx
    have h2 := hsupp (h1 (h0 hx))
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le] at h2
    rw [mem_closedBall_zero_iff]
    have h3 : ‖x‖ ≤ t * r₂ := by
      rw [inv_mul_le_iff₀ ht] at h2
      exact h2
    nlinarith [norm_nonneg x]
  · intro x hx
    rw [mem_ball_zero_iff, not_lt] at hx
    have h1 : r₂ ≤ ‖t⁻¹ • x‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
      have : 1 ≤ t⁻¹ * ‖x‖ := by
        rw [← div_eq_inv_mul, one_le_div ht]
        linarith
      linarith
    simp [hz _ h1]

/-- Uniform sup bounds for the compact primitives and the angular tests of all degree-`m`
harmonics. -/
theorem crossRadius_test_bounds {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hprof : CrossRadiusProfile m η r₁ r₂) :
    ∃ Cχ Cψ : ℝ, 0 ≤ Cχ ∧ 0 ≤ Cψ ∧ ∀ a : Fin (2 * m + 1),
      (∀ y, ‖compactPrimitive m (sphHarm m a) η r₂ y‖ ≤ Cχ) ∧
        ∀ y, ‖compactPrimitiveTest m (sphHarm m a) η y‖ ≤ Cψ := by
  have hP : ∀ a : Fin (2 * m + 1), ContDiff ℝ ∞ (sphHarm m a) := fun a => contDiff_peval _
  have h1 : ∀ a : Fin (2 * m + 1), ∃ C : ℝ, ∀ y, ‖compactPrimitive m (sphHarm m a) η r₂ y‖ ≤ C :=
    fun a => by
      obtain ⟨hs, hc⟩ := compactPrimitive_smooth (m := m) (hP a) hprof.smooth hprof.support
        hprof.inner_pos
      exact hc.exists_bound_of_continuous hs.continuous
  have h2 : ∀ a : Fin (2 * m + 1), ∃ C : ℝ, ∀ y, ‖compactPrimitiveTest m (sphHarm m a) η y‖ ≤ C :=
    fun a => by
      have hs := test_contDiff (m := m) (hP a) hprof.smooth hprof.support hprof.inner_pos
      exact (test_hasCompactSupport hprof.support).exists_bound_of_continuous hs.continuous
  choose C₁ hC₁ using h1
  choose C₂ hC₂ using h2
  refine ⟨∑ a, |C₁ a|, ∑ a, |C₂ a|, Finset.sum_nonneg fun a _ => abs_nonneg _,
    Finset.sum_nonneg fun a _ => abs_nonneg _, fun a => ⟨fun y => ?_, fun y => ?_⟩⟩
  · exact (hC₁ a y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |C₁ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)))
  · exact (hC₂ a y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |C₂ a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)))

set_option maxHeartbeats 1600000 in
/-- **Cross-radius item (a), finite-volume cross-radius derivative bound.** -/
theorem crossRadiusDerivative_holds {M : NeutralMotif Λ} (G : GroundSequence M) (n : Cell → ℝ)
    (c : Phys) (ρ K : ℝ) (m : ℕ) (η : ℝ → ℝ) :
    crossRadiusDerivative_statement G n c ρ K m η := by
  intro hP
  obtain ⟨r₁, r₂, hprof⟩ := hP.profile
  have hρ := hP.separation_pos
  obtain ⟨Cχ, Cψ, hCχ0, hCψ0, hCb⟩ := crossRadius_test_bounds hprof
  obtain ⟨C₁, hC₁, hpb⟩ := crossRadius_stress_pairing_bound
  obtain ⟨L₀, ρ₀, hρ₀, hL⟩ := hpb (Λ := Λ) hρ
  obtain ⟨ρc, hρc, hchart⟩ := supercell_chart_radius Λ
  obtain ⟨Cp, hCp, rp, hrp, hevp⟩ := pole_square M hP.countMoment hP.uniformH2
    hP.uniformTagKinetic c ρ hρ hP.separated G hP.anchored 1 one_pos
  obtain ⟨Cc, hCc, rc, hrc, hevc⟩ := count_ball M hP.countMoment hP.uniformH2
    hP.uniformTagKinetic c ρ hρ hP.separated G hP.anchored 1 one_pos
  obtain ⟨Bl, hBl, hlog⟩ := freqAsm_mul_log_le 1
  have hN0 : 0 ≤ crossRadiusPropNConstant := (Classical.choose_spec nuclear_form_lower).1
  have hK0 : 0 ≤ K := le_trans (div_nonneg hN0 (sq_nonneg ρ)) hP.count_threshold
  have hZ0 : 0 ≤ centreCharge M c := centreCharge_nonneg M c
  refine ⟨2 * (C₁ * Cχ * Cψ) * (1 + K * Cc * Bl +
      centreCharge M c * Real.sqrt (Real.exp (1 / 2) * Cp)), ?_,
    min (ρ / 384) (min ρ₀ (min (ρc / 4) (min rp (min rc 1)))), ?_, ?_⟩
  · positivity
  · refine lt_min (by positivity) (lt_min hρ₀ (lt_min (by positivity) (lt_min hrp
      (lt_min hrc one_pos))))
  filter_upwards [G.size_tendsto.eventually_ge_atTop L₀, hevp, hevc] with j hjL hjp hjc
  intro b d r s hr hrs hs₀ D hD
  have hs : 0 < s := hr.trans_le hrs
  have hsρ : s ≤ ρ / 384 := hs₀.trans (min_le_left _ _)
  have hsρ₀ : s ≤ ρ₀ := hs₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsρc : s ≤ ρc / 4 :=
    hs₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsrp : s ≤ rp := hs₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hsrc : s ≤ rc := hs₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hs1 : s ≤ 1 := hs₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hr₂ : r₂ ≤ 1 := hprof.outer_le_one
  -- the derivative
  set E := G.ensemble j with hE
  obtain ⟨bc, hbc⟩ := hchart (G.size j) (G.size_pos j) c
  have hball : ball c (2 * s) ⊆ hardyChartRegion (Λ.supercell (G.size j) (G.size_pos j)) bc :=
    (ball_subset_ball (by linarith)).trans hbc
  have hweak := crossRadius_weak_real E c (2 * s) bc hball
  have hder := G.crossRadiusU_hasDerivAt_of_local c j b hprof.smooth hprof.support
    hprof.inner_pos
    (fun x => (2 : ℂ) • (Λ.supercell (G.size j) (G.size_pos j)).lift E.stressColumn (c + x))
    (E.chartColumn_locallyIntegrable c) hweak hr (show r * r₂ < 2 * s by nlinarith)
  have hDeq := hD.unique hder
  rw [hDeq]
  have hinner : inner ℂ (G.crossRadiusU c m η j d s) (r • lp.single 2 j (r ^ (1 - (m : ℤ)) •
        ∫ x, compactPrimitive m (sphHarm m b) η r₂ x •
          ((2 : ℂ) • (Λ.supercell (G.size j) (G.size_pos j)).lift E.stressColumn (c + r • x)))) =
      (((s ^ m)⁻¹ * (r * r ^ (1 - (m : ℤ))) * ((s ^ 3)⁻¹ * (r ^ 3)⁻¹) : ℝ) : ℂ) *
        ⟪∫ x, ((compactPrimitiveTest m (sphHarm m d) η (s⁻¹ • x) : ℝ) : ℂ) • E.chartColumn c x,
          ∫ x, ((compactPrimitive m (sphHarm m b) η r₂ (r⁻¹ • x) : ℝ) : ℂ) •
            ((2 : ℂ) • (Λ.supercell (G.size j) (G.size_pos j)).lift E.stressColumn (c + x))⟫_ℂ := by
    rw [← lp.single_smul, GroundSequence.crossRadiusU, lp.inner_single_left, lp.single_apply_self,
      GroundSequence.crossRadiusMoment_eq_radialMoment]
    exact crossRadius_inner_dilate m (E.chartColumn c)
      (fun x => (2 : ℂ) • (Λ.supercell (G.size j) (G.size_pos j)).lift E.stressColumn (c + x))
      (compactPrimitiveTest m (sphHarm m d) η) (compactPrimitive m (sphHarm m b) η r₂) hr hs
  rw [hinner]
  set ψd := compactPrimitiveTest m (sphHarm m d) η with hψd
  set χb := compactPrimitive m (sphHarm m b) η r₂ with hχb
  set Sx : Phys → ColumnSpace (Λ.supercell (G.size j) (G.size_pos j)) (spectators M (G.size j)) :=
    fun x => (Λ.supercell (G.size j) (G.size_pos j)).lift E.stressColumn (c + x) with hSx
  -- tests
  have hPb : ContDiff ℝ ∞ (sphHarm m b) := contDiff_peval _
  have hPd : ContDiff ℝ ∞ (sphHarm m d) := contDiff_peval _
  obtain ⟨hχs, hχc⟩ := compactPrimitive_smooth (m := m) hPb hprof.smooth hprof.support
    hprof.inner_pos
  have hψcont : Continuous ψd :=
    (test_contDiff (m := m) hPd hprof.smooth hprof.support hprof.inner_pos).continuous
  obtain ⟨hφT, hφsupp, hφB⟩ := crossRadius_scaled_test hχs hχc
    (compactPrimitive_tsupport (m := m) (P := sphHarm m b) hprof.support)
    (fun y hy => crossRadius_primitive_zero hprof.support hy) hr₂ hr (le_refl r)
  have hh : Continuous (fun x : Space => ((ψd (s⁻¹ • x) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hψcont.comp (continuous_const_smul s⁻¹))
  have hhB : ∀ x : Space, x ∉ ball (0 : Phys) s → ((ψd (s⁻¹ • x) : ℝ) : ℂ) = 0 := by
    intro x hx
    rw [mem_ball_zero_iff, not_lt] at hx
    have h1 : r₂ ≤ ‖s⁻¹ • x‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
      have : 1 ≤ s⁻¹ * ‖x‖ := by
        rw [← div_eq_inv_mul, one_le_div hs]
        exact hx
      linarith
    have h2 : ψd (s⁻¹ • x) = 0 :=
      crossRadius_test_zero (m := m) (P := sphHarm m d) hprof.smooth.continuous hprof.support h1
    simp [h2]
  obtain ⟨hCχb, -⟩ := hCb b
  obtain ⟨-, hCψd⟩ := hCb d
  have hbound := hL (G.size j) (G.size_pos j) hjL E c hP.separated K hP.count_threshold r s hr hrs
    (by linarith) (hsρ₀) _ _ hφT (hh) (by simpa using hφsupp) hφB hhB Cχ Cψ
    (fun x => by simpa [Complex.norm_real] using hCχb _)
    (fun x => by simpa [Complex.norm_real] using hCψd _)
  obtain ⟨hWint, hCint, hn2int, hIz0, hIx0, hbd⟩ := hbound
  have hmr := G.mass_pos c j hr
  have hms := G.mass_pos c j hs
  have hpref := crossRadiusPref_pos m hr hs
  have e2 : ∫ x : Phys, ((χb (r⁻¹ • x) : ℝ) : ℂ) • ((2 : ℂ) • Sx x) =
      (2 : ℂ) • ∫ x : Phys, ((χb (r⁻¹ • x) : ℝ) : ℂ) • Sx x := by
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact smul_comm _ _ _
  have hnorm : ‖(((s ^ m)⁻¹ * (r * r ^ (1 - (m : ℤ))) * ((s ^ 3)⁻¹ * (r ^ 3)⁻¹) : ℝ) : ℂ) *
      ⟪∫ x, ((ψd (s⁻¹ • x) : ℝ) : ℂ) • E.chartColumn c x,
        ∫ x : Phys, ((χb (r⁻¹ • x) : ℝ) : ℂ) • ((2 : ℂ) • Sx x)⟫_ℂ‖ =
      crossRadiusPref m r s * ‖⟪∫ x, ((ψd (s⁻¹ • x) : ℝ) : ℂ) • E.chartColumn c x,
        ∫ x : Phys, ((χb (r⁻¹ • x) : ℝ) : ℂ) • Sx x⟫_ℂ‖ := by
    have hf : 0 ≤ (s ^ m)⁻¹ * (r * r ^ (1 - (m : ℤ))) * ((s ^ 3)⁻¹ * (r ^ 3)⁻¹) := by
      have := hpref
      unfold crossRadiusPref at this
      linarith
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [e2, inner_smul_right, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hf, h2]
    unfold crossRadiusPref
    ring
  rw [hnorm]
  have hlog_le : (1 + |Real.log s|) ^ (8 / 5 : ℝ) ≤ (1 + |Real.log r|) ^ (8 / 5 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have h1 : Real.log r ≤ Real.log s := Real.log_le_log hr hrs
    have h2 : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
    rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith
  have hrL := hlog r hr (hrs.trans hs1)
  have hcs : ∫ x in ball (0 : Phys) s, E.chartCount c ρ (c + x) ≤
      Cc * (1 + |Real.log s|) ^ (8 / 5 : ℝ) * G.mass c j s := by
    simpa only [one_mul] using hjc s hs hsrc
  have hcr : ∫ x in ball (0 : Phys) r, E.chartCount c ρ (c + x) ≤
      Cc * (1 + |Real.log r|) ^ (8 / 5 : ℝ) * G.mass c j r := by
    simpa only [one_mul] using hjc r hr (hrs.trans hsrc)
  have hn2 : r ^ 2 * ∫ x in ball (0 : Phys) r, E.rellichDensity
        (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) / ‖x‖ ^ 2 ≤
      Cp * G.mass c j r := by
    simpa only [one_mul] using (hjp r hr (hrs.trans hsrp)).2
  have hns : ∫ x in ball (0 : Phys) s, E.rellichDensity
        (greenProjection (Λ.supercell (G.size j) (G.size_pos j)) (c + x)) ≤
      Real.exp (1 / 2) * G.mass c j s := by
    have := (ball_mass_le_gauss E c 1 s hs).2
    have h2 : (G.mass c j s) = (E.gaussMass c s).toReal := rfl
    rw [h2]
    simpa only [one_mul, one_pow] using this
  have hbd2 : ‖⟪∫ x, ((ψd (s⁻¹ • x) : ℝ) : ℂ) • E.chartColumn c x,
        ∫ x : Phys, ((χb (r⁻¹ • x) : ℝ) : ℂ) • Sx x⟫_ℂ‖ ≤ _ := hbd
  have hcomb := crossRadius_combine m (r := r) (s := s) (mr := G.mass c j r)
    (ms := G.mass c j s) (K := K) (Z := centreCharge M c) (Cc := Cc) (Ce := Real.exp (1 / 2))
    (Cp := Cp) (Bl := Bl) (Lr := (1 + |Real.log r|) ^ (8 / 5 : ℝ))
    (Ls := (1 + |Real.log s|) ^ (8 / 5 : ℝ)) (Cpair := C₁ * Cχ * Cψ) hr hrs hmr hms
    hIx0 hIz0
    (setIntegral_nonneg measurableSet_ball fun x _ => countForm_nonneg _ _)
    (setIntegral_nonneg measurableSet_ball fun x _ => countForm_nonneg _ _)
    (setIntegral_nonneg measurableSet_ball fun x _ => E.rellichDensity_nonneg _)
    (setIntegral_nonneg measurableSet_ball fun x _ =>
      div_nonneg (E.rellichDensity_nonneg _) (sq_nonneg _))
    hK0 hZ0 hCc (Real.exp_pos _).le hCp (by linarith [mul_nonneg hr.le (Real.rpow_nonneg
      (by positivity : (0 : ℝ) ≤ 1 + |Real.log r|) (8 / 5 : ℝ))]) (by positivity) (by positivity)
    (mul_nonneg (mul_nonneg hC₁ hCχ0) hCψ0) hlog_le hrL hcs hcr hns hn2
  refine (mul_le_mul_of_nonneg_left hbd2 hpref.le).trans ?_
  refine hcomb.trans (le_of_eq ?_)
  simp only [GroundSequence.crossRadiusA, GroundSequence.crossRadiusEnergy]
  ring

end ThermalCrystals.Ground
