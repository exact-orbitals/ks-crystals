module

public import ThermalCrystals.Ground.AnnularMomentScaling
public import ThermalCrystals.Ground.LocalPoleBound
public import ThermalCrystals.Ground.AnnularMomentAlgebra
public import ThermalCrystals.Ground.FrequencyBounds
public import ThermalCrystals.Ground.OneHoleForm

/-!
# The radial derivative of an annular moment

For a degree `m`, an index `a` and a smooth radial factor `η` supported in an annulus of the unit
ball, `u(t) = t⁻ᵐ ∫ η(|ξ|) Y(ξ / |ξ|) F(t ξ) dξ` is the annular moment of the chart column `F`. Its
radial derivative is the integral of the stress column against the compact primitive of the test,
so the two-radius pairing bound controls the pairing of `t ∂ₜ u(t)` with an outer value `u(s)`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Laplacian

namespace ThermalCrystals.Ground

open Interacting Spectator ColumnChart


variable {Λ : Lattice} {M : NeutralMotif Λ}

/-- A smooth profile supported in `[r₁, r₂]` vanishes at every `t ≥ r₂`. -/
theorem annularMoment_eta_zero {η : ℝ → ℝ} {r₁ r₂ : ℝ} (hη : Continuous η)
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
theorem annularMoment_primitive_zero {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hs : tsupport η ⊆ Icc r₁ r₂) {y : Phys} (hy : r₂ ≤ ‖y‖) :
    compactPrimitive m P η r₂ y = 0 := by
  simp [compactPrimitive, radial_eq_zero_of_mem hs hy]

/-- The angular test vanishes outside the open ball of radius `r₂`. -/
theorem annularMoment_test_zero {m : ℕ} {P : Phys → ℝ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : Continuous η) (hs : tsupport η ⊆ Icc r₁ r₂) {y : Phys} (hy : r₂ ≤ ‖y‖) :
    compactPrimitiveTest m P η y = 0 := by
  simp [compactPrimitiveTest, annularMoment_eta_zero hη hs hy]

/-- A real test supported in the ball of radius `r₂ ≤ 1`, dilated to radius `t ≤ ρ`. -/
theorem annularMoment_scaled_test {χ : Phys → ℝ} {r₂ : ℝ} (hχs : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ closedBall (0 : Phys) r₂)
    (hz : ∀ y : Phys, r₂ ≤ ‖y‖ → χ y = 0) (hr₂ : r₂ ≤ 1) {t ρ : ℝ} (ht : 0 < t) (htρ : t ≤ ρ) :
    IsTest (fun x : Phys => ((χ (t⁻¹ • x) : ℝ) : ℂ)) ∧
      tsupport (fun x : Phys => ((χ (t⁻¹ • x) : ℝ) : ℂ)) ⊆ closedBall 0 ρ ∧
      ∀ x : Phys, x ∉ ball (0 : Phys) ρ → ((χ (t⁻¹ • x) : ℝ) : ℂ) = 0 := by
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp (hχs.comp (contDiff_const_smul t⁻¹)), ?_⟩, ?_, ?_⟩
  · have h1 : HasCompactSupport (fun x : Phys => χ (t⁻¹ • x)) :=
      hχc.comp_smul (inv_ne_zero ht.ne')
    exact h1.comp_left (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero
  · have h0 : tsupport (fun x : Phys => ((χ (t⁻¹ • x) : ℝ) : ℂ)) ⊆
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

theorem oneHoleAnnularMoment_eq_radialMoment {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (c : Phys) (m : ℕ) (η : ℝ → ℝ) (a : Fin (2 * m + 1)) :
    oneHoleAnnularMoment E c m η a = radialMoment m (sphHarm m a) η (E.chartColumn c) := by
  funext r
  refine congrArg (fun v => (((r ^ m)⁻¹ : ℝ) : ℂ) • v) (integral_congr_ae (ae_of_all _ fun x => ?_))
  change annularMomentTest m η a x • E.chartColumn c (r • x) = _
  rw [annularMomentTest_eq_compactPrimitiveTest]
  rfl

/-- **The radial derivative.** `∂ₜ u(t) = 2 t^(1 - m) ∫ χ(ξ) S(t ξ) dξ`, where `S` is the stress
column and `χ` the compact primitive of the test. -/
theorem hasDerivAt_oneHoleAnnularMoment {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl) (c : Phys)
    {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ R : ℝ} (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * m + 1))
    {b : Fin 3 → ℝ} (hball : ball c R ⊆ hardyChartRegion (Λ.supercell l hl) b) {t : ℝ}
    (ht : 0 < t) (htR : t * r₂ < R) :
    HasDerivAt (oneHoleAnnularMoment E c m η a)
      (t ^ (1 - (m : ℤ)) • ∫ x, compactPrimitive m (sphHarm m a) η r₂ x •
        ((2 : ℂ) • (Λ.supercell l hl).lift E.stressColumn (c + t • x))) t := by
  rw [oneHoleAnnularMoment_eq_radialMoment]
  exact radialMoment_hasDerivAt_of_local
    (G := fun x => (2 : ℂ) • (Λ.supercell l hl).lift E.stressColumn (c + x)) (contDiff_peval _)
    (sphHarm_laplacian m a) (fun s _ x => sphHarm_smul m a s x) hη.smooth hη.support hη.inner_pos
    (E.chartColumn_locallyIntegrable c) (weak_equation_real E c R b hball) ht htR

/-- Change of variables in the pairing of an outer moment with a derivative. -/
theorem norm_inner_dilate_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (m : ℕ) (F S : Phys → H) (ψ χ : Phys → ℝ) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) :
    ‖⟪((s ^ m)⁻¹ : ℝ) • ∫ x, ψ x • F (s • x),
        t • (t ^ (1 - (m : ℤ)) • ∫ x, χ x • ((2 : ℂ) • S (t • x)))⟫_ℂ‖ =
      momentPrefactor m t s *
        ‖⟪∫ x, ((ψ (s⁻¹ • x) : ℝ) : ℂ) • F x, ∫ x, ((χ (t⁻¹ • x) : ℝ) : ℂ) • S x⟫_ℂ‖ := by
  rw [inner_dilate m F (fun x => (2 : ℂ) • S x) ψ χ ht hs]
  simp only [smul_comm _ (2 : ℂ), integral_smul, inner_smul_right, norm_mul]
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_ofNat]
  unfold momentPrefactor
  ring

/-- **The pairing bound.** With the normalized masses `A` and energies `e` of a member of the
sequence, `|⟪u(s), t ∂ₜ u(t)⟫| ≤ C √(A(t) A(s)) (√(t / s) √(e(t) e(s)) + t)` for all small radii
`t ≤ s`, uniformly along the sequence. -/
theorem exists_annularMoment_pairing_bound
    {c : Phys} {ρ : ℝ} (hρ : 0 < ρ) (hsep : ChartSeparated M c ρ)
    (G : GroundSequence M) (hanc : G.Anchored c (ρ / 96)) {m : ℕ} {η : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hη : OneHoleAnnularProfile η r₁ r₂) (a : Fin (2 * m + 1)) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ᶠ j in atTop, ∀ t s : ℝ, 0 < t → t ≤ s → s ≤ r₀ →
      ∃ D, HasDerivAt (oneHoleAnnularMoment (G.ensemble j) c m η a) D t ∧
        ‖⟪oneHoleAnnularMoment (G.ensemble j) c m η a s, t • D⟫_ℂ‖ ≤
          C * (Real.sqrt (G.massQuotient c m j t * G.massQuotient c m j s) *
            (Real.sqrt (t / s) *
              Real.sqrt (G.heldEnergy c ρ (heldNucleusConst / ρ ^ 2) j t *
                G.heldEnergy c ρ (heldNucleusConst / ρ ^ 2) j s) + t)) := by
  have hP : ContDiff ℝ ∞ (sphHarm m a) := contDiff_peval _
  obtain ⟨hχ, hχc⟩ := compactPrimitive_smooth (m := m) hP hη.smooth hη.support hη.inner_pos
  have hψ : Continuous (compactPrimitiveTest m (sphHarm m a) η) :=
    (test_contDiff hP hη.smooth hη.support hη.inner_pos).continuous
  obtain ⟨Cχ, hCχ⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨Cψ, hCψ⟩ := (test_hasCompactSupport (m := m) (P := sphHarm m a)
    hη.support).exists_bound_of_continuous hψ
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  set K := heldNucleusConst / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := div_nonneg (Classical.choose_spec nuclear_form_lower).1 (sq_nonneg ρ)
  have hZ0 : 0 ≤ centreCharge M c := centreCharge_nonneg M c
  obtain ⟨C₁, hC₁, hpair⟩ := stress_pairing_bound
  obtain ⟨L₀, ρ₀, hρ₀, hL⟩ := hpair (Λ := Λ) hρ
  obtain ⟨ρc, hρc, hchart⟩ := supercell_chart_radius Λ
  obtain ⟨Cp, hCp, rp, hrp, hevp⟩ := pole_square M c ρ hρ hsep G hanc 1
  obtain ⟨Cc, hCc, rc, hrc, hevc⟩ := count_ball M c ρ hρ hsep G hanc 1 one_pos
  obtain ⟨Bl, hBl, hlog⟩ := mul_log_rpow_le 1
  refine ⟨2 * (C₁ * Cχ * Cψ) * (1 + K * Cc * Bl +
      centreCharge M c * Real.sqrt (Real.exp (1 / 2) * Cp)), by positivity,
    min (min (ρ / 384) ρ₀) (min (min (ρc / 4) rp) (min rc 1)), by positivity, ?_⟩
  filter_upwards [G.size_tendsto.eventually_ge_atTop L₀, hevp, hevc] with j hjL hjp hjc
  intro t s ht hts hs₀
  have hs : 0 < s := ht.trans_le hts
  obtain ⟨⟨hsρ, hsρ₀⟩, ⟨hsρc, hsrp⟩, hsrc, hs1⟩ :
      (s ≤ ρ / 384 ∧ s ≤ ρ₀) ∧ (s ≤ ρc / 4 ∧ s ≤ rp) ∧ s ≤ rc ∧ s ≤ 1 := by
    simpa only [le_min_iff] using hs₀
  set E := G.ensemble j with hE
  obtain ⟨b, hb⟩ := hchart (G.size j) (G.size_pos j) c
  refine ⟨_, hasDerivAt_oneHoleAnnularMoment E c hη a hb ht
    (by nlinarith [hη.outer_le_one]), ?_⟩
  obtain ⟨hφT, hφs, hφB⟩ := annularMoment_scaled_test hχ hχc
    (compactPrimitive_tsupport (m := m) (P := sphHarm m a) hη.support)
    (fun y hy => annularMoment_primitive_zero hη.support hy) hη.outer_le_one ht le_rfl
  have hhB : ∀ x : Phys, x ∉ ball (0 : Phys) s →
      ((compactPrimitiveTest m (sphHarm m a) η (s⁻¹ • x) : ℝ) : ℂ) = 0 := by
    intro x hx
    rw [mem_ball_zero_iff, not_lt] at hx
    rw [annularMoment_test_zero hη.continuous hη.support, Complex.ofReal_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]
    refine hη.outer_le_one.trans ?_
    rwa [← div_eq_inv_mul, one_le_div hs]
  obtain ⟨-, -, -, hIs0, hIt0, hbd⟩ := hL (G.size j) (G.size_pos j) hjL E c hsep K le_rfl t s ht
    hts (by linarith) hsρ₀ _ (fun x => ((compactPrimitiveTest m (sphHarm m a) η (s⁻¹ • x) : ℝ) : ℂ))
    hφT (Complex.continuous_ofReal.comp (hψ.comp (continuous_const_smul s⁻¹))) hφs hφB hhB Cχ Cψ
    (fun x => (Complex.norm_real _).trans_le (hCχ _))
    (fun x => (Complex.norm_real _).trans_le (hCψ _))
  have hmt := G.mass_pos c j ht
  have hms := G.mass_pos c j hs
  have hpref := momentPrefactor_pos m ht hs
  rw [oneHoleAnnularMoment_eq_radialMoment]
  refine (norm_inner_dilate_two m (E.chartColumn c)
    (fun x => (Λ.supercell (G.size j) (G.size_pos j)).lift E.stressColumn (c + x)) _ _ ht
    hs).trans_le ?_
  refine (mul_le_mul_of_nonneg_left hbd hpref.le).trans ?_
  have hlogs : (1 + |Real.log s|) ^ (8 / 5 : ℝ) ≤ (1 + |Real.log t|) ^ (8 / 5 : ℝ) := by
    have h1 : Real.log t ≤ Real.log s := Real.log_le_log ht hts
    have h2 : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
    rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hns := (ball_mass_le_gauss E c 1 s hs).2
  simp only [one_mul, one_pow] at hns hjc hjp
  refine (moment_terms_sum_le m (Ce := Real.exp (1 / 2)) (Cp := Cp) (Cc := Cc) (Bl := Bl)
    (Lr := (1 + |Real.log t|) ^ (8 / 5 : ℝ)) (Ls := (1 + |Real.log s|) ^ (8 / 5 : ℝ))
    (mr := G.mass c j t) (ms := G.mass c j s) (Cpair := C₁ * Cχ * Cψ) ht hts hmt hms
    (setIntegral_nonneg measurableSet_ball fun x _ => countForm_nonneg _ _)
    (setIntegral_nonneg measurableSet_ball fun x _ => countForm_nonneg _ _)
    (setIntegral_nonneg measurableSet_ball fun x _ => E.rellichDensity_nonneg _)
    (setIntegral_nonneg measurableSet_ball fun x _ =>
      div_nonneg (E.rellichDensity_nonneg _) (sq_nonneg _))
    hK0 hZ0 hCc (Real.exp_pos _).le hCp hBl (by positivity) (by positivity)
    hlogs (hlog t ht (hts.trans hs1)) (hjc s hs hsrc) (hjc t ht (hts.trans hsrc)) hns
    (hjp t ht (hts.trans hsrp)).2).trans_eq ?_
  simp only [GroundSequence.massQuotient, GroundSequence.heldEnergy]
  rfl

end ThermalCrystals.Ground
