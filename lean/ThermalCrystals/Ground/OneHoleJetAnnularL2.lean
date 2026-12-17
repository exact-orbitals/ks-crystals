import ThermalCrystals.Ground.OneHoleResidualAnnularTest
import ThermalCrystals.Ground.PartialWaveLiftDomain

/-!
# The annular test against `L²` columns, and the lifted-annulus shell transfer

Two estimates for piece 1 of the one-hole residual increment (J4).

* `oneHoleResidualAnnularTest_L2_bound`: if a column has mass at most `A² ε^{2k+3}` on the
  annulus `3ε/5 ≤ ‖X‖ ≤ 4ε/5` of the lifted space, its tested average is integrable and at most
  `√c₂ · A`, with `c₂` the squared mass of the unit test.
* `oneHole_gauged_annulus_le_shell`: the lifted-annulus mass of the gauged angular coefficient
  `e^{κ‖X‖} ‖X‖^{-k} angCoeff_{k,a} F ‖X‖` is at most the sphere area times `e^{2|κ|ε}` times the
  physical shell mass of `F` on the same radii.
-/

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal
namespace ThermalCrystals.Ground

/-- The annulus `3ε/5 ≤ ‖X‖ ≤ 4ε/5` that carries the annular test at scale `ε`. -/
def oneHoleAnnulus (k : ℕ) (ε : ℝ) : Set (PartialWaveSpace k) :=
  {X | (3 / 5 : ℝ) * ε ≤ ‖X‖ ∧ ‖X‖ ≤ (4 / 5 : ℝ) * ε}

theorem measurableSet_oneHoleAnnulus (k : ℕ) (ε : ℝ) : MeasurableSet (oneHoleAnnulus k ε) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

/-- The test at scale `ε` is the unit test rescaled with the normalization `ε^{-(2k+3)}`. -/
theorem oneHoleResidualAnnularTest_scale (k : ℕ) (ε : ℝ) (X : PartialWaveSpace k) :
    oneHoleResidualAnnularTest k ε X =
      (ε ^ (2 * k + 3))⁻¹ * oneHoleResidualAnnularTest k 1 (ε⁻¹ • X) := by
  simp only [oneHoleResidualAnnularTest, one_pow, inv_one, one_smul, one_mul]
  ring

/-- The squared mass of the test at scale `ε` is `ε^{-(2k+3)}` times that at scale one. -/
theorem oneHoleResidualAnnularTest_sq_integral (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∫ X, oneHoleResidualAnnularTest k ε X ^ 2) =
      (ε ^ (2 * k + 3))⁻¹ * ∫ X, oneHoleResidualAnnularTest k 1 X ^ 2 := by
  have hdim : Module.finrank ℝ (PartialWaveSpace k) = 2 * k + 3 := by simp
  simp_rw [oneHoleResidualAnnularTest_scale k ε, mul_pow]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun Y => oneHoleResidualAnnularTest k 1 Y ^ 2) hε.le,
    hdim, smul_eq_mul]
  have : ε ^ (2 * k + 3) ≠ 0 := pow_ne_zero _ hε.ne'
  field_simp

/-- **The annular test against a column with an `L²` shell bound.** If the mass of `u` on the
annulus of scale `ε` is at most `A² ε^{2k+3}`, then the tested average of `u` is integrable and
at most `√c₂ · A`, where `c₂` is the squared mass of the unit test. -/
theorem oneHoleResidualAnnularTest_L2_bound (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A)
    {u : PartialWaveSpace k → H} (hu : AEStronglyMeasurable u volume)
    (hint : IntegrableOn (fun X => ‖u X‖ ^ 2) (oneHoleAnnulus k ε) volume)
    (hmass : (∫ X in oneHoleAnnulus k ε, ‖u X‖ ^ 2) ≤ A ^ 2 * ε ^ (2 * k + 3)) :
    let f := fun X => oneHoleResidualAnnularTest k ε X • u X
    Integrable f volume ∧
      ‖∫ X, f X‖ ≤ Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) * A := by
  intro f
  obtain ⟨hsm, hnn, hts⟩ := oneHoleResidualAnnularTest_properties k hε
  obtain ⟨hsm1, -, hts1⟩ := oneHoleResidualAnnularTest_properties k one_pos
  have hcomp (e : ℝ) (he : 0 < e) : HasCompactSupport (oneHoleResidualAnnularTest k e) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 e) ?_
    intro X hX
    have hb := ((oneHoleResidualAnnularTest_properties k he).2.2 (subset_tsupport _ hX)).2
    exact mem_closedBall_zero_iff.mpr (hb.trans (by linarith))
  have hφ2 : Integrable (fun X => oneHoleResidualAnnularTest k ε X ^ 2) volume :=
    (hsm.continuous.memLp_of_hasCompactSupport (p := 2) (hcomp ε hε)).integrable_sq
  have hc2 : 0 ≤ ∫ X, oneHoleResidualAnnularTest k 1 X ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hn : 0 < ε ^ (2 * k + 3) := pow_pos hε _
  let g : PartialWaveSpace k → ℝ := (oneHoleAnnulus k ε).indicator fun X => ‖u X‖ ^ 2
  have hg : Integrable g volume := hint.integrable_indicator (measurableSet_oneHoleAnnulus k ε)
  have hφ0 : ∀ X, X ∉ oneHoleAnnulus k ε → oneHoleResidualAnnularTest k ε X = 0 := fun X hX =>
    image_eq_zero_of_notMem_tsupport fun h => hX (hts h)
  -- pointwise AM-GM with a free parameter
  have pt : ∀ s > 0, ∀ X, ‖f X‖ ≤ (s * oneHoleResidualAnnularTest k ε X ^ 2 + g X / s) / 2 := by
    intro s hs X
    change ‖oneHoleResidualAnnularTest k ε X • u X‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hnn X)]
    by_cases hX : X ∈ oneHoleAnnulus k ε
    · have hgX : g X = ‖u X‖ ^ 2 := indicator_of_mem hX _
      rw [hgX]
      have h := sq_nonneg (s * oneHoleResidualAnnularTest k ε X - ‖u X‖)
      rw [le_div_iff₀ two_pos, ← sub_nonneg]
      have : s * oneHoleResidualAnnularTest k ε X ^ 2 + ‖u X‖ ^ 2 / s -
          oneHoleResidualAnnularTest k ε X * ‖u X‖ * 2 =
          (s * oneHoleResidualAnnularTest k ε X - ‖u X‖) ^ 2 / s := by
        field_simp; ring
      rw [this]
      positivity
    · rw [hφ0 X hX, zero_mul]
      have : 0 ≤ g X := indicator_nonneg (fun _ _ => sq_nonneg _) X
      positivity
  have hfm : AEStronglyMeasurable f volume := hsm.continuous.aestronglyMeasurable.smul hu
  have hdom (s : ℝ) (hs : 0 < s) :
      Integrable (fun X => (s * oneHoleResidualAnnularTest k ε X ^ 2 + g X / s) / 2) volume :=
    ((hφ2.const_mul s).add (hg.div_const s)).div_const 2
  have hf : Integrable f volume := (hdom 1 one_pos).mono' hfm (.of_forall (pt 1 one_pos))
  refine ⟨hf, ?_⟩
  -- choose the parameter
  have key : ∀ s > 0, ‖∫ X, f X‖ ≤
      (s * ((ε ^ (2 * k + 3))⁻¹ * (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2)) +
        A ^ 2 * ε ^ (2 * k + 3) / s) / 2 := by
    intro s hs
    refine (norm_integral_le_integral_norm f).trans
      ((integral_mono hf.norm (hdom s hs) (pt s hs)).trans ?_)
    rw [integral_div, integral_add (hφ2.const_mul s) (hg.div_const s), integral_const_mul,
      integral_div, oneHoleResidualAnnularTest_sq_integral k hε]
    gcongr
    rw [integral_indicator (measurableSet_oneHoleAnnulus k ε)]
    exact hmass
  by_cases hc : (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) = 0
  · -- degenerate unit test: let the parameter grow
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have := key (A ^ 2 * ε ^ (2 * k + 3) / η) (by positivity)
    rw [hc, mul_zero, mul_zero, zero_add] at this
    have e : A ^ 2 * ε ^ (2 * k + 3) / (A ^ 2 * ε ^ (2 * k + 3) / η) = η := by field_simp
    rw [e] at this
    rw [hc, Real.sqrt_zero, zero_mul, zero_add]
    linarith
  · have hcpos : 0 < (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) :=
      lt_of_le_of_ne hc2 (Ne.symm hc)
    have := key (A * ε ^ (2 * k + 3) / Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2))
      (by positivity)
    have hs := Real.sq_sqrt hc2
    have hsq : 0 < Real.sqrt (∫ X, oneHoleResidualAnnularTest k 1 X ^ 2) := Real.sqrt_pos.mpr hcpos
    refine this.trans_eq ?_
    field_simp
    rw [hs]
    ring

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The squared angular coefficient at radius `r` is at most the squared mass of the
column on the sphere of radius `r`. -/
theorem oneHole_enorm_angCoeff_sq_le (k : SphIdx) (u : Phys → V) (r : ℝ)
    (sm : StronglyMeasurable u) :
    ‖angCoeff k u r‖ₑ ^ 2 ≤ ∫⁻ ω : sphere (0 : Phys) 1, ‖u (r • (ω : Phys))‖ₑ ^ 2 ∂sphMeasure := by
  let y := fun ω : sphere (0 : Phys) 1 => ‖Yk k ω‖ₑ
  let v := fun ω : sphere (0 : Phys) 1 => ‖u (r • (ω : Phys))‖ₑ
  have unit : (∫⁻ ω, y ω ^ (2 : ℝ) ∂sphMeasure) = 1 := by
    have z := lintegral_enorm_sq_one_Yk k.1 k.2 (1 : ℂ)
    simpa only [y, Yk, eNorm_smul, eNorm_one, mul_one, one_pow, ENNReal.rpow_two] using z
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq sphMeasure Real.HolderConjugate.two_two
    ((continuous_Yk k).comp continuous_subtype_val).eNorm.aemeasurable
    ((sm.comp_measurable (measurable_subtype_coe.const_smul r)).eNorm.aemeasurable)
  change (∫⁻ ω, y ω * v ω ∂sphMeasure) ≤ (∫⁻ ω, y ω ^ (2 : ℝ) ∂sphMeasure) ^ (1 / (2 : ℝ)) *
    (∫⁻ ω, v ω ^ (2 : ℝ) ∂sphMeasure) ^ (1 / (2 : ℝ)) at h
  rw [unit, ENNReal.one_rpow, one_mul] at h
  have t : ‖angCoeff k u r‖ₑ ≤ ∫⁻ ω, y ω * v ω ∂sphMeasure := by
    simpa only [angCoeff, eNorm_smul, y, v] using eNorm_integral_le_lintegral_eNorm
      (μ := sphMeasure) (fun ω : sphere (0 : Phys) 1 => Yk k ω • u (r • (ω : Phys)))
  have sq := pow_le_pow_left' (t.trans h) 2
  have cancel (c : ℝ≥0∞) : (c ^ (1 / (2 : ℝ))) ^ 2 = c := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [cancel] at sq
  simpa only [v, ENNReal.rpow_two] using sq

/-- The physical shell `3ε/5 ≤ ‖x‖ ≤ 4ε/5` matching the lifted annulus. -/
def oneHolePhysShell (ε : ℝ) : Set Phys := {x | (3 / 5 : ℝ) * ε ≤ ‖x‖ ∧ ‖x‖ ≤ (4 / 5 : ℝ) * ε}

/-- **Lifted annulus mass of a gauged angular coefficient.** The mass of
`X ↦ e^{κ‖X‖} ‖X‖^{-k} · angCoeff_{k,a} F ‖X‖` on the lifted annulus of scale `ε` is at most the
sphere area times `e^{2|κ|ε}` times the mass of `F` on the physical shell of the same radii. -/
theorem oneHole_gauged_annulus_le_shell (k : ℕ) (a : Fin (2 * k + 1)) (F : Phys → V)
    (sm : StronglyMeasurable F) (κ ε : ℝ) :
    (∫⁻ X in oneHoleAnnulus k ε,
      ‖(Real.exp (κ * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ F ‖X‖‖ₑ ^ 2) ≤
      partialWaveArea k * ENNReal.ofReal (Real.exp (2 * |κ| * ε)) *
        ∫⁻ x in oneHolePhysShell ε, ‖F x‖ₑ ^ 2 := by
  let I : Set ℝ := {r | (3 / 5 : ℝ) * ε ≤ r ∧ r ≤ (4 / 5 : ℝ) * ε}
  have hI : MeasurableSet I := (measurableSet_le measurable_const measurable_id).inter
    (measurableSet_le measurable_id measurable_const)
  let A : ℝ → V := I.indicator fun r => Real.exp (κ * r) • angCoeff ⟨k, a⟩ F r
  have hA : StronglyMeasurable A :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable).smul
      (stronglyMeasurable_angCoeff ⟨k, a⟩ sm)).indicator hI
  have lhs : (∫⁻ X in oneHoleAnnulus k ε,
      ‖(Real.exp (κ * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ F ‖X‖‖ₑ ^ 2) =
      ∫⁻ z : PartialWaveSpace k, ‖(‖z‖⁻¹) ^ k • A ‖z‖‖ₑ ^ 2 := by
    rw [← lintegral_indicator (measurableSet_oneHoleAnnulus k ε)]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ oneHoleAnnulus k ε
    · have hz' : ‖z‖ ∈ I := hz
      rw [indicator_of_mem hz]
      simp only [A]
      rw [indicator_of_mem hz', smul_smul, inv_pow, mul_comm ((‖z‖ ^ k)⁻¹)]
    · have hz' : ‖z‖ ∉ I := hz
      rw [indicator_of_notMem hz]
      simp only [A]
      rw [indicator_of_notMem hz', smul_zero]
      simp
  rw [lhs, partialWave_rescaled_lintegral k hA, mul_assoc]
  refine mul_le_mul_right ?_ _
  have hS : MeasurableSet (oneHolePhysShell ε) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hG : Measurable fun x : Phys => (oneHolePhysShell ε).indicator (fun y => ‖F y‖ₑ ^ 2) x :=
    (sm.eNorm.pow_const 2).indicator hS
  rw [← lintegral_indicator hS, lintegral_polar_radial hG,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  by_cases hrI : r ∈ I
  · have hsh : ∀ ω : sphere (0 : Phys) 1, r • (ω : Phys) ∈ oneHolePhysShell ε := by
      intro ω
      have hn : ‖r • (ω : Phys)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere ω, mul_one]
      change _ ≤ ‖r • (ω : Phys)‖ ∧ ‖r • (ω : Phys)‖ ≤ _
      rw [hn]; exact hrI
    simp only [A, indicator_of_mem hrI, indicator_of_mem (hsh _)]
    rw [eNorm_smul, mul_pow, ← mul_assoc, ← mul_assoc]
    have he : ‖Real.exp (κ * r)‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp (2 * |κ| * ε)) := by
      rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h1 : κ * r ≤ |κ| * ε := by
        have := hrI.2
        calc κ * r ≤ |κ| * r := mul_le_mul_of_nonneg_right (le_abs_self κ) hr0.le
          _ ≤ |κ| * ε := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
      push_cast
      linarith
    calc ENNReal.ofReal (r ^ 2) * ‖Real.exp (κ * r)‖ₑ ^ 2 * ‖angCoeff ⟨k, a⟩ F r‖ₑ ^ 2
        = ‖Real.exp (κ * r)‖ₑ ^ 2 * (ENNReal.ofReal (r ^ 2) * ‖angCoeff ⟨k, a⟩ F r‖ₑ ^ 2) := by ring
      _ ≤ ENNReal.ofReal (Real.exp (2 * |κ| * ε)) *
          (ENNReal.ofReal (r ^ 2) * ∫⁻ ω, ‖F (r • (ω : Phys))‖ₑ ^ 2 ∂sphMeasure) :=
        mul_le_mul' he (mul_le_mul_right (oneHole_enorm_angCoeff_sq_le ⟨k, a⟩ F r sm) _)
      _ = _ := (mul_assoc _ _ _).symm
  · simp only [A, indicator_of_notMem hrI, eNorm_zero]
    simp

end Transfer

end ThermalCrystals.Ground
