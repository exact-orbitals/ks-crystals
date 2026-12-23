module

public import ThermalCrystals.Ground.OneHoleResidualSourceForms
public import ThermalCrystals.Ground.OneHoleResidualGraph

/-! # Normalization and averaging for the test with one electron held -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace ThermalCrystals.Ground

open Interacting

private theorem oneHoleResidualAnnularBump_smooth (k : ℕ) :
    ContDiff ℝ ∞ (oneHoleResidualAnnularBump k) := by
  unfold oneHoleResidualAnnularBump
  have hnorm : ContDiff ℝ ∞ (fun X : MixedSobolev.PartialWaveSpace k => ‖X‖ ^ 2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp (hnorm.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hnorm))

private theorem oneHoleResidualAnnularBump_nonneg (k : ℕ) (X : MixedSobolev.PartialWaveSpace k) :
    0 ≤ oneHoleResidualAnnularBump k X :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem oneHoleResidualAnnularBump_support (k : ℕ) :
    Function.support (oneHoleResidualAnnularBump k) ⊆
      {X | (3 / 5 : ℝ) < ‖X‖ ∧ ‖X‖ < 4 / 5} := by
  intro X hX
  have hprod := Function.mem_support.mp hX
  unfold oneHoleResidualAnnularBump at hprod
  have hlow := lt_of_not_ge (fun h => hprod (mul_eq_zero.mpr (Or.inl
    (Real.smoothTransition.zero_of_nonpos h))))
  have hhigh := lt_of_not_ge (fun h => hprod (mul_eq_zero.mpr (Or.inr
    (Real.smoothTransition.zero_of_nonpos h))))
  exact ⟨lt_of_not_ge fun hh => (not_lt_of_ge (sub_nonpos.mpr
      (pow_le_pow_left₀ (norm_nonneg X) hh 2))) hlow,
    lt_of_not_ge fun hh => (not_lt_of_ge (sub_nonpos.mpr
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) hh 2))) hhigh⟩

private theorem oneHoleResidualAnnularBump_compact (k : ℕ) :
    HasCompactSupport (oneHoleResidualAnnularBump k) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4 / 5))
  intro X hX
  exact mem_closedBall_zero_iff.mpr ((oneHoleResidualAnnularBump_support k hX).2.le)

private theorem oneHoleResidualAnnularBump_mass_pos (k : ℕ) :
    0 < ∫ X, oneHoleResidualAnnularBump k X := by
  have hcont := (oneHoleResidualAnnularBump_smooth k).continuous
  have hI : Integrable (oneHoleResidualAnnularBump k) volume :=
    hcont.integrable_of_hasCompactSupport (oneHoleResidualAnnularBump_compact k)
  let X : MixedSobolev.PartialWaveSpace k := EuclideanSpace.single 0 (7 / 10 : ℝ)
  have hX : ‖X‖ = 7 / 10 := by
    norm_num [X]
  have hval : oneHoleResidualAnnularBump k X ≠ 0 := by
    unfold oneHoleResidualAnnularBump
    rw [hX]
    exact mul_ne_zero (fun h => (by norm_num : ¬ (7 / 10 : ℝ) ^ 2 - (3 / 5) ^ 2 ≤ 0)
      (Real.smoothTransition.zero_iff_nonpos.mp h))
      (fun h => (by norm_num : ¬ (4 / 5 : ℝ) ^ 2 - (7 / 10) ^ 2 ≤ 0)
        (Real.smoothTransition.zero_iff_nonpos.mp h))
  exact (integral_pos_iff_support_of_nonneg (oneHoleResidualAnnularBump_nonneg k) hI).2
    (hcont.isOpen_support.measure_pos volume ⟨X, hval⟩)

/-- The test is nonnegative, smooth and supported strictly inside the scaled annulus. -/
theorem oneHoleResidualAnnularTest_properties (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (oneHoleResidualAnnularTest k ε) ∧
    (∀ X, 0 ≤ oneHoleResidualAnnularTest k ε X) ∧
    tsupport (oneHoleResidualAnnularTest k ε) ⊆
      {X | (3 / 5 : ℝ) * ε ≤ ‖X‖ ∧ ‖X‖ ≤ (4 / 5 : ℝ) * ε} := by
  let B : Set (MixedSobolev.PartialWaveSpace k) := {X | 3 / 5 * ε ≤ ‖X‖ ∧ ‖X‖ ≤ 4 / 5 * ε}
  have hB : IsClosed B := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hK := oneHoleResidualAnnularBump_mass_pos k
  refine ⟨?_, ?_, closure_minimal ?_ hB⟩
  · unfold oneHoleResidualAnnularTest
    exact ContDiff.mul contDiff_const ((oneHoleResidualAnnularBump_smooth k).comp
      (contDiff_id.const_smul _))
  · intro X
    unfold oneHoleResidualAnnularTest
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (inv_nonneg.mpr hK.le))
      (oneHoleResidualAnnularBump_nonneg k _)
  · intro X hx
    have hShape : ε⁻¹ • X ∈ Function.support (oneHoleResidualAnnularBump k) := by
      intro hn
      apply hx
      simp [oneHoleResidualAnnularTest, hn]
    obtain ⟨hlo, hhi⟩ := oneHoleResidualAnnularBump_support k hShape
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_eq_div] at hlo hhi
    exact ⟨(le_div_iff₀ hε).mp hlo.le, (div_le_iff₀ hε).mp hhi.le⟩

/-- The normalized test has mass one at all positive scales. -/
theorem oneHoleResidualAnnularTest_integral (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (∫ X, oneHoleResidualAnnularTest k ε X) = 1 := by
  let f := oneHoleResidualAnnularBump k
  have hmass := oneHoleResidualAnnularBump_mass_pos k
  have hdim : Module.finrank ℝ (MixedSobolev.PartialWaveSpace k) = 2 * k + 3 := by simp
  unfold oneHoleResidualAnnularTest
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f hε.le, hdim, smul_eq_mul]
  exact by dsimp [f] at *; field_simp [hmass.ne', hε.ne']

theorem oneHoleResidualAnnularTest_support_ball (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Function.support (oneHoleResidualAnnularTest k ε) ⊆ ball 0 ε := by
  intro X hX
  have hbound := ((oneHoleResidualAnnularTest_properties k hε).2.2 (subset_tsupport _ hX)).2
  exact mem_ball_zero_iff.mpr (hbound.trans_lt (by linarith))

private theorem oneHoleResidualAnnularTest_integrable (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (oneHoleResidualAnnularTest k ε) volume := by
  have hsmooth := (oneHoleResidualAnnularTest_properties k hε).1
  exact hsmooth.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
      ((oneHoleResidualAnnularTest_support_ball k hε).trans ball_subset_closedBall))

/-- An almost-everywhere bound on the scaled ball bounds the annular average by the same constant.
-/
theorem oneHoleResidualAnnularTest_average_bound (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {ε C : ℝ} (hε : 0 < ε)
    {u : MixedSobolev.PartialWaveSpace k → H} (hu : AEStronglyMeasurable u volume)
    (hbound : ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 ε)), ‖u X‖ ≤ C) :
    let f := fun X => oneHoleResidualAnnularTest k ε X • u X
    Integrable f volume ∧ ‖∫ X, f X‖ ≤ C := by
  intro f
  let φ := oneHoleResidualAnnularTest k ε
  have hφ : Integrable φ volume := oneHoleResidualAnnularTest_integrable k hε
  have hφ0 := (oneHoleResidualAnnularTest_properties k hε).2.1
  have hCf : Integrable (fun X => C * φ X) volume := hφ.const_mul C
  have hcompare : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), ‖f X‖ ≤ C * φ X := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).1 hbound] with X hX
    by_cases hs : X ∈ ball (0 : MixedSobolev.PartialWaveSpace k) ε
    · change ‖φ X • u X‖ ≤ C * φ X
      rw [norm_smul, Real.norm_of_nonneg (hφ0 X), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hX hs) (hφ0 X)
    · have hzero : φ X = 0 := Function.notMem_support.mp fun hm =>
        hs (oneHoleResidualAnnularTest_support_ball k hε hm)
      change ‖φ X • u X‖ ≤ C * φ X
      simp [hzero]
  have hf : Integrable f volume := hCf.mono' (hφ.aestronglyMeasurable.smul hu) hcompare
  refine ⟨hf, (norm_integral_le_integral_norm f).trans ?_⟩
  have hmono := integral_mono_ae hf.norm hCf hcompare
  rwa [integral_const_mul, oneHoleResidualAnnularTest_integral k hε, mul_one] at hmono

/-- The annular averages recover a value approached in the local essential norm. -/
theorem oneHoleResidualAnnularTest_tendsto (k : ℕ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] {u : MixedSobolev.PartialWaveSpace k → H}
    (hu : AEStronglyMeasurable u volume) (z : H)
    (hClose : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ),
      ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 r)), ‖u X - z‖ ≤ η) :
    Tendsto (fun ε => ∫ X, oneHoleResidualAnnularTest k ε X • u X) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  obtain ⟨r, hr, hb⟩ := hClose (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  let φ := oneHoleResidualAnnularTest k ε
  let v := fun X => u X - z
  have hv : AEStronglyMeasurable v volume := hu.sub aestronglyMeasurable_const
  have hbε : ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 ε)), ‖v X‖ ≤ η / 2 :=
    ae_mono (Measure.restrict_mono (ball_subset_ball hε.2.le) le_rfl) hb
  obtain ⟨hInt, hNorm⟩ := oneHoleResidualAnnularTest_average_bound k hε.1 hv hbε
  have hφz : Integrable (fun X => φ X • z) volume :=
    (oneHoleResidualAnnularTest_integrable k hε.1).smul_const z
  have hSplit : (fun X => φ X • u X) = (fun X => φ X • v X) + (fun X => φ X • z) := by
    funext X
    simp [v, Pi.add_apply, smul_sub]
  change dist (∫ X, φ X • u X) z < η
  rw [hSplit, integral_add' hInt hφz, integral_smul_const,
    oneHoleResidualAnnularTest_integral k hε.1, one_smul, dist_eq_norm, add_sub_cancel_right]
  exact hNorm.trans_lt (by linarith)

/-- The local ambient jet identifies the annular limit of the masked profile. -/
theorem oneHoleMaskedLiftedProfile_annular_tendsto {Λ : Lattice}
    {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
    (E : GroundCell M l hl) (c : Phys) (Z δ : ℝ)
    (k : ℕ) (a : Fin (2 * k + 1)) {R : ℝ} (hR : 0 < R)
    (J : List (Fin (2 * k + 3)) → MixedSobolev.PartialWaveSpace k →
      ColumnSpace (Λ.supercell l hl) (spectators M l)) (hJ : IsHilbertSobolevJet (k + 4) J)
    (hProfile : ∀ᵐ X ∂(volume : Measure (MixedSobolev.PartialWaveSpace k)), X ∈ ball 0 R →
      J [] X = oneHoleMaskedLiftedProfile E c Z δ k a X)
    (hZero : hilbertRep (J []) 0 = oneHoleMaskedTrace E c Z δ k a) :
    Tendsto (fun ε => ∫ X, oneHoleResidualAnnularTest k ε X •
      oneHoleMaskedLiftedProfile E c Z δ k a X) (𝓝[>] (0 : ℝ))
      (𝓝 (oneHoleMaskedTrace E c Z δ k a)) := by
  obtain ⟨hCont, hRep⟩ := sobolevEmbed_continuous_ae hJ (show 2 * k + 3 < 2 * (k + 4) by omega)
  have hClose (η : ℝ) (hη : 0 < η) : ∃ r > 0,
      ∀ᵐ X ∂((volume : Measure (MixedSobolev.PartialWaveSpace k)).restrict (ball 0 r)),
        ‖J [] X - oneHoleMaskedTrace E c Z δ k a‖ ≤ η := by
    obtain ⟨r, hr, hDiff⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := 0)) η hη
    refine ⟨r, hr, ?_⟩
    filter_upwards [ae_restrict_of_ae hRep, ae_restrict_mem measurableSet_ball] with X hX hIn
    rw [← hX, ← hZero, ← dist_eq_norm]
    exact (hDiff (mem_ball.mp hIn)).le
  have hBase := oneHoleResidualAnnularTest_tendsto k (hJ.memLp [] (by simp)).aestronglyMeasurable
    (oneHoleMaskedTrace E c Z δ k a) hClose
  refine hBase.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  apply integral_congr_ae
  filter_upwards [hProfile] with X hX
  by_cases hIn : X ∈ ball (0 : MixedSobolev.PartialWaveSpace k) R
  · rw [hX hIn]
  · have h0 : oneHoleResidualAnnularTest k ε X = 0 := Function.notMem_support.mp fun hm =>
      hIn (ball_subset_ball hε.2.le (oneHoleResidualAnnularTest_support_ball k hε.1 hm))
    simp [h0]

end ThermalCrystals.Ground
