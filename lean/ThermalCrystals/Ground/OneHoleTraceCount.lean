import ThermalCrystals.Ground.OneHoleStatements
import ThermalCrystals.Ground.FieldWeightedJetUniqueTag
import ThermalCrystals.Ground.PartialWaveLiftDomain
import ThermalCrystals.Ground.TheoremJRadialTransfer

/-! # Count moments before and after the one-hole harmonic trace -/

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace ThermalCrystals.Ground

open PhysicalBoundary Transport

private theorem oneHoleSmoothRep_outerTube {Λ : Lattice} {l : ℕ} (hl : 1 ≤ l)
    (n : ℕ) (c : Phys) {δ : ℝ} (hδ : 0 < δ) :
    let S := Λ.supercell l hl
    let θ := oneHoleSmoothRep (cellPoint S c) (δ / (l : ℝ)) n
    (∀ q, 0 ≤ θ q ∧ θ q ≤ 1) ∧
      ∀ q, taggedCount (radialCoreBall S c (oneHolePhysRadius Λ δ)) q ≠ 0 → θ q = 0 := by
  intro S θ
  have hfit := radialCoreBall_subset_oneHoleBall hl (c := c) (mul_oneHolePhysRadius_lt_two_mul Λ hδ)
  have hWidth : 0 < δ / (l : ℝ) := div_pos hδ (by exact_mod_cast (show 0 < l by omega))
  constructor
  · intro q
    exact ⟨oneHoleSmoothSymbol_nonneg _ _ _ (0, 0, q), oneHoleSmoothSymbol_le_one _ _ _ (0, 0, q)⟩
  · intro q hCount
    change oneHoleSmoothSymbol (cellPoint S c) (δ / (l : ℝ)) n (0, 0, q) = 0
    apply oneHoleSmoothSymbol_eq_zero hWidth
    intro hSupport
    have hOut (i : Fin n) : (q i).1 ∉ radialCoreBall S c (oneHolePhysRadius Λ δ) := by
      intro hIn
      have hDist := mem_ball.mp (hfit hIn)
      rw [dist_comm] at hDist
      exact (not_lt_of_ge (hSupport i)) hDist
    apply hCount
    classical
    unfold taggedCount regionTagCount
    rw [Finset.filter_eq_empty_iff.mpr (fun i _ => hOut i)]
    simp

/-- The smooth-masked one-hole column has all translated polynomial count moments
on a fixed physical chart, uniformly over large cells and the ground ensemble. -/
theorem oneHole_masked_chart_count_bound {Λ : Lattice} (M : NeutralMotif Λ)
    {δ : ℝ} (hδ : 0 < δ) (r_window : ℝ) (p : ℕ) :
    ∃ (C : ℝ) (L₀ : ℕ), 0 ≤ C ∧
      ∀ l (hl : 1 ≤ l), L₀ ≤ l → ∀ (E : GroundCell M l hl) (c y : Phys),
        let S := Λ.supercell l hl
        let n := spectators M l
        let b := oneHoleSmoothMask S n (cellPoint S c) (δ / (l : ℝ))
        (∫⁻ X in ball (0 : Phys) (oneHolePhysRadius Λ δ),
          ∫⁻ w, ENNReal.ofReal ((1 + taggedCount (radialCoreBall S y r_window) w.2.2) ^ p *
            ‖b (E.chartColumn c X) w‖ ^ 2) ∂columnMeasure S n) ≤ ENNReal.ofReal C := by
  let r := oneHolePhysRadius Λ δ
  obtain ⟨L₀, hFits⟩ := chartFits_supercell Λ r
  obtain ⟨C, hC, hBound⟩ := FieldWeightedJets.outerTube_base_count_moment_bound M r_window p
  refine ⟨C, L₀, hC, ?_⟩
  intro l hl hL E c y
  let S := Λ.supercell l hl
  let n := spectators M l
  let θ := oneHoleSmoothRep (cellPoint S c) (δ / (l : ℝ)) n
  obtain ⟨hθ, hZero⟩ := oneHoleSmoothRep_outerTube hl n c hδ
  let f (x : Phys) :=
    ∫⁻ w, ENNReal.ofReal ((1 + taggedCount (radialCoreBall S y r_window) w.2.2) ^ p *
      ‖columnMult S θ (E.column (cellPoint S x)) w‖ ^ 2) ∂columnMeasure S n
  have hPhysical : (∫⁻ x in closedBall c r, f x) ≤ ENNReal.ofReal C :=
    hBound l hl E c y le_rfl le_rfl (hFits l hl hL) θ hθ hZero
  have hShift := (measurePreserving_add_left (volume : Measure Phys) c).setLIntegral_comp_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding f (ball (0 : Phys) r)
  have hSub : (fun X : Phys => c + X) '' ball (0 : Phys) r ⊆ closedBall c r := by
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.mp hX).le
  calc
    _ = ∫⁻ X in ball (0 : Phys) r, f (c + X) := by
      simp only [f, E.chartColumn_eq, oneHoleSmoothMask_eq_columnMult, θ, n, S]
      rfl
    _ ≤ ∫⁻ x in closedBall c r, f x := by
      rw [hShift]
      exact lintegral_mono_set hSub
    _ ≤ ENNReal.ofReal C := hPhysical

private theorem radial_coefficient_mass_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : Phys → H} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 volume) (i : SphIdx) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ‖angCoeff i f t‖ₑ ^ 2) ≤
      ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  have hFinite := (memLp_two_iff_lintegral hLp.aestronglyMeasurable).mp hLp
  rw [lintegral_polar_radial (hf.eNorm.pow_const 2)]
  apply lintegral_mono_ae
  filter_upwards [ae_memLp_sphereSlice hf hFinite] with t ht
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_enorm_sq_eq ht, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [Finset.sum_singleton, angCoeff] using bessel_sphere {i} ht

/-- A fixed spectator multiplier commutes with the angular projection. The
physical chart norm controls the lifted norm after cancellation of the polar weight. -/
theorem gauged_harmonic_lift_weighted_mass_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : Phys → H} (hf : StronglyMeasurable f)
    (T : H →L[ℂ] H) {r κ : ℝ} (hκ : 0 ≤ κ)
    (hLp : MemLp f 2 ((volume : Measure Phys).restrict (ball 0 r)))
    (k : ℕ) (a : Fin (2 * k + 1)) :
    (∫⁻ X in ball (0 : PartialWaveSpace k) r,
      ‖T ((Real.exp (κ * ‖X‖) * (‖X‖ ^ k)⁻¹) • angCoeff ⟨k, a⟩ f ‖X‖)‖ₑ ^ 2) ≤
      partialWaveArea k * ENNReal.ofReal (Real.exp (κ * r)) ^ 2 *
        ∫⁻ x in ball (0 : Phys) r, ‖T (f x)‖ₑ ^ 2 := by
  let i : SphIdx := ⟨k, a⟩
  let u := (ball (0 : Phys) r).indicator f
  let b (t : ℝ) := angCoeff i (T ∘ u) t
  let A (t : ℝ) := Real.exp (κ * t) • b t
  have hu : StronglyMeasurable u := hf.indicator measurableSet_ball
  have hULp : MemLp u 2 (volume : Measure Phys) :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hLp
  have hTU : StronglyMeasurable (T ∘ u) := T.continuous.comp_stronglyMeasurable hu
  have hb : StronglyMeasurable b := stronglyMeasurable_angCoeff i hTU
  have hA : StronglyMeasurable A :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable.smul hb
  have hFinite := (memLp_two_iff_lintegral hULp.aestronglyMeasurable).mp hULp
  have hRad : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), t < r → T (angCoeff i f t) = b t := by
    filter_upwards [ae_memLp_sphereSlice hu hFinite, ae_restrict_mem measurableSet_Ioi]
      with t ht hPos htr
    have ht0 : 0 < t := hPos
    have hCut (ω : sphere (0 : Phys) 1) : u (t • (ω : Phys)) = f (t • (ω : Phys)) := by
      apply indicator_of_mem
      have hω : ‖(ω : Phys)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ω.2
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le, hω,
        mul_one]
      exact htr
    have hInt : Integrable
        (fun ω : sphere (0 : Phys) 1 => Yk i ω • u (t • (ω : Phys))) sphMeasure :=
      integrable_Yk_smul i (integrable_of_memLp_sphere ht)
    have hCoeff : angCoeff i f t = angCoeff i u t := by
      unfold angCoeff
      exact integral_congr_ae (ae_of_all _ fun ω => congrArg (Yk i ω • ·) (hCut ω).symm)
    rw [hCoeff]
    change T (∫ ω : sphere (0 : Phys) 1, Yk i ω • u (t • (ω : Phys)) ∂sphMeasure) = _
    rw [← T.integral_comp_comm hInt]
    simp only [b, angCoeff, Function.comp_apply, ContinuousLinearMap.map_smul_of_tower]
  have hLift := ae_norm_of_ae (volume : Measure (PartialWaveSpace k)) hRad
  have hExp :
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ‖A t‖ₑ ^ 2) ≤
        ENNReal.ofReal (Real.exp (κ * r)) ^ 2 *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ‖b t‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hPos
    have ht0 : 0 < t := hPos
    by_cases htr : t < r
    · dsimp only [A]
      rw [eNorm_smul, mul_pow, ← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_left_comm]
      gcongr
    · have hb0 : b t = 0 := by
        unfold b angCoeff
        apply integral_eq_zero_of_ae
        filter_upwards with ω
        have hOff : t • (ω : Phys) ∉ ball (0 : Phys) r := by
          have hω : ‖(ω : Phys)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ω.2
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le, hω, mul_one]
          exact htr
        simp [u, indicator_of_notMem hOff]
      simp [A, hb0]
  have hChart : (∫⁻ x, ‖(T ∘ u) x‖ₑ ^ 2) =
      ∫⁻ x in ball (0 : Phys) r, ‖T (f x)‖ₑ ^ 2 := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ ball (0 : Phys) r <;> simp [u, hx]
  calc
    _ = ∫⁻ X in ball (0 : PartialWaveSpace k) r, ‖(‖X‖⁻¹) ^ k • A ‖X‖‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hLift, ae_restrict_mem measurableSet_ball] with X hX hB
      rw [ContinuousLinearMap.map_smul_of_tower, hX (mem_ball_zero_iff.mp hB)]
      simp only [A, smul_smul, inv_pow]
      rw [mul_comm]
    _ ≤ ∫⁻ X : PartialWaveSpace k, ‖(‖X‖⁻¹) ^ k • A ‖X‖‖ₑ ^ 2 :=
      setLIntegral_le_lintegral _ _
    _ = partialWaveArea k *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ‖A t‖ₑ ^ 2 :=
      partialWave_rescaled_lintegral k hA
    _ ≤ partialWaveArea k * (ENNReal.ofReal (Real.exp (κ * r)) ^ 2 *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * ‖b t‖ₑ ^ 2) :=
      mul_le_mul' le_rfl hExp
    _ ≤ _ := by
      rw [mul_assoc, ← hChart]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (radial_coefficient_mass_le hTU (T.comp_memLp' hULp) i))

end ThermalCrystals.Ground
