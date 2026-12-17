import ThermalCrystals.Ground.G1PhysicalShellLiftStatements

/-! # The quantitative T2-to-G1 change of dimension on a product annulus -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal

universe u

namespace ThermalCrystals.Ground

private theorem g1_phys_closedShell_restrict (t : ℝ) :
    (volume : Measure Phys).restrict (g1ClosedShell t) =
      volume.restrict {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t} := by
  apply Measure.restrict_congr_set
  have nonboundary (r : ℝ) : ∀ᵐ x ∂(volume : Measure Phys), ‖x‖ ≠ r := by
    simpa only [mem_sphere, dist_zero_right] using
      (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : Phys) r))
  filter_upwards [nonboundary (t / 2), nonboundary (2 * t)] with x hlo hhi
  change (t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t) ↔ (t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t)
  exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hlo), lt_of_le_of_ne h.2 hhi⟩,
    fun h => ⟨h.1.le, h.2.le⟩⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A fixed bounded spectator map commutes with the lift on every integrable
sphere slice. This reads the spectator mask and weight back out of the lifted row. -/
theorem g1CutoffLift_spectator (k : ℕ) (a : Fin (2 * k + 1)) (κ : ℝ)
    (ξ : ℝ → ℝ) (χ : Phys → ℝ) (T : H →L[ℂ] H) (f : Phys × Phys → H)
    (z : PartialWaveSpace k × Phys)
    (hf : Integrable (fun ω : sphere (0 : Phys) 1 => f (‖z.1‖ • (ω : Phys), z.2)) sphMeasure) :
    g1CutoffLift k a κ ξ χ (fun p => T (f p)) z = T (g1CutoffLift k a κ ξ χ f z) := by
  simp only [g1CutoffLift, ContinuousLinearMap.map_smul_of_tower]
  congr 2
  unfold angCoeff
  rw [← T.integral_comp_comm (integrable_Yk_smul _ hf)]
  simp only [ContinuousLinearMap.map_smul_of_tower]

private def g1UngaugedProjection (k : ℕ) (a : Fin (2 * k + 1)) (f : Phys × Phys → H)
    (z : PartialWaveSpace k × Phys) : H :=
  ‖z.1‖⁻¹ ^ k • angCoeff ⟨k, a⟩ (fun x => f (x, z.2)) ‖z.1‖

omit [CompleteSpace H] in
private theorem stronglyMeasurable_g1UngaugedProjection (k : ℕ) (a : Fin (2 * k + 1))
    {f : Phys × Phys → H} (hf : StronglyMeasurable f) :
    StronglyMeasurable (g1UngaugedProjection k a f) := by
  let S := sphere (0 : Phys) 1
  let A (p : (PartialWaveSpace k × Phys) × S) : H :=
    Yk ⟨k, a⟩ p.2 • f (‖p.1.1‖ • (p.2 : Phys), p.1.2)
  have harg : Measurable (fun p : (PartialWaveSpace k × Phys) × S =>
      (‖p.1.1‖ • (p.2 : Phys), p.1.2)) := by fun_prop
  have hA : StronglyMeasurable A :=
    (((continuous_Yk _).comp continuous_subtype_val).comp continuous_snd).stronglyMeasurable.smul
      (hf.comp_measurable harg)
  exact ((measurable_norm.comp measurable_fst).inv.pow_const k).stronglyMeasurable.smul
    (hA.integral_prod_right' (ν := sphMeasure))

private theorem g1_lintegral_product_projection (k : ℕ) (a : Fin (2 * k + 1))
    {f : Phys × Phys → H} (hf : StronglyMeasurable f) (t : ℝ) (Y : Set Phys) :
    (∫⁻ z in g1ClosedShell t ×ˢ Y, ‖g1UngaugedProjection k a f z‖ₑ ^ 2) ≤
      partialWaveArea k * (∫⁻ z in {x : Phys | t / 2 < ‖x‖ ∧ ‖x‖ < 2 * t} ×ˢ Y, ‖f z‖ₑ ^ 2) := by
  let μ := (volume : Measure (PartialWaveSpace k)).restrict (g1ClosedShell t)
  let ν := (volume : Measure Phys).restrict Y
  let μ₃ := (volume : Measure Phys).restrict (g1ClosedShell t)
  let g := g1UngaugedProjection k a f
  have hg := stronglyMeasurable_g1UngaugedProjection k a hf
  change (∫⁻ z in g1ClosedShell t ×ˢ Y, ‖g z‖ₑ ^ 2) ≤ _
  rw [Measure.volume_eq_prod (PartialWaveSpace k) Phys, ← Measure.prod_restrict]
  rw [Measure.volume_eq_prod Phys Phys, ← Measure.prod_restrict, ← g1_phys_closedShell_restrict]
  change (∫⁻ z, ‖g z‖ₑ ^ 2 ∂μ.prod ν) ≤ partialWaveArea k * (∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ₃.prod ν)
  rw [lintegral_prod_symm _ (hg.eNorm.pow_const 2).aemeasurable,
    lintegral_prod_symm _ (hf.eNorm.pow_const 2).aemeasurable,
    ← lintegral_const_mul' _ _ (partialWaveArea_ne_top k)]
  apply lintegral_mono
  intro y
  exact liftedSource_shell_projection_holds.{u} H k a (fun x => f (x, y))
    (hf.comp_measurable measurable_prodMk_right) (t / 2) (2 * t)

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem g1_integral_sq_from_lintegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F : X → H} (hF : AEStronglyMeasurable F μ) :
    (∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ).toReal = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) (hF.norm.pow 2)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The physical scale factor is `t⁻ᵏ` for normalized norms. In the unnormalized
mass the change of dimension cancels the `r⁻ᵏ` factor exactly. -/
theorem g1_physical_shell_lift_holds : g1_physical_shell_lift_statement.{u} := by
  intro k R Mκ hR hMκ
  let G := Real.exp (Mκ * R)
  let P := (partialWaveArea k).toReal
  refine ⟨G * Real.sqrt P, by positivity, ?_⟩
  intro H _ _ _ a κ hκ ξ χ hξ hχ hξ1 hχ1 Y hY f hf t B α ht htR hB A L hF hFbound
  let g := g1UngaugedProjection k a f
  let m (z : PartialWaveSpace k × Phys) := -(ξ ‖z.1‖ * Real.exp (κ * ‖z.1‖)) * χ z.2
  let u := g1CutoffLift k a κ ξ χ f
  have hg := stronglyMeasurable_g1UngaugedProjection k a hf
  have hm : Measurable m := by
    exact (((hξ.comp (measurable_norm.comp measurable_fst)).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.comp measurable_fst)))).neg).mul
      (hχ.comp measurable_snd)
  have hu : StronglyMeasurable u := hm.stronglyMeasurable.smul hg
  have hGL : ∀ᵐ z ∂(volume.restrict L), ‖u z‖ₑ ^ 2 ≤ ENNReal.ofReal (G ^ 2) * ‖g z‖ₑ ^ 2 := by
    have hL : MeasurableSet L := (measurableSet_Icc.preimage measurable_norm).prod hY
    filter_upwards [ae_restrict_mem hL] with z hz
    have hzR : ‖z.1‖ ≤ R := (show ‖z.1‖ ≤ 2 * t from hz.1.2).trans (by linarith)
    have hExp : Real.exp (κ * ‖z.1‖) ≤ G := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_right ((le_abs_self κ).trans hκ) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hzR hMκ)
    have hAbs : |m z| ≤ G := by
      simp only [m, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (by positivity) (hχ1 _)).trans <|
        (mul_le_of_le_one_left (Real.exp_nonneg _) (hξ1 _)).trans hExp
    have hn : ‖m z‖ₑ ^ 2 ≤ ENNReal.ofReal (G ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hAbs) 2)
    change ‖m z • g z‖ₑ ^ 2 ≤ _
    rw [eNorm_smul, mul_pow]
    gcongr
  have hmass : (∫⁻ z in L, ‖u z‖ₑ ^ 2) ≤
      ENNReal.ofReal (G ^ 2) * (partialWaveArea k * (∫⁻ z in A, ‖f z‖ₑ ^ 2)) := by
    calc
      _ ≤ ∫⁻ z in L, ENNReal.ofReal (G ^ 2) * ‖g z‖ₑ ^ 2 := lintegral_mono_ae hGL
      _ = ENNReal.ofReal (G ^ 2) * (∫⁻ z in L, ‖g z‖ₑ ^ 2) :=
        lintegral_const_mul _ (hg.eNorm.pow_const 2)
      _ ≤ _ := by
        gcongr
        exact g1_lintegral_product_projection k a hf t Y
  have hE : (∫⁻ z in A, ‖f z‖ₑ ^ 2) < ∞ := (memLp_two_iff_lintegral hf.aestronglyMeasurable).mp hF
  have hFin : ENNReal.ofReal (G ^ 2) * (partialWaveArea k * (∫⁻ z in A, ‖f z‖ₑ ^ 2)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (partialWaveArea_ne_top k).lt_top hE)
  have hU : MemLp u 2 (volume.restrict L) :=
    (memLp_two_iff_lintegral hu.aestronglyMeasurable).mpr (hmass.trans_lt hFin)
  have hNorm := ENNReal.toReal_mono hFin.ne hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg G),
    g1_integral_sq_from_lintegral hU.aestronglyMeasurable,
    g1_integral_sq_from_lintegral hF.aestronglyMeasurable] at hNorm
  have hS : t ^ (-(2 * (k : ℝ) + 3)) = (t ^ (-(k : ℝ))) ^ 2 * t ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  have hRate : t ^ (-(k : ℝ)) * t ^ ((k : ℝ) + α) = t ^ α := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  refine ⟨hU, ?_⟩
  calc
    t ^ (-(2 * (k : ℝ) + 3)) * (∫ z in L, ‖u z‖ ^ 2) ≤
        t ^ (-(2 * (k : ℝ) + 3)) * (G ^ 2 * (P * ∫ z in A, ‖f z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hNorm (Real.rpow_nonneg ht.le _)
    _ = ((G * Real.sqrt P) * t ^ (-(k : ℝ))) ^ 2 *
        (t ^ (-(3 : ℝ)) * ∫ z in A, ‖f z‖ ^ 2) := by
      rw [hS, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      ring
    _ ≤ ((G * Real.sqrt P) * t ^ (-(k : ℝ))) ^ 2 * (B * t ^ ((k : ℝ) + α)) ^ 2 :=
      mul_le_mul_of_nonneg_left hFbound (sq_nonneg _)
    _ = (G * Real.sqrt P * B * t ^ α) ^ 2 := by
      rw [← mul_pow, ← hRate]
      congr 1
      ring

end ThermalCrystals.Ground
