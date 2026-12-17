import ThermalCrystals.FixedTargetCoolingMass

/-! Mass and energy estimates selecting a negative Γ window. All density
tests use the integrated continuum Bloch diagonal with its physical volume. -/

noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal
namespace ThermalCrystals.FixedTargetCooling

/-- Integrability persists on each spatial set used to test the joint density. -/
theorem integrable_fibre_set {L : Lattice} {v d : Cell → ℝ} {β : ℝ}
    (B : BlochFDRep L β 0 v d) (A : Set Cell) :
    Integrable (fun z : (Fin 3 → ℝ) × Cell => fibreDensity β 0 (B.E z.1) z.2)
      ((volume.restrict BZ).prod (μcell.restrict A)) := by
  have h := B.integrable.integrableOn (s := (univ : Set (Fin 3 → ℝ)) ×ˢ A)
  simpa only [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] using h

/-- Normalization of a continuum spatial test on this specified density. -/
theorem integrated_fibre_set {L : Lattice} {v d : Cell → ℝ} {β : ℝ}
    (B : BlochFDRep L β 0 v d) (A : Set Cell) :
    (∫ k in BZ, ∫ x in A, fibreDensity β 0 (B.E k) x ∂μcell) = L.vol * ∫ x in A, d x ∂μcell := by
  have h := integrable_fibre_set B A
  rw [← integral_prod _ h,integral_prod_symm _ h,← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae (B.density.mono fun _ h => h.symm))

/-- At most the target ceiling times the Markov bound is lost above R, for
the entire reciprocal-zone average. The Γ orbital is normalized in cell Haar
measure and L.vol converts the target to that normalization. -/
theorem spatial_mass_above {L : Lattice} {v g d : Cell → ℝ} {β R M : ℝ}
    (B : BlochFDRep L β 0 v d) (hg : MemLp g 2 μcell) (hn : ∫ x, g x^2 ∂μcell = 1)
    (hd : Integrable d μcell) (hdM : ∀ᵐ x ∂μcell, d x ≤ M) (hM : 0 ≤ M) (hR : 0 < R) :
    (∫ k in BZ, ∫ x in {x | R < g x}, fibreDensity β 0 (B.E k) x ∂μcell) ≤ L.vol*M/R^2 := by
  let A := {x | R < g x}
  have meas : NullMeasurableSet A μcell := nullMeasurableSet_lt aemeasurable_const hg.aemeasurable
  have mA : μcell.real A * R^2 ≤ 1 := calc
    _ = ∫ _ in A, R^2 ∂μcell := by simp
    _ ≤ ∫ x in A, g x^2 ∂μcell := by
      apply integral_mono_ae (integrable_const _) hg.integrable_sq.integrableOn
      filter_upwards [ae_restrict_mem₀ meas] with x hx
      exact pow_le_pow_left₀ hR.le (le_of_lt hx) 2
    _ ≤ ∫ x, g x^2 ∂μcell := setIntegral_le_integral hg.integrable_sq (.of_forall fun _ => sq_nonneg _)
    _ = 1 := hn
  have dA := integral_mono_ae (μ := μcell.restrict A) hd.integrableOn (integrable_const M)
    (ae_restrict_of_ae hdM)
  rw [setIntegral_const,smul_eq_mul] at dA
  rw [integrated_fibre_set B,le_div_iff₀ (sq_pos_of_pos hR)]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dA (vol_pos L).le) (sq_nonneg R)
  have h' := mul_le_mul_of_nonneg_left mA (mul_nonneg (vol_pos L).le hM)
  change L.vol*(∫ x in A, d x ∂μcell)*R^2 ≤ _
  linarith only [h,h']

/-- On one strip with at least N/2 of the particles, removing the spatial
ground tail still leaves a lower bound on the mixed k,x mass. -/
theorem retained_joint_mass {L : Lattice} {v g d : Cell → ℝ} {β s R M N : ℝ}
    (B : BlochFDRep L β 0 v d) (hs : 0 ≤ s) (hg : MemLp g 2 μcell)
    (hn : ∫ x, g x^2 ∂μcell = 1) (hd : Integrable d μcell)
    (hdM : ∀ᵐ x ∂μcell, d x ≤ M) (hM : 0 ≤ M) (hR : 0 < R)
    (keep : N/2 ≤ ∫ k in interiorStrip s, ∫ x, fibreDensity β 0 (B.E k) x ∂μcell) :
    N/2-L.vol*M/R^2 ≤
      ∫ k in interiorStrip s, ∫ x in {x | g x ≤ R}, fibreDensity β 0 (B.E k) x ∂μcell := by
  let low := {x | g x ≤ R}
  let high := {x | R < g x}
  let D k := fibreDensity β 0 (B.E k)
  let strip := interiorStrip s
  have sub : strip ⊆ BZ := interiorStrip_subset_zone hs
  have lo := (integrable_fibre_set B low).integral_prod_left
  have hi := (integrable_fibre_set B high).integral_prod_left
  have split : ∀ᵐ k ∂volume.restrict strip,
      (∫ x in low, D k x ∂μcell) + (∫ x in high, D k x ∂μcell) = ∫ x, D k x ∂μcell := by
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) B.integrable.prod_right_ae] with k hk
    have hset : lowᶜ = high := by ext x; simp [low,high]
    have h := integral_add_compl₀ (s := low) (nullMeasurableSet_le hg.aemeasurable aemeasurable_const) hk
    change (∫ x in low, D k x ∂μcell) + (∫ x in lowᶜ, D k x ∂μcell) = _ at h
    simpa only [hset] using h
  have sum := integral_congr_ae split
  change (∫ k in strip, (∫ x in low, D k x ∂μcell) + (∫ x in high, D k x ∂μcell)) = _ at sum
  rw [integral_add (lo.mono_measure (Measure.restrict_mono sub le_rfl))
    (hi.mono_measure (Measure.restrict_mono sub le_rfl))] at sum
  have loss := spatial_mass_above B hg hn hd hdM hM hR
  have highBound := (setIntegral_mono_set hi (.of_forall fun k =>
    integral_nonneg fun x => tsum_nonneg fun _ => mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)) (.of_forall fun _ h => sub h)).trans loss
  change (∫ k in strip, ∫ x in high, D k x ∂μcell) ≤ _ at highBound
  change N/2 ≤ ∫ k in strip, ∫ x, D k x ∂μcell at keep
  change _ ≤ ∫ k in strip, ∫ x in low, D k x ∂μcell
  linarith

/-- Testing a restricted spatial set gives the sum of the same band occupations. -/
theorem fibre_set_sum {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (E : Eigenbasis L v κ)
    {β : ℝ} (hs : ∀ x, Summable (fun i => fd β 0 (E.ε i) * ‖E.φ i x‖^2))
    (hi : Integrable (fibreDensity β 0 E) μcell) (A : Set Cell) :
    HasSum (fun i => fd β 0 (E.ε i) * (∫ x in A, ‖E.φ i x‖^2 ∂μcell))
      (∫ x in A, fibreDensity β 0 E x ∂μcell) := by
  let f i x := fd β 0 (E.ε i) * ‖E.φ i x‖^2
  have meas i : AEStronglyMeasurable (f i) (μcell.restrict A) :=
    (((E.memL2 i).integrable_norm_pow (by decide : 2 ≠ 0)).const_mul _).integrableOn.aestronglyMeasurable
  have pos i x : 0 ≤ f i x := mul_nonneg (fd_pos _ _ _).le (sq_nonneg _)
  have h := hasSum_integral_of_dominated_convergence f meas
    (fun i => Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (pos i x)])
    (.of_forall hs) hi.integrableOn (.of_forall fun x => (hs x).hasSum)
  convert h using 1
  · funext i
    simp only [f, integral_const_mul]
  · rfl

end ThermalCrystals.FixedTargetCooling
