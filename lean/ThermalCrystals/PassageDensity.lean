import ThermalCrystals.Passage
import ThermalCrystals.BlochZoneTests
import ThermalCrystals.MeasurableEigen
import ThermalCrystals.OperatorLayerDensity
import ThermalCrystals.Uniqueness.ZoneDensity

/-!
# Identification of the density on a diagonal sequence of Γ-centred grids

The matrices used for testing
have precisely the orbitals and FD occupations of the given weak eigenbases. A separate
analytic argument must supply the limiting spectral family and control of its FD operators.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section

namespace ThermalCrystals.Passage

/-- The FD matrix in the *specified* weak eigenbasis, for summable occupations. -/
def fdMatrix {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ} (β μ : ℝ)
    (E : Eigenbasis L v κ) (hs : Summable fun i => fd β μ (E.ε i)) : DensityMatrix where
  φ := E.φ
  n i := fd β μ (E.ε i)
  memL2 := E.memL2
  orthonormal := E.orthonormal
  occ_nonneg _ := (fd_pos _ _ _).le
  occ_le_two _ := (fd_lt_two _ _ _).le
  trace_summable := hs

theorem fdMatrix_density {L : Lattice} {v : Cell → ℝ} {κ : Fin 3 → ℝ}
    {β μ : ℝ} {E : Eigenbasis L v κ} (hs : Summable fun i => fd β μ (E.ε i))
    (θ : Cell) : (fdMatrix β μ E hs).density θ = fibreDensity β μ E θ :=
  DensityMatrix.density_eq_tsum _ _

/-- Multiplication by the indicator of a measurable set tests its exact density mass. -/
private theorem tested_indicator (γ : DensityMatrix) {s : Set Cell} (hs : MeasurableSet s) :
    (∫ x, (indicatorConstLp ∞ hs (measure_ne_top μcell s) (1 : ℂ)) x *
      (γ.density x : ℂ) ∂μcell) = ((∫ x in s, γ.density x ∂μcell : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hs := hs) (hμs := measure_ne_top μcell s)
    (c := (1 : ℂ))] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

/-- The cell set-mass error is bounded by the actual trace distance, with
constant one independent of the set, fibre, lattice and mesh. -/
theorem setMass_sub_le_traceDistance (γ η : DensityMatrix) {s : Set Cell} (hs : MeasurableSet s) :
    |(∫ θ in s, γ.density θ ∂μcell) - ∫ θ in s, η.density θ ∂μcell| ≤ γ.traceDistance η := by
  let f := indicatorConstLp ∞ hs (measure_ne_top μcell s) (1 : ℂ)
  have hf : ‖f‖ ≤ 1 := by
    simpa [f] using (norm_indicatorConstLp_le (p := ∞) (hs := hs)
      (hμs := measure_ne_top μcell s) (c := (1 : ℂ)))
  have h := γ.density_test_difference_le η f
  dsimp only [f] at h
  rw [tested_indicator γ hs, tested_indicator η hs, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hf (γ.traceDistance_nonneg η)).trans_eq (mul_one _))

/-- Each actual grid fibre is integrable. Positivity and the exact grid equality
dominate it by the prescribed integrable density times the reciprocal node weight. -/
theorem grid_fibre_integrable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (hρ : Integrable ρ μcell) (hG : 0 < G)
    (j : Fin 3 → Fin G) : Integrable (fibreDensity β μ (R.E (gridPoint G j))) μcell := by
  let E := R.E (gridPoint G j)
  let f (i : ℕ) (θ : Cell) : ℝ := fd β μ (E.ε i) * ‖E.φ i θ‖ ^ 2
  have hm : AEStronglyMeasurable (fibreDensity β μ E) μcell := by
    have hf (i : ℕ) : AEStronglyMeasurable (f i) μcell :=
      ((E.memL2 i).aestronglyMeasurable.norm.pow 2).const_mul _
    have h : AEMeasurable (fun θ => ∑' i, ENNReal.ofReal (f i θ)) μcell :=
      AEMeasurable.tsum fun i => (hf i).aemeasurable.ennreal_ofReal
    have he (θ : Cell) : (∑' i, ENNReal.ofReal (f i θ)).toReal = ∑' i, f i θ := by
      rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
      exact tsum_congr fun i => ENNReal.toReal_ofReal
        (mul_nonneg (fd_pos β μ (E.ε i)).le (sq_nonneg ‖E.φ i θ‖))
    exact h.ennreal_toReal.aestronglyMeasurable.congr (Eventually.of_forall he)
  have hw : 0 < (G : ℝ) ^ 3 := by positivity
  apply (hρ.const_mul ((G : ℝ) ^ 3 * L.vol)).mono' hm
  filter_upwards [R.density] with x hx
  change ‖fibreDensity β μ E x‖ ≤ ((G : ℝ) ^ 3 * L.vol) * ρ x
  rw [Real.norm_of_nonneg (Uniqueness.fibre_density_nonneg E β μ x), mul_assoc, hx,
    ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  exact Finset.single_le_sum
    (f := fun k : Fin 3 → Fin G => fibreDensity β μ (R.E (gridPoint G k)) x)
    (fun k _ => Uniqueness.fibre_density_nonneg (R.E (gridPoint G k)) β μ x) (Finset.mem_univ j)

/-- Thus the grid matrices used below exist under just the canonical grid assumptions. -/
theorem grid_fd_summable {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (hρ : Integrable ρ μcell) (hG : 0 < G)
    (j : Fin 3 → Fin G) : Summable fun i => fd β μ ((R.E (gridPoint G j)).ε i) :=
  (Uniqueness.fibre_density_hasSum_mass _ β μ (R.summable j) (grid_fibre_integrable R hρ hG j)).summable

/-- The exact set test of the discrete inverse with both physical and grid normalizations. -/
theorem grid_setMass {L : Lattice} {β μ : ℝ} {v ρ : Cell → ℝ} {G : ℕ}
    (R : GridFDRep L β μ v ρ G) (hρ : Integrable ρ μcell) (hG : 0 < G) (s : Set Cell) :
    ((G : ℝ) ^ 3)⁻¹ * (∑ j : Fin 3 → Fin G,
      ∫ θ in s, fibreDensity β μ (R.E (gridPoint G j)) θ ∂μcell) =
        L.vol * ∫ θ in s, ρ θ ∂μcell := by
  rw [← integral_finsetSum Finset.univ (fun j _ => (grid_fibre_integrable R hρ hG j).restrict),
    ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae (R.density.mono fun _ h => h.symm))

/-- Essential-uniform convergence of the *same* smooth densities controls every set mass. -/
theorem smoothApprox_setMass_tendsto {L : Lattice} {p : ℝ} {ρ : Cell → ℝ}
    (A : SmoothApprox L p ρ) (s : Set Cell) :
    Tendsto (fun j => ∫ θ in s, A.ρs j θ ∂μcell) atTop (𝓝 (∫ θ in s, ρ θ ∂μcell)) := by
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun j => (A.lap_j j).1.restrict) ?_
  refine tendsto_const_nhds.squeeze A.unif (fun _ => zero_le) (fun j => ?_)
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (eLpNorm_le_eLpNorm_of_exponent_le le_top : eLpNorm (A.ρs j - ρ) 1 μcell ≤ _)

/-- For a cofinal sequence of actual grid inverses, uniform FD trace distance at grid
nodes plus continuity of the limiting indicator tests implies the exact Bloch density.
The representative supplied by `MeasurableEigen` preserves each eigenvalue and orbital class
of the chosen limiting family. Both the approximation index and the mesh may follow
the subsequence chosen in weak residual extraction. -/
theorem blochFDRep_of_grid_traceDistance {L : Lattice} {β μ p : ℝ}
    {ρ v : Cell → ℝ} (A : SmoothApprox L p ρ)
    {a G : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hG : ∀ n, 0 < G n)
    (hmesh : Tendsto G atTop atTop) {vs : ℕ → Cell → ℝ}
    (R : ∀ n, GridFDRep L β μ (vs n) (A.ρs (a n)) (G n))
    (E : ∀ κ : Fin 3 → ℝ, Eigenbasis L v κ)
    (hs : ∀ κ ∈ BZ, Summable fun i => fd β μ ((E κ).ε i))
    (hcont : ∀ s : Set Cell, MeasurableSet s →
      UniformContinuousOn (fun κ => ∫ θ in s, fibreDensity β μ (E κ) θ ∂μcell) BZ)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (htrace : ∀ n (j : Fin 3 → Fin (G n)),
      (fdMatrix β μ ((R n).E (gridPoint (G n) j))
        (grid_fd_summable (R n) (A.lap_j (a n)).1 (hG n) j)).traceDistance
        (fdMatrix β μ (E (gridPoint (G n) j))
          (hs _ (gridPoint_mem_BZ (hG n) j))) ≤ δ n) :
    ∃ B : BlochFDRep L β μ v ρ, ∀ κ ∈ BZ, ∀ i,
      (B.E κ).ε i = (E κ).ε i ∧ (B.E κ).φ i =ᵐ[μcell] (E κ).φ i := by
  let mass (s : Set Cell) (κ : Fin 3 → ℝ) := ∫ θ in s, fibreDensity β μ (E κ) θ ∂μcell
  have hm (s : Set Cell) (h : MeasurableSet s) : Measurable (fun κ : BZ => mass s κ) :=
    (continuousOn_iff_continuous_domRestrict.mp (hcont s h).continuousOn).measurable
  obtain ⟨C,hC⟩ := bounded_zone_tests (hcont Set.univ MeasurableSet.univ)
  have hb (κ : Fin 3 → ℝ) (hκ : κ ∈ BZ) : (∑' i, fd β μ ((E κ).ε i)) ≤ C := by
    rw [← (MeasurableEigen.fibreDensity_integrable_of_summable (E κ) β μ (hs κ hκ)).2.2]
    simpa using hC κ hκ
  obtain ⟨F, hFE, hsum, _, hi⟩ :=
    MeasurableEigen.exists_bloch_family_of_setObservables E β μ hs hm hb
  refine ⟨⟨F, hsum, hi, ?_⟩, hFE⟩
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (A.lap.1.const_mul _) hi.integral_prod_right
  intro s hsmeas _
  let gridMass (n : ℕ) (κ : Fin 3 → ℝ) := ∫ θ in s, fibreDensity β μ ((R n).E κ) θ ∂μcell
  have herr : Tendsto (fun n => ((G n : ℝ) ^ 3)⁻¹ * (∑ j, gridMass n (gridPoint (G n) j)) -
      ((G n : ℝ) ^ 3)⁻¹ * (∑ j, mass s (gridPoint (G n) j))) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hδ
    intro n
    rw [Real.norm_eq_abs]
    apply grid_avg_sub_grid_avg_le (hG n)
    intro j
    have ht := setMass_sub_le_traceDistance _ _ hsmeas |>.trans (htrace n j)
    simpa only [fdMatrix_density, gridMass, mass] using ht
  have hlim := herr.add ((tendsto_zone_grid_tests (hcont s hsmeas)).comp hmesh)
  have hgrid : Tendsto (fun n => L.vol * ∫ θ in s, A.ρs (a n) θ ∂μcell) atTop
      (𝓝 (∫ κ in BZ, mass s κ)) := by
    simpa only [Function.comp_def, mass, sub_add_cancel, zero_add, gridMass,
      grid_setMass (R _) (A.lap_j _).1 (hG _) s] using hlim
  have htarget := ((smoothApprox_setMass_tendsto A s).comp ha).const_mul L.vol
  have heq : L.vol * (∫ θ in s, ρ θ ∂μcell) = ∫ κ in BZ, mass s κ :=
    tendsto_nhds_unique htarget hgrid
  rw [integral_const_mul, heq]
  have hswap : Integrable (fun z : (Fin 3 → ℝ) × Cell => fibreDensity β μ (F z.1) z.2)
      ((volume.restrict BZ).prod (μcell.restrict s)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  calc
    ∫ κ in BZ, mass s κ = ∫ κ in BZ, ∫ θ in s, fibreDensity β μ (F κ) θ ∂μcell := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_BZ] with κ hκ
      have hsF : Summable fun i => fd β μ ((F κ).ε i) := by
        simpa only [fun i => (hFE κ hκ i).1] using hs κ hκ
      exact MeasurableEigen.setIntegral_basis_independent (E κ) (F κ) β μ (hs κ hκ) hsF s
    _ = _ := integral_integral_swap hswap

end ThermalCrystals.Passage
