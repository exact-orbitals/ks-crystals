import ThermalCrystals.Ground.TwoHoleRadialMean

/-! # Integration of moving physical Green poles against a two-tag column -/

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary
open private radial_integrable green_mean_plus green_mean_minus pole_correction_mean from ThermalCrystals.Ground.TwoHoleRadialMean
open private greenProjection_openQuotient from ThermalCrystals.GreenLocalRepresentative
open private exterior_shift from ThermalCrystals.Ground.TwoHoleEwaldShift

/-- The finite probability weight of a two-hole vector retains both spins and every level.
Its total mass is the squared norm of the vector. -/
def twoHoleColumnMeasure {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) : Measure (ColumnIndex' n) :=
  (columnMeasure' S n).withDensity (fun p => ENNReal.ofReal (‖v p‖^2))

theorem twoHoleColumnMeasure_univ {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) :
    twoHoleColumnMeasure v univ = ENNReal.ofReal (‖v‖^2) := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hm := norm_sq_toLp (Lp.memLp v)
  rw [Lp.toLp_coeFn] at hm
  rw [twoHoleColumnMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => sq_nonneg _), ← hm]

instance {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) : IsFiniteMeasure (twoHoleColumnMeasure v) :=
  ⟨(twoHoleColumnMeasure_univ v).trans_lt ENNReal.ofReal_lt_top⟩

theorem integrable_twoHoleColumnMeasure_iff {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) (F : ColumnIndex' n → ℝ) :
    Integrable F (twoHoleColumnMeasure v) ↔ Integrable (fun p => F p*‖v p‖^2) (columnMeasure' S n) := by
  rw [twoHoleColumnMeasure, integrable_withDensity_iff
    (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem integral_twoHoleColumnMeasure {S : Lattice} {n : ℕ} (v : ColumnSpace' S n) (F : ColumnIndex' n → ℝ) :
    (∫ p, F p ∂twoHoleColumnMeasure v) = ∫ p, F p*‖v p‖^2 ∂columnMeasure' S n := by
  rw [twoHoleColumnMeasure, integral_withDensity_eq_integral_toReal_smul
    (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

theorem TwoHoleFormDomain.ae_column_exterior {S : Lattice} {n : ℕ} {c R : Cell} {δ : ℝ} {v : ColumnSpace' S n}
    (hv : TwoHoleFormDomain c R δ v) : ∀ᵐ p ∂twoHoleColumnMeasure v, p ∈ twoHoleSupport c R δ n := by
  apply (ae_withDensity_iff (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal)).mpr
  filter_upwards [hv.exterior] with p hp hn
  by_contra hm
  exact hn (by simp [hp hm])

private theorem continuous_smear {S : Lattice} {G : Cell → ℝ} (iG : Integrable G μcell)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) : Continuous (smearPotential S G ρ) :=
  greenPhysicalConvolution_continuous S iG (greenPeriodize_continuous S hρ.smooth hρ.hasCompactSupport')

private theorem integrable_radial_moving_green {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {S : Lattice} {G : Cell → ℝ} (g : GreenLocalRepresentative S G) (hG : IsPeriodicGreen S G)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) {θ : X → Cell} (hθ : Measurable θ) :
    Integrable (fun p : X × Phys => g.value (θ p.1-greenProjection S p.2)) (μ.prod (twoHoleRadialLaw ρ)) := by
  let : IsProbabilityMeasure (twoHoleRadialLaw ρ) := twoHoleRadialLaw_probability hρ
  have iG := hG.1.congr g.ae_eq.symm
  let K := smearPotential S (fun z => |g.value z|) ρ
  have hc : Continuous K := continuous_smear iG.abs hρ
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.continuousOn
  have hm : Measurable g.value := measurable_of_continuousOn_compl_singleton 0 g.continuous
  have hm' := hm.comp ((hθ.comp measurable_fst).sub ((greenProjection_openQuotient S).continuous.measurable.comp measurable_snd))
  apply (integrable_prod_iff hm'.stronglyMeasurable.aestronglyMeasurable).2
  refine ⟨ae_of_all _ fun a => (green_mean_minus g hG hρ (θ a)).1, ?_⟩
  have eq (a : X) : (∫ t, ‖g.value (θ a-greenProjection S t)‖ ∂twoHoleRadialLaw ρ) = K (θ a) := by
    rw [integral_twoHoleRadialLaw hρ]
    exact (smearPotential_eq_phys_integral (S := S) iG.abs hρ (θ a)).2.symm
  change Integrable (fun a : X => ∫ t, ‖g.value (θ a-greenProjection S t)‖ ∂twoHoleRadialLaw ρ) μ
  simp only [eq]
  apply Integrable.of_bound (hc.measurable.comp hθ).aestronglyMeasurable C
  filter_upwards with a
  change |K (θ a)| ≤ C
  rw [abs_of_nonneg (eq a ▸ integral_nonneg fun _ => norm_nonneg _)]
  exact hC (mem_image_of_mem _ (mem_univ (θ a)))

private theorem integrable_fixed_exterior_green {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {Λ : Lattice} (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G)
    (hG : IsPeriodicGreen (Λ.supercell l hl) G) {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ)
    {θ : X → Cell} (hθ : Measurable θ) (hclear : ∀ᵐ a ∂μ, TorusDistGe (Λ.supercell l hl) r (θ a)) :
    Integrable (fun a => g.value (θ a)) μ := by
  let S := Λ.supercell l hl
  let K (z : Cell) := smearPotential S G ρ z - pointShortMass ρ/S.vol
  have hc : Continuous K := (continuous_smear hG.1 hρ).sub continuous_const
  obtain ⟨C,hC⟩ := isCompact_univ.bddAbove_image hc.norm.continuousOn
  have iK := Integrable.of_bound (μ := μ) (hc.measurable.comp hθ).aestronglyMeasurable C
    (ae_of_all _ fun a => hC (mem_image_of_mem _ (mem_univ (θ a))))
  apply iK.congr
  filter_upwards [hclear] with a ha
  dsimp only [Function.comp_apply,K]
  linarith only [exterior_shift l hl hG g hρ ha]

/-- Moving one tag against an arbitrary finite spectator distribution is absolutely
integrable jointly. No independence of electrons is used. The analogous fixed energy is
integrable whenever the distribution is supported off its electron poles. -/
private theorem integrable_moving_tag {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {n : ℕ}
    {G : Cell → ℝ} (g : GreenLocalRepresentative (Λ.supercell l hl) G) (hG : IsPeriodicGreen (Λ.supercell l hl) G)
    {r : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear r ρ) (z : Cell) {Q : X → SectorConfig n} (hQ : Measurable Q)
    (hc : ∀ᵐ a ∂μ, ∀ i, TorusDistGe (Λ.supercell l hl) r (((Q a) i).1-z)) :
    let S := Λ.supercell l hl
    let W (a : X) := twoHoleTaggedPotential M l hl g.value (Q a)
    Integrable (fun p : X × Phys => W p.1 (z+greenProjection S p.2)) (μ.prod (twoHoleRadialLaw ρ)) ∧
    Integrable (fun a : X => W a z) μ := by
  let S := Λ.supercell l hl
  let ν := twoHoleRadialLaw ρ
  let : IsProbabilityMeasure ν := twoHoleRadialLaw_probability hρ
  let := M.fintypeSite
  let θ (i : Fin n) (a : X) := ((Q a) i).1-z
  have hm (i : Fin n) : Measurable (θ i) := (measurable_fst.comp ((measurable_pi_apply i).comp hQ)).sub_const _
  have ie (i : Fin n) : Integrable (fun p : X × Phys => g.value (((Q p.1) i).1-(z+greenProjection S p.2))) (μ.prod ν) := by
    apply (integrable_radial_moving_green μ g hG hρ (hm i)).congr
    filter_upwards with p
    dsimp only [θ]
    congr 1
    abel
  have inu (j : Fin 3 → Fin l) (t : M.Site) : Integrable (fun p : X × Phys => M.charge t *
      g.value ((z+greenProjection S p.2)-nucleusCell M l hl j t)) (μ.prod ν) := by
    have ig := ((green_mean_plus g hG hρ (z-nucleusCell M l hl j t)).1.const_mul (M.charge t)).comp_snd μ
    apply ig.congr
    filter_upwards with p
    change M.charge t*g.value ((z-nucleusCell M l hl j t)+greenProjection S p.2) = _
    congr 2
    abel
  have iw := integrable_finsetSum Finset.univ (fun i _ => ie i)
  have ij := integrable_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun t _ => inu j t))
  have iF (i : Fin n) := integrable_fixed_exterior_green μ l hl g hG hρ (hm i) (hc.mono fun a ha => ha i)
  exact ⟨iw.sub ij,(integrable_finsetSum Finset.univ (fun i _ => iF i)).sub (integrable_const _)⟩

end ThermalCrystals.Ground
