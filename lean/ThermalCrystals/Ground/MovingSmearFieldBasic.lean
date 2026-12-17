import ThermalCrystals.Ground.MinimumField
import ThermalCrystals.Ground.SmearEnergyField
import ThermalCrystals.Ground.TransportChart
import ThermalCrystals.Ground.MovingSmearBound

/-!
# Moving-smear Piola comparison: the trial field on the torus

Assembly of the moving-smear comparison, first part. For a configuration
`q : Fin n → Cell × Fin 2` on the supercell torus, a flow `φ` supported in a chart ball about `c`
and a time `t`:

* `trialFieldChart`: the Euclidean field `Piola_{φ_t} E + 4π p` on `Phys`, where `E` is the
  periodic lift of the library field of the electrons and `p` the correction field of the chart
  representatives of the electrons;
* `trialField`: the same field read on the torus through the chart centred at `c`;
* `ballCount_le_taggedCount` (D9): Euclidean chart counts are at most torus counts;
* `trialField_memLp`: the trial field is square integrable on the torus.

Supporting facts used by the later files: support and continuity of the correction field without
a bound on the distortion (`smearCorrection_eq_zero`, `smearCorrection_continuous`), continuity
of the projection and of the lifted field, integrability of continuous functions on a chart
region, and the transfer of torus integrals to the chart region (`integral_comp_chartPoint`).
-/

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open PhysicalBoundary

namespace Transport

section MovingSmearField

variable {n : ℕ}

/-! ## The trial field -/

/-- The trial field in the Euclidean chart centred at `c`: the Piola push of the periodic lift
of the library field of the electrons, plus `4π` times the correction field of the chart
representatives of the electrons. -/
def trialFieldChart (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (v : Phys → Phys)
    (φ : ℝ → Phys → Phys) (t : ℝ) (q : Fin n → Cell × Fin 2) (y : Phys) : Phys :=
  piolaPush φ t (S.lift (neutralField S G η (electronCharges q))) y +
    (4 * Real.pi) • smearCorrection η.profile v φ t (fun i => chartPoint S c (q i).1) y

/-- The trial field on the torus for the configuration transported by `φ_t`: the Piola push of
the periodic field plus `4π` times the correction, read in the chart centred at `c`. -/
def trialField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (v : Phys → Phys)
    (φ : ℝ → Phys → Phys) (t : ℝ) (q : Fin n → Cell × Fin 2) (θ : Cell) : Phys :=
  piolaPush φ t (S.lift (neutralField S G η (electronCharges q))) (chartPoint S c θ) +
    (4 * Real.pi) • smearCorrection η.profile v φ t (fun i => chartPoint S c (q i).1)
      (chartPoint S c θ)

/-- On the chart region the periodic lift of the trial field is the chart field. -/
theorem lift_trialField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys)
    (v : Phys → Phys) (φ : ℝ → Phys → Phys) (t : ℝ) (q : Fin n → Cell × Fin 2) {x : Phys}
    (hx : x ∈ hardyChartRegion S (centredChart S c)) :
    S.lift (trialField S G η c v φ t q) x = trialFieldChart S G η c v φ t q x := by
  change trialFieldChart S G η c v φ t q (chartPoint S c (cellPoint S x)) = _
  rw [chartPoint_cellPoint_of_mem S c hx]

/-! ## D9: chart counts and torus counts -/

/-- **(D9) Chart counts are at most torus counts.** An electron whose chart representative lies
in the closed ball of radius `r` about `x` lies in the projection of that ball. No injectivity
radius is needed. -/
theorem ballCount_le_taggedCount (S : Lattice) (c x : Phys) (r : ℝ) (n : ℕ)
    (q : Fin n → Cell × Fin 2) :
    ballCount (fun i => chartPoint S c (q i).1) x r ≤ taggedCount (radialCoreBall S x r) q := by
  classical
  have he : taggedCount (radialCoreBall S x r) q =
      ∑ i, (radialCoreBall S x r).indicator (fun _ => (1 : ℝ)) (q i).1 := by
    simp [taggedCount, regionTagCount, Set.indicator, Finset.sum_boole]
  rw [he, ballCount]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : chartPoint S c (q i).1 ∈ closedBall x r
  · have hmem : (q i).1 ∈ radialCoreBall S x r := ⟨_, hi, cellPoint_chartPoint S c (q i).1⟩
    rw [indicator_of_mem hi, indicator_of_mem hmem]
  · rw [indicator_of_notMem hi]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-! ## The correction field without a bound on the distortion -/

section Correction

variable {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R V a : ℝ}
  {η : Phys → ℝ}

/-- The correction field vanishes at distance at least `R + a` from the centre of the flow
ball, for every time. -/
theorem smearCorrection_eq_zero (hη : GreenSmear a η) (h : LocalFlow c R V K K₂ v φ) (t : ℝ)
    (z : Fin n → Phys) {y : Phys} (hy : R + a ≤ ‖y - c‖) : smearCorrection η v φ t z y = 0 := by
  rw [smearCorrection]
  simp only [piolaPush_movingCurrent_eq_zero hη h _ _ hy]
  exact intervalIntegral.integral_zero

/-- The correction field is continuous, for every time. -/
theorem smearCorrection_continuous (hη : GreenSmear a η) (h : LocalFlow c R V K K₂ v φ) (t : ℝ)
    (z : Fin n → Phys) : Continuous (smearCorrection η v φ t z) := by
  have hPc := continuous_piolaPush_movingCurrent hη.smooth.continuous h.isField h.isFlow t z
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y s => piolaPush φ (t - s) (movingCurrent η v fun i => φ s (z i)) y)
    (hPc.comp continuous_swap) 0 t

end Correction

/-! ## Continuity of the projection and of the fields -/

/-- The projection of physical space onto the torus is continuous. -/
theorem continuous_cellPoint (S : Lattice) : Continuous (cellPoint S) := by
  let T := (Matrix.toLin' S.A⁻¹).toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap
  exact (continuous_pi fun i =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)).comp T.continuous

/-- The projection is subtractive. -/
theorem cellPoint_sub (S : Lattice) (x y : Phys) :
    cellPoint S (x - y) = cellPoint S x - cellPoint S y := by
  have h := cellPoint_add S (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The periodic lift of the library field is continuous. -/
theorem continuous_lift_neutralField (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) : Continuous (S.lift (neutralField S G η X)) :=
  (neutralField_continuous S hG η X).comp (continuous_cellPoint S)

/-- The chart form of the trial field is continuous. -/
theorem trialFieldChart_continuous {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) {c : Phys} {R V K K₂ : ℝ}
    {v : Phys → Phys} {φ : ℝ → Phys → Phys} (h : LocalFlow c R V K K₂ v φ) (t : ℝ)
    (q : Fin n → Cell × Fin 2) : Continuous (trialFieldChart S G η c v φ t q) :=
  (piolaPush_continuous h.isField h.isFlow t (continuous_lift_neutralField S hG η _)).add
    ((smearCorrection_continuous hη h t _).const_smul (4 * Real.pi))

/-! ## Integrals over a chart region -/

/-- A chart region lies in a compact set. -/
theorem chartRegion_subset_compact (S : Lattice) (b : Fin 3 → ℝ) :
    ∃ K : Set Phys, IsCompact K ∧ hardyChartRegion S b ⊆ K := by
  refine ⟨fromCoord S '' Icc b (fun i => b i + 1), isCompact_Icc.image (continuous_fromCoord S),
    ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact ⟨θ, ⟨fun i => (hθ i).1.le, fun i => (hθ i).2⟩, rfl⟩

/-- A continuous function is integrable on every chart region. -/
theorem integrableOn_chartRegion {E : Type*} [NormedAddCommGroup E] (S : Lattice)
    (b : Fin 3 → ℝ) {f : Phys → E} (hf : Continuous f) :
    IntegrableOn f (hardyChartRegion S b) := by
  obtain ⟨K, hK, hsub⟩ := chartRegion_subset_compact S b
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

/-- A torus integral of a function of the chart representative is the integral of the function
over the chart region. -/
theorem integral_comp_chartPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Lattice) (c : Phys) {f : Phys → E} (hf : Continuous f) :
    ∫ θ, f (chartPoint S c θ) ∂cellMeasure S =
      ∫ x in hardyChartRegion S (centredChart S c), f x := by
  have hchart : MeasurePreserving (chartPoint S c) (cellMeasure S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  rw [← hchart.map_eq, integral_map hchart.measurable.aemeasurable hf.aestronglyMeasurable]

/-! ## Square integrability of the trial field -/

/-- The trial field is square integrable on the torus: it is a continuous function of the chart
representative, which ranges in a bounded set. -/
theorem trialField_memLp {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) {c : Phys} {R V K K₂ : ℝ}
    {v : Phys → Phys} {φ : ℝ → Phys → Phys} (h : LocalFlow c R V K K₂ v φ) (t : ℝ)
    (q : Fin n → Cell × Fin 2) : MemLp (trialField S G η c v φ t q) 2 (cellMeasure S) := by
  have hcont := trialFieldChart_continuous hη hG h t q
  obtain ⟨K', hK', hsub⟩ := chartRegion_subset_compact S (centredChart S c)
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn hcont.continuousOn
  have hmeas : Measurable (trialField S G η c v φ t q) :=
    hcont.measurable.comp (measurable_chartPoint S c)
  exact MemLp.of_bound hmeas.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun θ => hM _ (hsub (chartPoint_mem_chartRegion S c θ)))

end MovingSmearField

end Transport

end ThermalCrystals.Ground
