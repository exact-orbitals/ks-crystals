module

public import ThermalCrystals.Ground.MinimumField
public import ThermalCrystals.Ground.SmearEnergyField
public import ThermalCrystals.Ground.TransportChart
public import ThermalCrystals.Ground.TransportedFieldBound

/-!
# The trial field of smeared charges moved by a flow

Electrons on the torus are moved by a flow that acts in a ball about `c`. The trial field for the
new configuration is the transported electric field of the old one plus `4π` times the correction
field, on the fundamental region centred at `c` and continued periodically. It is square
integrable. The correction field is computed with the representatives of the electrons in this
region, and the number of representatives in a ball is at most the number of electrons in its
image on the torus.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace ThermalCrystals.Ground

open Interacting

namespace Transport

section MovingSmearField

variable {n : ℕ}

/-! ## The trial field -/

/-- The trial field in space: the transported periodic field of the electrons plus `4π` times the
correction field for the representatives of the electrons in the fundamental region centred at
`c`. -/
def trialFieldChart (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (v : Phys → Phys)
    (φ : ℝ → Phys → Phys) (t : ℝ) (q : Fin n → Cell × Fin 2) (y : Phys) : Phys :=
  piolaTransform φ t (S.lift (neutralField S G η (electronCharges q))) y +
    (4 * Real.pi) • smearCorrection η.profile v φ t (fun i => chartPoint S c (q i).1) y

/-- The trial field on the torus for the configuration moved by `φ_t`: the value of the trial
field at the representative in the fundamental region centred at `c`. -/
def trialField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys) (v : Phys → Phys)
    (φ : ℝ → Phys → Phys) (t : ℝ) (q : Fin n → Cell × Fin 2) (θ : Cell) : Phys :=
  piolaTransform φ t (S.lift (neutralField S G η (electronCharges q))) (chartPoint S c θ) +
    (4 * Real.pi) • smearCorrection η.profile v φ t (fun i => chartPoint S c (q i).1)
      (chartPoint S c θ)

/-- On the fundamental region the periodic lift of the trial field on the torus is the trial field
in space. -/
theorem lift_trialField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear) (c : Phys)
    (v : Phys → Phys) (φ : ℝ → Phys → Phys) (t : ℝ) (q : Fin n → Cell × Fin 2) {x : Phys}
    (hx : x ∈ hardyChartRegion S (centredChart S c)) :
    S.lift (trialField S G η c v φ t q) x = trialFieldChart S G η c v φ t q x := by
  change trialFieldChart S G η c v φ t q (chartPoint S c (reducePosition S x)) = _
  rw [chartPoint_reducePosition_of_mem S c hx]

/-! ## Counts in space and on the torus -/

/-- **Counts in space are at most counts on the torus.** An electron whose representative lies in
the closed ball of radius `r` about `x` lies in the image of that ball. -/
theorem ballCount_le_electronCount (S : Lattice) (c x : Phys) (r : ℝ) (n : ℕ)
    (q : Fin n → Cell × Fin 2) :
    ballCount (fun i => chartPoint S c (q i).1) x r ≤ electronCount (torusBall S x r) q := by
  classical
  have he : electronCount (torusBall S x r) q =
      ∑ i, (torusBall S x r).indicator (fun _ => (1 : ℝ)) (q i).1 := by
    simp [electronCount, Set.indicator, Finset.sum_boole]
  rw [he, ballCount]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : chartPoint S c (q i).1 ∈ closedBall x r
  · have hmem : (q i).1 ∈ torusBall S x r := ⟨_, hi, reducePosition_chartPoint S c (q i).1⟩
    rw [indicator_of_mem hi, indicator_of_mem hmem]
  · rw [indicator_of_notMem hi]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

/-! ## The correction field for every time -/

section Correction

variable {v : Phys → Phys} {φ : ℝ → Phys → Phys} {K K₂ : ℝ} {c : Phys} {R a : ℝ}
  {η : Phys → ℝ}

/-- The correction field vanishes at distance at least `R + a` from the centre of the ball of the
flow, for every time. -/
theorem smearCorrection_eq_zero (hη : GreenSmear a η) (h : LocalFlow c R K K₂ v φ) (t : ℝ)
    (z : Fin n → Phys) {y : Phys} (hy : R + a ≤ ‖y - c‖) : smearCorrection η v φ t z y = 0 := by
  rw [smearCorrection]
  simp only [piolaTransform_smearCurrent_eq_zero hη h _ _ hy]
  exact intervalIntegral.integral_zero

/-- The correction field is continuous, for every time. -/
theorem smearCorrection_continuous (hη : GreenSmear a η) (h : LocalFlow c R K K₂ v φ) (t : ℝ)
    (z : Fin n → Phys) : Continuous (smearCorrection η v φ t z) := by
  have hPc := continuous_piolaTransform_smearCurrent hη.smooth.continuous h.isField h.isFlow t z
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y s => piolaTransform φ (t - s) (smearCurrent η v fun i => φ s (z i)) y)
    (hPc.comp continuous_swap) 0 t

end Correction

/-! ## Continuity of the projection and of the fields -/

/-- The periodic lift of the electric field is continuous. -/
theorem continuous_lift_neutralField (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) : Continuous (S.lift (neutralField S G η X)) :=
  (neutralField_continuous S hG η X).comp (continuous_reducePosition S)

/-- The trial field in space is continuous. -/
theorem trialFieldChart_continuous {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) {c : Phys} {R K K₂ : ℝ}
    {v : Phys → Phys} {φ : ℝ → Phys → Phys} (h : LocalFlow c R K K₂ v φ) (t : ℝ)
    (q : Fin n → Cell × Fin 2) : Continuous (trialFieldChart S G η c v φ t q) :=
  (piolaTransform_continuous h.isField h.isFlow t (continuous_lift_neutralField S hG η _)).add
    ((smearCorrection_continuous hη h t _).const_smul (4 * Real.pi))

/-! ## Integrals over a fundamental region -/

/-- A fundamental region lies in a compact set. -/
theorem chartRegion_subset_compact (S : Lattice) (b : Fin 3 → ℝ) :
    ∃ K : Set Phys, IsCompact K ∧ hardyChartRegion S b ⊆ K := by
  refine ⟨fromCoord S '' Icc b (fun i => b i + 1), isCompact_Icc.image (continuous_fromCoord S),
    ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  exact ⟨θ, ⟨fun i => (hθ i).1.le, fun i => (hθ i).2⟩, rfl⟩

/-- A continuous function is integrable on every fundamental region. -/
theorem integrableOn_chartRegion {E : Type*} [NormedAddCommGroup E] (S : Lattice)
    (b : Fin 3 → ℝ) {f : Phys → E} (hf : Continuous f) :
    IntegrableOn f (hardyChartRegion S b) := by
  obtain ⟨K, hK, hsub⟩ := chartRegion_subset_compact S b
  exact (hf.continuousOn.integrableOn_compact hK).mono_set hsub

/-- The integral over the torus of a function of the representative is the integral of the
function over the fundamental region. -/
theorem integral_comp_chartPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Lattice) (c : Phys) {f : Phys → E} (hf : Continuous f) :
    ∫ θ, f (chartPoint S c θ) ∂cellMeasure S =
      ∫ x in hardyChartRegion S (centredChart S c), f x := by
  have hchart : MeasurePreserving (chartPoint S c) (cellMeasure S)
      ((volume : Measure Phys).restrict (hardyChartRegion S (centredChart S c))) :=
    measurePreserving_hardyChartPosition S (centredChart S c)
  rw [← hchart.map_eq, integral_map hchart.measurable.aemeasurable hf.aestronglyMeasurable]

/-! ## Square integrability of the trial field -/

/-- The trial field is square integrable on the torus: it is a continuous function of the
representative, which ranges in a bounded set. -/
theorem trialField_memLp {a : ℝ} {η : NeutralSmear} (hη : GreenSmear a η.profile)
    {S : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen S G) {c : Phys} {R K K₂ : ℝ}
    {v : Phys → Phys} {φ : ℝ → Phys → Phys} (h : LocalFlow c R K K₂ v φ) (t : ℝ)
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
