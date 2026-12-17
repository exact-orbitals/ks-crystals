import ThermalCrystals.Ground.GroundWardForcePair
import ThermalCrystals.Ground.GroundShortForceMajorant

/-!
# The short pair force of a ground ensemble from a window majorant

Ground twin of the warm files `SharedWardFoldedForce`, `SharedWardMarkedMode`,
`SharedWardMarkedRows` and `SharedWardShortPairAssembly`. The folded marked law, its spatial
force density and the Ward rows are built from the ground configuration law
`E.configurationLaw` and the ground weights. The Ward row of the short pair energy on one
column (`short_pair_energy_ward`), the measurability of the short pair mark
(`shortPairMark_measurable`), the collision chart (`eventual_collision_chart`) and the
disintegration lemmas (`longForceDensity`, `longForceDensity_pairing`) are state-agnostic and
are reused unchanged.

* `GroundCell.foldedMarkLaw`: the joint folded law of a tag and a mark at that tag.
* `GroundUniformShortForceMajorant` (module `GroundShortForceMajorant`): ground twin of
  `UniformShortForceMajorant`; it is the premise of the reduction below.
* `groundUniformShortPairForce_of_majorant`: ground twin of
  `uniformShortPairForce_of_majorant`.
-/

noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal NNReal ComplexConjugate

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "Mark" => Fin N → SectorConfig N → Phys
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-! ## The folded marked law of a ground ensemble -/

private def observe (mark : Mark) (i : Fin N) (x : SectorConfig N) : Cell × Phys :=
  (l • (x i).1,mark i x)

private theorem measurable_observe {mark : Mark} (hm : ∀ i, Measurable (mark i)) (i : Fin N) :
    Measurable (observe mark i) := (by fun_prop : Measurable (fun x : SectorConfig N => l • (x i).1)).prodMk (hm i)

/-- The joint law of a folded tag and a mark at that tag under the ground law, summed over
the tags and divided by the number of primitive cells (ground twin of
`GibbsCell.foldedMarkLaw`). -/
def GroundCell.foldedMarkLaw (E : GroundCell M l hl) (mark : Mark) : Measure (Cell × Phys) :=
  ENNReal.ofReal ((l:ℝ)^3)⁻¹ • Measure.sum (fun i : Fin N => E.configurationLaw.map (observe mark i))

/-- The folded marked law is a finite measure. -/
instance GroundCell.foldedMarkLaw_isFiniteMeasure (E : GroundCell M l hl) (mark : Mark) :
    IsFiniteMeasure (E.foldedMarkLaw mark) := by
  constructor
  rw [GroundCell.foldedMarkLaw,smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _)

/-- The first marginal of the folded marked law is the folded primitive measure of the ground
ensemble (ground twin of `GibbsCell.foldedMarkLaw_fst`). -/
theorem GroundCell.foldedMarkLaw_fst (E : GroundCell M l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) : (E.foldedMarkLaw mark).fst = E.primitiveMeasure := by
  unfold GroundCell.foldedMarkLaw GroundCell.primitiveMeasure Measure.fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable,← Measure.sum_fintype]
  congr 1
  change (Measure.sum _).fst = _
  rw [Measure.fst_sum]
  congr 1
  funext i
  exact Measure.fst_map_prodMk (by fun_prop) (hm i)

/-- Integration against the folded marked law is the folded tag sum of integrals under the
ground law (ground twin of `GibbsCell.foldedMarkLaw_observable`). -/
theorem GroundCell.foldedMarkLaw_observable (E : GroundCell M l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : Cell × Phys → X} (hf : StronglyMeasurable f)
    (hi : ∀ i, Integrable (fun x => f (l • (x i).1,mark i x)) E.configurationLaw) :
    Integrable f (E.foldedMarkLaw mark) ∧
      (∫ z, f z ∂E.foldedMarkLaw mark) = ((l:ℝ)^3)⁻¹ •
        ∑ i : Fin N, ∫ x, f (l • (x i).1,mark i x) ∂E.configurationLaw := by
  have hs := integrable_sum_measure (μ:=fun i : Fin N => E.configurationLaw.map (observe mark i))
    (fun i => (integrable_map_measure hf.aestronglyMeasurable (measurable_observe hm i).aemeasurable).2 (hi i))
    ((hasSum_fintype _).summable)
  refine ⟨hs.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [GroundCell.foldedMarkLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_sum_measure hs,tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    integral_map (measurable_observe hm i).aemeasurable hf.aestronglyMeasurable)

/-! ## The Fourier mode of a marked force density -/

/-- A spatial density identified with the folded marked law on every measurable window has
the weighted column expansion of its Fourier coefficients (ground twin of
`GibbsCell.canonical_marked_mode`). -/
theorem GroundCell.marked_mode (E : GroundCell M l hl) (mark : Fin N → SectorConfig N → Phys)
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) E.configurationLaw)
    (F : Cell → Phys) (hF : Integrable F (cellMeasure Λ))
    (windows : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw mark) (n : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (E.weight t •
      ∑ i : Fin N, ∫ q, ‖E.cell.ψ t q‖^2 • (UnitAddTorus.mFourier (-n) (l • (q i).1) * (mark i q j:ℂ))
        ∂fermionConfigMeasure (Λ.supercell l hl) N))
      ((Λ.vol:ℂ)*coeff (fun y => (F y j:ℂ)) n) := by
  let χ := UnitAddTorus.mFourier (-n)
  let π : Phys →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  let η := E.foldedMarkLaw mark
  let ρ (x : Cell) := (E.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := E.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = (cellMeasure Λ).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (E.foldedMarkLaw_fst hm).trans E.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (E.foldedMarkLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F₀ := longForceDensity η ρ id im
  have hi₀ : Integrable F₀ (cellMeasure Λ) := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have same : F =ᵐ[cellMeasure Λ] F₀ := ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hF.integrableOn) (fun _ _ _ => hi₀.integrableOn)
    (fun U hU _ => (windows U hU).trans (longForceDensity_pairing (mark:=fun v : Phys => v) mρ marg im hU).symm)
  let f (z : Cell × Phys) := χ z.1 * π z.2
  let g (i : Fin N) (q : SectorConfig N) := f (l • (q i).1,mark i q)
  have gi i : Integrable (g i) E.configurationLaw := (π.integrable_comp (mi i)).bdd_mul
    (χ.continuous.comp (by fun_prop : Continuous (fun q : SectorConfig N => l • (q i).1))).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_mFourier_apply _ _).le)
  have obs := E.foldedMarkLaw_observable hm (f:=f)
    ((χ.continuous.comp continuous_fst).mul (π.continuous.comp continuous_snd)).stronglyMeasurable gi
  have readout : (∫ z, f z ∂η) = ∫ x, χ x*π (F x) ∂cellMeasure Λ := by
    rw [← η.integral_condKernel obs.1]
    calc
      _ = ∫ x, χ x*π (∫ y, y ∂η.condKernel x) ∂η.fst := by
        apply integral_congr_ae
        filter_upwards [im.condKernel_ae] with x hx
        change (∫ y, χ x*π y ∂η.condKernel x) = _
        rw [integral_const_mul,π.integral_comp_comm hx]
      _ = _ := by
        rw [marg,integral_withDensity_eq_integral_smul mρ]
        apply integral_congr_ae
        filter_upwards [same] with x hx
        rw [hx]
        change _ = χ x*π ((ρ x:ℝ) • _)
        rw [map_smul]
        change ((ρ x:ℝ) • (χ x*π (∫ y, y ∂η.condKernel x))) = χ x*((ρ x:ℝ) • π (∫ y, y ∂η.condKernel x))
        simp only [Complex.real_smul]
        ring
  let μ := fermionConfigMeasure (Λ.supercell l hl) N
  let law t := ENNReal.ofReal (E.weight t) •
    μ.withDensity (fun q => ENNReal.ofReal (‖E.cell.ψ t q‖^2))
  have occ i : HasSum (fun t => E.weight t • ∫ q, ‖E.cell.ψ t q‖^2 • g i q ∂μ)
      (∫ q, g i q ∂E.configurationLaw) := by
    apply (hasSum_integral_measure (μ:=law) (gi i)).congr_fun
    intro t
    have m : AEMeasurable (fun q => ENNReal.ofReal (‖E.cell.ψ t q‖^2)) μ :=
      ((Lp.aestronglyMeasurable (E.cell.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [show law t = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (E.weight_nonneg _),
      integral_withDensity_eq_integral_toReal_smul₀ m
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  have all := (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => occ i).const_smul ((l:ℝ)^3)⁻¹
  have eqn : ((l:ℝ)^3)⁻¹ • (∑ i, ∫ q, g i q ∂E.configurationLaw) = (Λ.vol:ℂ)*coeff (fun y => (F y j:ℂ)) n := by
    rw [←obs.2,readout,cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos Λ).le,Complex.real_smul]
    rfl
  rw [← eqn]
  change HasSum (fun t => ((l:ℝ)^3)⁻¹ • (E.weight t • ∑ i, ∫ q, ‖E.cell.ψ t q‖^2 • g i q ∂μ)) _
  simpa only [Finset.smul_sum] using all


/-- If the Ward integrand of a tagged multiplier family integrates by parts to minus a mark
on every column, the Ward rows sum to minus the Fourier coefficient of the spatial density of
the folded marked law (ground twin of `GibbsCell.ward_row_of_positive_mark`). -/
theorem GroundCell.ward_row_of_positive_mark (E : GroundCell M l hl)
    (W : Fin N → SectorConfig N → ℝ) (G : Fin N → SectorConfig N → Phys)
    (hg : ∀ i, Measurable (G i)) (gi : ∀ i, Integrable (G i) E.configurationLaw)
    (F : Cell → Phys) (fi : Integrable F (cellMeasure Λ))
    (windows : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw G)
    (m : Fin 3 → ℤ) (j : Fin 3)
    (ibp : ∀ i t, let k := l • (-m)
      let u := E.cell.ψ t
      let D := WardPilot.first (Λ.supercell l hl) u i j
      (∫ q, (W i q:ℂ)*tagMode i k q*(I*((Λ.supercell l hl).momentum 0 k j:ℂ)*(conj (u q)*u q)+conj (D q)*u q+conj (u q)*D q)
        ∂fermionConfigMeasure (Λ.supercell l hl) N) = -(∫ q, (G i q j:ℂ)*tagMode i k q*(conj (u q)*u q) ∂fermionConfigMeasure (Λ.supercell l hl) N)) :
    HasSum (fun t => E.wardLevelRow m j t W) (-((Λ.vol:ℂ)*coeff (fun y => (F y j:ℂ)) m)) := by
  have raw := E.marked_mode G hg gi F fi windows m j
  apply raw.neg.congr_fun
  intro t
  let μ := fermionConfigMeasure (Λ.supercell l hl) N
  let u := E.cell.ψ t
  let X (i : Fin N) : ℂ := ∫ q, ‖u q‖^2 • (UnitAddTorus.mFourier (-m) (l • (q i).1) * (G i q j:ℂ)) ∂μ
  have each (i : Fin N) : (∫ q, (W i q:ℂ)*tagMode i (l • (-m)) q*
      (I*(Λ.momentum 0 (-m) j:ℂ)*(conj (u q)*u q) + conj (WardPilot.first (Λ.supercell l hl) u i j q)*u q +
        conj (u q)*WardPilot.first (Λ.supercell l hl) u i j q) ∂μ) = -X i := by
    have h := ibp i t
    simp only [folded_tag_momentum Λ l hl (-m)] at h
    refine h.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun q => ?_)))
    change (G i q j:ℂ)*tagMode i (l • (-m)) q*(conj (u q)*u q) =
      ‖u q‖^2 • (UnitAddTorus.mFourier (-m) (l • (q i).1) * (G i q j:ℂ))
    rw [folded_tag_mode, Complex.real_smul, Complex.conj_mul', Complex.ofReal_pow]
    ring
  change (((l:ℝ)^3)⁻¹ * E.weight t:ℝ) * ∑ i : Fin N, (∫ q, (W i q:ℂ)*tagMode i (l • (-m)) q*
      (I*(Λ.momentum 0 (-m) j:ℂ)*(conj (u q)*u q) + conj (WardPilot.first (Λ.supercell l hl) u i j q)*u q +
        conj (u q)*WardPilot.first (Λ.supercell l hl) u i j q) ∂μ) = -(((l:ℝ)^3)⁻¹ • (E.weight t • ∑ i, X i))
  simp only [each, Finset.sum_neg_distrib, Complex.real_smul, Complex.ofReal_mul]
  ring


/-! ## The short pair force from the window majorant -/

/-- A positive window bound for the absolute force gives a pointwise majorant of the spatial
signed density (ground twin of `GibbsCell.force_of_window_majorant`). -/
theorem GroundCell.force_of_window_majorant (E : GroundCell M l hl)
    (mark : Fin N → SectorConfig N → Phys) (hm : ∀ i, Measurable (mark i))
    (mi : ∀ i, Integrable (mark i) E.configurationLaw) (A : Cell → ℝ) (hA : Integrable A (cellMeasure Λ))
    (major : ∀ U, MeasurableSet U → (∫ z in U ×ˢ univ, ‖z.2‖ ∂E.foldedMarkLaw mark) ≤
      ∫ y in U, A y ∂cellMeasure Λ) :
    ∃ F : Cell → Phys, Integrable F (cellMeasure Λ) ∧
      (∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw mark) ∧
      ∀ᵐ x ∂cellMeasure Λ, ‖F x‖ ≤ A x := by
  let η := E.foldedMarkLaw mark
  let ρ (x : Cell) := (E.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := E.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = (cellMeasure Λ).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (E.foldedMarkLaw_fst hm).trans E.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (E.foldedMarkLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F := longForceDensity η ρ (fun y => y) im
  let G := longForceDensity η ρ (fun y => ‖y‖) im.norm
  have inF : Integrable F (cellMeasure Λ) := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have inG : Integrable G (cellMeasure Λ) := by
    have h := im.norm.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have cap : G ≤ᵐ[cellMeasure Λ] A := ae_le_of_forall_setIntegral_le inG hA (fun U m _ =>
    (longForceDensity_pairing (mark:=fun y : Phys => ‖y‖) mρ marg im.norm m).le.trans (major U m))
  refine ⟨F,inF,fun _ h => longForceDensity_pairing (mark:=fun y : Phys => y) mρ marg im h,?_⟩
  filter_upwards [cap] with x hx
  apply LE.le.trans _ hx
  change ‖(ρ x:ℝ) • (∫ y, y ∂η.condKernel x)‖ ≤ (ρ x:ℝ)*(∫ y, ‖y‖ ∂η.condKernel x)
  rw [norm_smul,Real.norm_of_nonneg (ρ x).coe_nonneg]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (ρ x).coe_nonneg

/-- The folded window integral of a mark norm is the tagged expectation under the ground law
(ground twin of `GibbsCell.folded_window_lintegral`). -/
theorem GroundCell.folded_window_lintegral (E : GroundCell M l hl)
    (mark : Fin N → SectorConfig N → Phys) (hm : ∀ i, Measurable (mark i))
    (U : Set Cell) (hU : MeasurableSet U) :
    (∫⁻ z in U ×ˢ univ, ‖z.2‖ₑ ∂E.foldedMarkLaw mark) = ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
      ∑ i : Fin N, ∫⁻ q in (fun q : SectorConfig N => l • (q i).1) ⁻¹' U, ‖mark i q‖ₑ ∂E.configurationLaw := by
  have hs : MeasurableSet (U ×ˢ (univ : Set Phys)) := hU.prod MeasurableSet.univ
  have mo (i : Fin N) : Measurable (fun q : SectorConfig N => (l • (q i).1, mark i q)) :=
    (by fun_prop : Measurable (fun x : SectorConfig N => l • (x i).1)).prodMk (hm i)
  unfold GroundCell.foldedMarkLaw
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_sum _ hs, lintegral_sum_measure,
    tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫⁻ z in U ×ˢ univ, ‖z.2‖ₑ ∂E.configurationLaw.map (fun q : SectorConfig N => (l • (q i).1, mark i q))) = _
  rw [setLIntegral_map hs measurable_snd.eNorm (mo i)]
  congr 2
  ext q
  simp

/-- **The ground short pair force from the window majorant** (ground twin of
`uniformShortPairForce_of_majorant`). -/
theorem groundUniformShortPairForce_of_majorant {M : NeutralMotif Λ}
    (hN : NewtonEnclosedMassLaw) {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (major : GroundUniformShortForceMajorant M η) : GroundUniformShortPairForce M η := by
  obtain ⟨C, hC⟩ := major
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 2*a) (by linarith [hη.radius_pos])
  refine ⟨3 * C^(2/3:ℝ), (hC.and (eventually_ge_atTop l₀)).mono fun l h hl E => ?_⟩
  obtain ⟨A, mA, A0, Ai, AC, win⟩ := h.1 hl E
  let S := Λ.supercell l hl
  have inside := h₀ l h.2 hl
  let G : Fin (M.q*l^3) → SectorConfig (M.q*l^3) → Phys := shortPairMark S η.profile
  have hg (i) : Measurable (G i) := shortPairMark_measurable S _ hN hη inside i
  have vol0 : ENNReal.ofReal Λ.vol ≠ 0 := by simpa using vol_pos Λ
  have ac : μcell ≪ cellMeasure Λ := Measure.absolutelyContinuous_smul vol0
  -- `A` is integrable for the cell measure
  have AL : Integrable A (cellMeasure Λ) := by
    have t : (ENNReal.ofReal (3/2:ℝ)).toReal = 3/2 := ENNReal.toReal_ofReal (by norm_num)
    have mem : MemLp A (ENNReal.ofReal (3/2:ℝ)) μcell :=
      (integrable_norm_rpow_iff mA.aestronglyMeasurable (by simp) (by simp)).1 (by
        rw [t]; exact Ai.congr (ae_of_all _ fun y => by
          show A y ^ (3/2:ℝ) = ‖A y‖ ^ (3/2:ℝ); rw [Real.norm_of_nonneg (A0 y)]))
    have i1 : Integrable A μcell := mem.integrable (by rw [ENNReal.one_le_ofReal]; norm_num)
    exact i1.smul_measure ENNReal.ofReal_ne_top
  have Afin : (∫⁻ y, ENNReal.ofReal (A y) ∂cellMeasure Λ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable AL.aestronglyMeasurable (ae_of_all _ A0)).mpr AL
  -- every tagged short force is integrable
  have gi (i : Fin (M.q*l^3)) : Integrable (G i) E.configurationLaw := by
    refine ⟨(hg i).aestronglyMeasurable, ?_⟩
    have w := win univ MeasurableSet.univ
    simp only [preimage_univ, Measure.restrict_univ] at w
    have c0 : ENNReal.ofReal ((l:ℝ)^3)⁻¹ ≠ 0 := by
      have : (0:ℝ) < ((l:ℝ)^3)⁻¹ := by
        have : (1:ℝ) ≤ l := by exact_mod_cast hl
        positivity
      simpa using this
    have tot : (∑ i : Fin (M.q*l^3), ∫⁻ q, ‖G i q‖ₑ ∂E.configurationLaw) ≠ ⊤ := by
      intro top
      rw [top, ENNReal.mul_top c0] at w
      exact Afin (top_le_iff.mp w)
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => ∫⁻ q, ‖G i q‖ₑ ∂E.configurationLaw)
      (fun _ _ => by positivity) (Finset.mem_univ i)) (lt_top_iff_ne_top.mpr tot)
  -- Bochner form of the window majorant
  have major : ∀ U, MeasurableSet U → (∫ z in U ×ˢ univ, ‖z.2‖ ∂E.foldedMarkLaw G) ≤
      ∫ y in U, A y ∂cellMeasure Λ := by
    intro U hU
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
        (measurable_snd.norm.aestronglyMeasurable),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ A0) mA.aestronglyMeasurable]
    have hU' := win U hU
    simp only [ofReal_norm]
    rw [E.folded_window_lintegral G hg U hU]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top Afin (setLIntegral_le_lintegral _ _)) hU'
  obtain ⟨F, Fi, windows, Fb⟩ := E.force_of_window_majorant G hg gi A AL major
  have Fb' : ∀ᵐ y ∂μcell, ‖F y‖ ≤ A y := ac.ae_le Fb
  have Fm : AEStronglyMeasurable F μcell := Fi.aestronglyMeasurable.mono_ac ac
  have parts (j : Fin 3) : MemLp (fun y => ((F y j : ℝ) : ℂ)) p₀ μcell ∧
      lpNorm (fun y => ((F y j : ℝ) : ℂ)) p₀ μcell ≤ C^(2/3:ℝ) := by
    have mj : AEStronglyMeasurable (fun y => ((F y j : ℝ) : ℂ)) μcell :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable Fm))
    have bd : ∀ᵐ y ∂μcell, ‖((F y j : ℝ) : ℂ)‖^(3/2:ℝ) ≤ A y^(3/2:ℝ) := by
      filter_upwards [Fb'] with y hy
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
      rw [Complex.norm_real]
      exact (PiLp.norm_apply_le (F y) j).trans hy
    have fi : Integrable (fun y => ‖((F y j : ℝ) : ℂ)‖^(3/2:ℝ)) μcell :=
      Ai.mono' (mj.norm.aemeasurable.pow_const _).aestronglyMeasurable
        (bd.mono fun y hy => by rwa [Real.norm_of_nonneg (by positivity)])
    exact lpNorm_three_halves_le mj fi ((integral_mono_ae fi Ai bd).trans AC)
  refine ⟨fun j y => ((F y j : ℝ) : ℂ), fun j => (parts j).1, ?_, fun m _ j => ?_⟩
  · calc _ ≤ ∑ _j : Fin 3, C^(2/3:ℝ) := Finset.sum_le_sum fun j _ => (parts j).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  · refine E.ward_row_of_positive_mark (fun _ => electronPairEnergy M l
      (greenPeriodize S (shortKernel η.profile))) G hg gi F Fi windows m j ?_
    intro i t
    exact short_pair_energy_ward S _ hN hη inside i j (l • (-m)) (E.cell.ψ t) (E.cell.graph t)

end ThermalCrystals.Ground
