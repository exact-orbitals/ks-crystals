import ThermalCrystals.SharedWardShortPairRows
import ThermalCrystals.SharedWardMarkedRows
import ThermalCrystals.SharedWardElectronicForce
import ThermalCrystals.EuclideanWeyl
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # The uniform short pair force from a window majorant of the singular force

S2 assembly. On every supercell large enough for its centered chart to
contain the support of the short Newton defect, the Ward rows of the short pair
energy are minus the Fourier coefficients of the folded spatial density of the
signed short force `shortPairMark` (`short_pair_energy_ward`,
`ward_row_of_positive_mark`). A window majorant of the absolute short force at
the tag, uniformly bounded in `L^(3/2)`, then gives `UniformShortPairForce`. -/
noncomputable section
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal NNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1≤l} {β : ℝ}
local notation "N" => M.q*l^3
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- A positive window bound for the absolute force gives a pointwise majorant
of the spatial signed density. -/
theorem GibbsCell.force_of_window_majorant (B : GibbsCell M β l hl)
    (mark : Fin N → SectorConfig N → Phys) (hm : ∀ i, Measurable (mark i))
    (mi : ∀ i, Integrable (mark i) B.configurationLaw) (A : Cell → ℝ) (hA : Integrable A (cellMeasure L))
    (major : ∀ U, MeasurableSet U → (∫ z in U ×ˢ univ, ‖z.2‖ ∂B.foldedMarkLaw mark) ≤
      ∫ y in U, A y ∂cellMeasure L) :
    ∃ F : Cell → Phys, Integrable F (cellMeasure L) ∧
      (∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure L) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw mark) ∧
      ∀ᵐ x ∂cellMeasure L, ‖F x‖ ≤ A x := by
  let η := B.foldedMarkLaw mark
  let ρ (x : Cell) := (B.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := B.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = (cellMeasure L).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (B.foldedMarkLaw_fst hm).trans B.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (B.foldedMarkLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F := longForceDensity η ρ (fun y => y) im
  let G := longForceDensity η ρ (fun y => ‖y‖) im.norm
  have inF : Integrable F (cellMeasure L) := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have inG : Integrable G (cellMeasure L) := by
    have h := im.norm.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have cap : G ≤ᵐ[cellMeasure L] A := ae_le_of_forall_setIntegral_le inG hA (fun U m _ =>
    (longForceDensity_pairing (mark:=fun y : Phys => ‖y‖) mρ marg im.norm m).le.trans (major U m))
  refine ⟨F,inF,fun _ h => longForceDensity_pairing (mark:=fun y : Phys => y) mρ marg im h,?_⟩
  filter_upwards [cap] with x hx
  apply LE.le.trans _ hx
  change ‖(ρ x:ℝ) • (∫ y, y ∂η.condKernel x)‖ ≤ (ρ x:ℝ)*(∫ y, ‖y‖ ∂η.condKernel x)
  rw [norm_smul,Real.norm_of_nonneg (ρ x).coe_nonneg]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (ρ x).coe_nonneg

/-- The folded window integral of a mark norm is the tagged expectation. -/
theorem GibbsCell.folded_window_lintegral (B : GibbsCell M β l hl)
    (mark : Fin N → SectorConfig N → Phys) (hm : ∀ i, Measurable (mark i))
    (U : Set Cell) (hU : MeasurableSet U) :
    (∫⁻ z in U ×ˢ univ, ‖z.2‖ₑ ∂B.foldedMarkLaw mark) = ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
      ∑ i : Fin N, ∫⁻ q in (fun q : SectorConfig N => l • (q i).1) ⁻¹' U, ‖mark i q‖ₑ ∂B.configurationLaw := by
  have hs : MeasurableSet (U ×ˢ (univ : Set Phys)) := hU.prod MeasurableSet.univ
  have mo (i : Fin N) : Measurable (fun q : SectorConfig N => (l • (q i).1, mark i q)) :=
    (by fun_prop : Measurable (fun x : SectorConfig N => l • (x i).1)).prodMk (hm i)
  unfold GibbsCell.foldedMarkLaw
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_sum _ hs, lintegral_sum_measure,
    tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∫⁻ z in U ×ˢ univ, ‖z.2‖ₑ ∂B.configurationLaw.map (fun q : SectorConfig N => (l • (q i).1, mark i q))) = _
  rw [setLIntegral_map hs measurable_snd.eNorm (mo i)]
  congr 2
  ext q
  simp

/-- **S3 input: uniform window majorant of the singular short force.** For
every large supercell and every Gibbs cell there is a nonnegative function `A`
on the primitive cell, bounded in `L^(3/2)` uniformly in the supercell size,
that dominates the folded expected absolute short pair force at the tag on
every window `U`:
`(1/l³) Σ_i E[ 1_U(l • x_i) |shortPairMark_i| ] ≤ ∫_U A d(cellMeasure)`.
This is the uniform `L^(3/2)` bound on the expected singular pair force at the
tag. -/
def UniformShortForceMajorant (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) (η : NeutralSmear) : Prop :=
  ∃ C : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ A : Cell → ℝ, Measurable A ∧ (∀ y, 0 ≤ A y) ∧
      Integrable (fun y => A y ^ (3/2:ℝ)) μcell ∧ (∫ y, A y ^ (3/2:ℝ) ∂μcell) ≤ C ∧
      ∀ U, MeasurableSet U → ENNReal.ofReal ((l:ℝ)^3)⁻¹ *
        ∑ i : Fin (M.q*l^3), ∫⁻ q in (fun q : SectorConfig (M.q*l^3) => l • (q i).1) ⁻¹' U,
          ‖shortPairMark (Λ.supercell l hl) η.profile i q‖ₑ ∂B.configurationLaw ≤
        ∫⁻ y in U, ENNReal.ofReal (A y) ∂cellMeasure Λ

/-- Once the centered chart contains the support of the short defect, the
short pair mark is measurable. -/
theorem shortPairMark_measurable (S : Lattice) (b : Fin 3 → ℝ) (hN : NewtonEnclosedMassLaw)
    {R : ℝ} {η : Phys → ℝ} (hη : GreenSmear R η)
    (inside : closedBall (0:Phys) (2*R) ⊆ hardyChartRegion S b) {n : ℕ} (t : Fin n) :
    Measurable (shortPairMark S η t) := by
  have mp := (measurePreserving_hardyChartPosition S b).measurable
  have comp (e : Fin 3) (p c : Fin n) : Measurable fun q : SectorConfig n =>
      periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1)) ((q p).1-(q c).1) := by
    have h : (fun q : SectorConfig n =>
        periodizedSmear S (fun z => fderiv ℝ (shortKernel η) z (EuclideanSpace.single e 1)) ((q p).1-(q c).1)) =
        fun q => fderiv ℝ (shortKernel η) (hardyChartPosition S b ((q p).1-(q c).1)) (EuclideanSpace.single e 1) :=
      funext fun q => (short_chart_values S b hN hη inside _ _).2
    rw [h]
    exact (measurable_fderiv_apply_const ℝ (shortKernel η) _).comp (mp.comp (by fun_prop))
  unfold shortPairMark
  refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun e => ?_)
  exact Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun c _ =>
    measurable_const.mul (comp e p c)

/-- **S2: the uniform short pair force from the window majorant.** -/
theorem uniformShortPairForce_of_majorant {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hN : NewtonEnclosedMassLaw) {η : NeutralSmear} {a : ℝ} (hη : GreenSmear a η.profile)
    (major : UniformShortForceMajorant Λ M β η) : UniformShortPairForce Λ M β η := by
  obtain ⟨C, hC⟩ := major
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 2*a) (by linarith [hη.radius_pos])
  refine ⟨3 * C^(2/3:ℝ), (hC.and (eventually_ge_atTop l₀)).mono fun l h hl B => ?_⟩
  obtain ⟨A, mA, A0, Ai, AC, win⟩ := h.1 hl B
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
  have gi (i : Fin (M.q*l^3)) : Integrable (G i) B.configurationLaw := by
    refine ⟨(hg i).aestronglyMeasurable, ?_⟩
    have w := win univ MeasurableSet.univ
    simp only [preimage_univ, Measure.restrict_univ] at w
    have c0 : ENNReal.ofReal ((l:ℝ)^3)⁻¹ ≠ 0 := by
      have : (0:ℝ) < ((l:ℝ)^3)⁻¹ := by
        have : (1:ℝ) ≤ l := by exact_mod_cast hl
        positivity
      simpa using this
    have tot : (∑ i : Fin (M.q*l^3), ∫⁻ q, ‖G i q‖ₑ ∂B.configurationLaw) ≠ ⊤ := by
      intro top
      rw [top, ENNReal.mul_top c0] at w
      exact Afin (top_le_iff.mp w)
    exact lt_of_le_of_lt (Finset.single_le_sum (f := fun i => ∫⁻ q, ‖G i q‖ₑ ∂B.configurationLaw)
      (fun _ _ => by positivity) (Finset.mem_univ i)) (lt_top_iff_ne_top.mpr tot)
  -- Bochner form of the window majorant
  have major : ∀ U, MeasurableSet U → (∫ z in U ×ˢ univ, ‖z.2‖ ∂B.foldedMarkLaw G) ≤
      ∫ y in U, A y ∂cellMeasure Λ := by
    intro U hU
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => norm_nonneg _)
        (measurable_snd.norm.aestronglyMeasurable),
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ A0) mA.aestronglyMeasurable]
    have hU' := win U hU
    simp only [ofReal_norm]
    rw [B.folded_window_lintegral G hg U hU]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top Afin (setLIntegral_le_lintegral _ _)) hU'
  obtain ⟨F, Fi, windows, Fb⟩ := B.force_of_window_majorant G hg gi A AL major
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
  · refine B.ward_row_of_positive_mark (fun _ => electronPairEnergy M l
      (greenPeriodize S (shortKernel η.profile))) G hg gi F Fi windows m j ?_
    intro i t
    exact short_pair_energy_ward S _ hN hη inside i j (l • (-m)) (B.ψ t) (B.graph t)

/-- `HarmonicWeylLaw` is a theorem: Weyl's lemma is proved in
`ThermalCrystals.EuclideanWeyl` (`euclidean_harmonic_weyl`). -/
theorem harmonicWeylLaw : HarmonicWeylLaw := euclidean_harmonic_weyl

/-- **Physical Gibbs–Ward passage, short force reduced to its `L^(3/2)` majorant.**
Hypotheses: the floor readouts, the exponential count moment, the
canonical shell transfer, and the uniform `L^(3/2)` window majorant of the
expected singular short pair force at the tag. The Newton premise `hN` is
proved as `newtonEnclosedMassLaw` (NewtonShellLaw.lean); Poisson's equation for
the Newton potential and Weyl's lemma are proved in the library. See
`gibbsWardPassage_physical` for the form with all Euclidean premises removed. -/
theorem gibbsWardPassage_of_shellTransfer_and_shortMajorant {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (hβ : 0 < β) (hN : NewtonEnclosedMassLaw)
    (floor : EventualSpectatorReadouts Λ M β)
    (moment : GibbsCountExpMoment Λ M β) (transfer : TaggedShellTransfer Λ M β)
    (major : ∀ (η : NeutralSmear) (a : ℝ), GreenSmear a η.profile → UniformShortForceMajorant Λ M β η) :
    GibbsWardPassage Λ M β :=
  gibbsWardPassage_of_shellTransfer_and_shortForce hβ hN euclidean_newton_poisson harmonicWeylLaw
    floor moment transfer (fun η a ha => uniformShortPairForce_of_majorant hN ha (major η a ha))

end ThermalCrystals.PhysicalBoundary
