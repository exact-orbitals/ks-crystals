import ThermalCrystals.Ground.GroundWard
import ThermalCrystals.SharedWardShortPairAssembly

/-!
# Folded observables, multiplier columns and the nuclear force of a ground ensemble

Ground twin of the warm infrastructure behind the signed Ward estimates: `SharedWardTaggedObservable`,
`SharedWardMultiplierTrace`, `SharedWardNuclearMode`, `SharedWardCurrentColumns`,
`SharedWardNuclearCurrent`, `SharedWardDensityCurrent` and `SharedWardNuclearForce`. The Gibbs
law is replaced by the ground law `E.configurationLaw` and the Boltzmann weights by the ground
weights `E.weight`. Statements that need a positive weight at a level carry the hypothesis
`E.weight t ≠ 0`; the test columns vanish off the weight support, which is finite.

* `GroundCell.folded_observable_integral`, `GroundCell.ensemble_folded_observable`: folded
  observables as integrals against the primitive measure and as level series.
* `GroundCell.folded_complex_multiplier_column`, `GroundCell.foldedTestColumn`: an `L²`
  primitive multiplier acts boundedly on each weighted column under a density ceiling.
* `GroundCell.exists_folded_current_representer`, `GroundCell.folded_current_derivative`: the
  folded current and the distributional derivative of the folded density.
* `GroundCell.bare_nuclear_force`: the Ward rows of a bare `L²` multiplier sum to the Fourier
  coefficient of the multiplier times the density gradient.
-/

noncomputable section
open MeasureTheory Filter Complex
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {L : Lattice} {M : NeutralMotif L} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "S" => L.supercell l hl
local notation "H" => SpaceSpinL2 S N
local notation "C₂" => lp (fun _ : ℕ × Fin N => H) 2
local notation "P₂" => Lp ℂ 2 μcell

/-! ## Folded observables of the ground law -/

/-- The ground configuration law is absolutely continuous with respect to the
configuration volume (ground twin of `GibbsCell.configurationLaw_ac`). -/
theorem GroundCell.configurationLaw_ac (E : GroundCell M l hl) :
    E.configurationLaw ≪ fermionConfigMeasure S N :=
  Measure.absolutelyContinuous_sum_left fun _ => (withDensity_absolutelyContinuous _ _).smul_left _

/-- A ceiling on the folded ground density bounds the folded marginal by a multiple of the
primitive volume (ground twin of `GibbsCell.primitiveMeasure_le_of_ceiling`). -/
theorem GroundCell.primitiveMeasure_le_of_ceiling (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) :
    E.primitiveMeasure ≤ ENNReal.ofReal U • cellMeasure L := by
  rw [E.primitiveDensity_represents,← withDensity_const]
  have hc : ∀ᵐ x ∂cellMeasure L, E.primitiveDensity x ≤ U := Measure.smul_absolutelyContinuous.ae_le cap
  exact withDensity_mono (hc.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)

/-- An observable integrable for the folded marginal is integrable at each folded tag under
the ground law (ground twin of `GibbsCell.folded_tag_integrable`). -/
theorem GroundCell.folded_tag_integrable (E : GroundCell M l hl) {X : Type*} [NormedAddCommGroup X]
    {h : Cell → X} (hm : AEStronglyMeasurable h μcell) (hi : Integrable h E.primitiveMeasure) (i : Fin N) :
    Integrable (fun x : SectorConfig N => h (l • (x i).1)) E.configurationLaw := by
  let f (i : Fin N) (x : SectorConfig N) := l • (x i).1
  have hs : Integrable h (∑ i : Fin N, E.configurationLaw.map (f i)) :=
    (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0 < ((l:ℝ)^3)⁻¹))
      ENNReal.ofReal_ne_top).mp hi
  have q := (tag_fold_qmp (hl:=hl) i).mono_left E.configurationLaw_ac
  exact (integrable_map_measure (hm.mono_ac q.absolutelyContinuous) q.aemeasurable).mp
    (integrable_finsetSum_measure.mp hs i (Finset.mem_univ i))

/-- The folded expectation formula for unbounded `L¹` observables of the folded ground
marginal (ground twin of `GibbsCell.folded_observable_integral`). -/
theorem GroundCell.folded_observable_integral (E : GroundCell M l hl) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {h : Cell → X}
    (hm : AEStronglyMeasurable h μcell) (hi : Integrable h E.primitiveMeasure) :
    (∫ y, h y ∂E.primitiveMeasure) = ((l:ℝ)^3)⁻¹ •
      ∑ i : Fin N, ∫ x, h (l • (x i).1) ∂E.configurationLaw := by
  have q (i : Fin N) := (tag_fold_qmp (hl:=hl) i).mono_left E.configurationLaw_ac
  have hi' i := (integrable_map_measure (hm.mono_ac (q i).absolutelyContinuous) (q i).aemeasurable).mpr
    (E.folded_tag_integrable hm hi i)
  rw [GroundCell.primitiveMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_finsetSum_measure (fun i _ => hi' i)]
  exact congrArg (((l:ℝ)^3)⁻¹ • ·) (Finset.sum_congr rfl fun i _ =>
    integral_map (q i).aemeasurable (hm.mono_ac (q i).absolutelyContinuous))

/-- Each weighted ground column can be multiplied by an `L²` spatial potential of its
folded tag. Ground twin of `GibbsCell.folded_complex_multiplier_column`; a canonical weight
is positive at every level, a ground weight only on the finite weight support, so the level
is required to carry weight. -/
theorem GroundCell.folded_complex_multiplier_column (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {W : Cell → ℂ} (hW : MemLp W 2 μcell)
    {t : ℕ} (ht : E.weight t ≠ 0) (i : Fin N) : MemLp
      (fun x : SectorConfig N => W (l • (x i).1)*E.cell.ψ t x) 2
        (fermionConfigMeasure (L.supercell l hl) N) := by
  let μ := fermionConfigMeasure (L.supercell l hl) N
  let φ := E.cell.ψ t
  let s (x : SectorConfig N) := l • (x i).1
  let h (y : Cell) := ‖W y‖^2
  have iw : Integrable h μcell := (memLp_two_iff_integrable_sq_norm hW.aestronglyMeasurable).mp hW
  have ip : Integrable h E.primitiveMeasure :=
    (iw.smul_measure (c:=ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top).of_measure_le_smul
      ENNReal.ofReal_ne_top (E.primitiveMeasure_le_of_ceiling cap)
  have tagged := E.folded_tag_integrable iw.1 ip i
  let p := ENNReal.ofReal (E.weight t)
  let D x := ENNReal.ofReal (‖φ x‖^2)
  have occ : Integrable (fun x => h (s x)) (p • μ.withDensity D) :=
    tagged.mono_measure (Measure.le_sum (fun j : ℕ => ENNReal.ofReal (E.weight j) •
      μ.withDensity (fun x => ENNReal.ofReal (‖E.cell.ψ j x‖^2))) t)
  have pure := (integrable_smul_measure (by exact ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (E.weight_nonneg t) (Ne.symm ht)) : p ≠ 0)
    ENNReal.ofReal_ne_top).mp occ
  have hm : AEMeasurable D μ := ((Lp.aestronglyMeasurable φ).norm.pow 2).aemeasurable.ennreal_ofReal
  have prod := (integrable_withDensity_iff_integrable_smul₀' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp pure
  have w : AEStronglyMeasurable (fun x => W (s x)) μ :=
    hW.aestronglyMeasurable.comp_quasiMeasurePreserving (tag_fold_qmp (hl:=hl) i)
  apply (memLp_two_iff_integrable_sq_norm (w.mul
    (Lp.aestronglyMeasurable φ))).mpr
  exact prod.congr (.of_forall fun x => by
    change (D x).toReal * h (s x) = ‖W (s x)*φ x‖^2
    simp only [D,ENNReal.toReal_ofReal (sq_nonneg _),h,norm_mul,mul_pow]
    rw [mul_comm])

/-- All weighted columns and tags contribute to a single folded observable, with the
inverse supercell index outside the sum (ground twin of
`GibbsCell.ensemble_folded_observable`). -/
theorem GroundCell.ensemble_folded_observable (E : GroundCell M l hl) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {h : Cell → X}
    (hm : AEStronglyMeasurable h μcell) (hi : Integrable h E.primitiveMeasure) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (E.weight t •
      ∑ i : Fin N, ∫ x, ‖E.cell.ψ t x‖^2 • h (l • (x i).1) ∂fermionConfigMeasure (L.supercell l hl) N))
      (∫ y, h y ∂E.primitiveMeasure) := by
  let μ := fermionConfigMeasure (L.supercell l hl) N
  let one (t : ℕ) := ENNReal.ofReal (E.weight t) •
      μ.withDensity (fun x => ENNReal.ofReal (‖E.cell.ψ t x‖^2))
  have occ i : HasSum (fun t => E.weight t •
      ∫ x, ‖E.cell.ψ t x‖^2 • h (l • (x i).1) ∂μ) (∫ x, h (l • (x i).1) ∂E.configurationLaw) := by
    have hsum := hasSum_integral_measure (μ:=one) (E.folded_tag_integrable hm hi i)
    apply hsum.congr_fun
    intro t
    have m : AEMeasurable (fun x => ENNReal.ofReal (‖E.cell.ψ t x‖^2)) μ :=
      ((Lp.aestronglyMeasurable (E.cell.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [show one t = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (E.weight_nonneg _),
      integral_withDensity_eq_integral_toReal_smul₀ m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [E.folded_observable_integral hm hi]
  simpa only [Finset.smul_sum] using
    (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => occ i).const_smul ((l:ℝ)^3)⁻¹

/-- The folded diagonal of an `L²` primitive multiplier times a Fourier character on the
ground ensemble (ground twin of `GibbsCell.canonical_nuclear_product_mode`). -/
theorem GroundCell.nuclear_product_mode (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {V : Cell → ℝ} (hV : MemLp V 2 μcell)
    (n : Fin 3 → ℤ) :
    let s := fun (i : Fin N) (x : SectorConfig N) => l • (x i).1
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (E.weight t •
      ∑ i : Fin N, ∫ x, ‖E.cell.ψ t x‖^2 •
        (UnitAddTorus.mFourier (-n) (s i x) * (V (s i x):ℂ)) ∂fermionConfigMeasure (L.supercell l hl) N))
      ((L.vol:ℂ)*coeff (fun y => ((V y*E.primitiveDensity y:ℝ):ℂ)) n) := by
  intro s
  let h (y : Cell) := UnitAddTorus.mFourier (-n) y * (V y:ℂ)
  have hi : Integrable h μcell := (hV.integrable (by norm_num)).ofReal.bdd_mul
    (UnitAddTorus.mFourier (-n)).continuous.aestronglyMeasurable
    (.of_forall fun x => (norm_mFourier_apply _ x).le)
  have hip : Integrable h E.primitiveMeasure :=
    (hi.smul_measure (c:=ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top).of_measure_le_smul
      ENNReal.ofReal_ne_top (E.primitiveMeasure_le_of_ceiling cap)
  have eqn := E.ensemble_folded_observable hi.1 hip
  convert eqn using 1
  rw [E.primitiveDensity_represents,
    integral_withDensity_eq_integral_toReal_smul₀ E.measurable_primitiveDensity.ennreal_ofReal.aemeasurable
      (.of_forall fun _ => ENNReal.ofReal_lt_top),cellMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (vol_pos L).le,Complex.real_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [h,Complex.ofReal_mul,Complex.real_smul,ENNReal.toReal_ofReal (show 0 ≤ E.primitiveDensity y from ENNReal.toReal_nonneg)]
  ring

/-! ## Folded multiplier columns -/

open Classical in
/-- The column `f (l • x_i) ψ_t` as an `L²` vector when the level `t` carries weight, and
zero otherwise (ground twin of `GibbsCell.foldedTestColumn`). -/
def GroundCell.foldedTestColumn (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    (t : ℕ) (i : Fin N) : SpaceSpinL2 (L.supercell l hl) N :=
  if ht : E.weight t ≠ 0 then (E.folded_complex_multiplier_column cap hf ht i).toLp _ else 0

/-- On a level carrying weight the folded test column is the pointwise product of the
multiplier at the folded tag and the column (ground twin of `GibbsCell.foldedTestColumn_ae`). -/
theorem GroundCell.foldedTestColumn_ae (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    {t : ℕ} (ht : E.weight t ≠ 0) (i : Fin N) :
    (E.foldedTestColumn cap hf t i : SectorConfig N → ℂ) =ᵐ[fermionConfigMeasure (L.supercell l hl) N]
      fun x => f (l • (x i).1)*E.cell.ψ t x := by
  rw [GroundCell.foldedTestColumn, dite_eq_left ht]
  exact (E.folded_complex_multiplier_column cap hf ht i).coeFn_toLp

/-- The weighted squared norms of the folded columns sum to the squared norm of the test
under the folded ground marginal (ground twin of `GibbsCell.folded_test_column_energy`). -/
theorem GroundCell.folded_test_column_energy (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ * (E.weight t *
      ∑ i, ‖E.foldedTestColumn cap hf t i‖^2)) (∫ y, ‖f y‖^2 ∂E.primitiveMeasure) := by
  let h (x : Cell) := ‖f x‖^2
  have ih : Integrable h μcell := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have ip : Integrable h E.primitiveMeasure :=
    (ih.smul_measure (c:=ENNReal.ofReal L.vol) ENNReal.ofReal_ne_top).of_measure_le_smul
      ENNReal.ofReal_ne_top (E.primitiveMeasure_le_of_ceiling cap)
  apply (E.ensemble_folded_observable ih.1 ip).congr_fun
  intro t
  by_cases ht : E.weight t = 0
  · simp [ht]
  change _ * (_ * _) = _ * (_ * _)
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← sector_norm_square S]
  exact integral_congr_ae ((E.foldedTestColumn_ae cap hf ht i).mono fun x hx => by
    simp only [hx,norm_mul,mul_pow,smul_eq_mul,h]
    ring)

/-! ## The weighted column space and the current representer -/

/-- The ensemble weight per primitive cell. -/
private def cweight (E : GroundCell M l hl) (t : ℕ) : ℝ :=
  ((l:ℝ)^3)⁻¹ * E.weight t

private theorem cweight_eq_zero (E : GroundCell M l hl) {t : ℕ} (ht : E.weight t = 0) :
    cweight E t = 0 := by simp [cweight, ht]

private theorem cweight_nonneg (E : GroundCell M l hl) (t : ℕ) : 0 ≤ cweight E t :=
  mul_nonneg (by positivity) (E.weight_nonneg _)

private theorem column_norm (E : GroundCell M l hl) (v : H) (t : ℕ) :
    ‖Real.sqrt (cweight E t) • v‖^2 = cweight E t * ‖v‖^2 := by
  rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (cweight_nonneg E t)]

private theorem joint_columns (E : GroundCell M l hl) (v : ℕ → Fin N → H)
    {e : ℝ} (hs : HasSum (fun t => cweight E t * ∑ i, ‖v t i‖^2) e) :
    HasSum (fun a : ℕ × Fin N => ‖Real.sqrt (cweight E a.1) • v a.1 a.2‖^2) e := by
  let c (a : ℕ × Fin N) := ‖Real.sqrt (cweight E a.1) • v a.1 a.2‖^2
  have row (t : ℕ) : (∑' i, c (t,i)) = cweight E t * ∑ i, ‖v t i‖^2 := by
    simp only [tsum_fintype,c,column_norm,Finset.mul_sum]
  have all : Summable c := (summable_prod_of_nonneg (f:=c) (fun a => sq_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, by simpa only [row] using hs.summable⟩
  exact all.hasSum_iff.mpr ((all.tsum_prod' fun _ => (hasSum_fintype _).summable).trans <| by
    simp only [row,hs.tsum_eq])

private def columns (E : GroundCell M l hl) (v : ℕ → Fin N → H) {e : ℝ}
    (hs : HasSum (fun t => cweight E t * ∑ i, ‖v t i‖^2) e) : C₂ :=
  ⟨fun a => Real.sqrt (cweight E a.1) • v a.1 a.2,
    (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
      (by simpa using (joint_columns E v hs).summable)⟩

private theorem columns_norm (E : GroundCell M l hl) (v : ℕ → Fin N → H) {e : ℝ}
    (hs : HasSum (fun t => cweight E t * ∑ i, ‖v t i‖^2) e) :
    ‖columns E v hs‖^2 = e := by
  have h : ‖columns E v hs‖^2 = ∑' a, ‖columns E v hs a‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (columns E v hs)
  exact h.trans (joint_columns E v hs).tsum_eq

private theorem multiplier_energy (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) (f : P₂) :
    HasSum (fun t => cweight E t * ∑ i, ‖E.foldedTestColumn cap (Lp.memLp f) t i‖^2)
      (∫ y, ‖f y‖^2 ∂E.primitiveMeasure) := by
  simpa only [cweight,mul_assoc] using E.folded_test_column_energy cap (Lp.memLp f)

private theorem multiplier_energy_bound (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) (f : P₂) :
    (∫ y, ‖f y‖^2 ∂E.primitiveMeasure) ≤ ((ENNReal.ofReal U).toReal * L.vol)*‖f‖^2 := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have z := integral_mono_measure (E.primitiveMeasure_le_of_ceiling cap)
    (.of_forall fun y => sq_nonneg ‖f y‖) ((h.smul_measure (c:=ENNReal.ofReal L.vol)
    ENNReal.ofReal_ne_top).smul_measure (c:=ENNReal.ofReal U) ENNReal.ofReal_ne_top)
  have n : (∫ y, ‖f y‖^2 ∂μcell) = ‖f‖^2 := calc
    _ = ∫ y, (inner ℂ (f y) (f y)).re ∂μcell :=
      integral_congr_ae (.of_forall fun _ => (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm)
    _ = (inner ℂ f f).re := integral_re (L2.integrable_inner (𝕜:=ℂ) f f)
    _ = _ := inner_self_eq_norm_sq (𝕜:=ℂ) f
  simpa only [cellMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (vol_pos L).le,n,mul_assoc] using z

/-- The folded multiplier columns of the ground ensemble as a bounded map into the Hilbert
direct sum of the columns, each weighted by the square root of its ensemble weight per
primitive cell (ground twin of `GibbsCell.foldedCurrentColumns`). -/
def GroundCell.foldedCurrentColumns (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) : P₂ →L[ℂ] C₂ := by
  let T : P₂ →ₗ[ℂ] C₂ := {
    toFun := fun f => columns E _ (multiplier_energy E cap f)
    map_add' := fun f g => by
      apply lp.ext
      funext a
      change Real.sqrt (cweight E a.1) • E.foldedTestColumn cap (Lp.memLp (f+g)) a.1 a.2 =
        Real.sqrt (cweight E a.1) • E.foldedTestColumn cap (Lp.memLp f) a.1 a.2 +
        Real.sqrt (cweight E a.1) • E.foldedTestColumn cap (Lp.memLp g) a.1 a.2
      by_cases ht : E.weight a.1 = 0
      · simp [cweight_eq_zero E ht]
      rw [← smul_add]
      apply congrArg (fun u : H => Real.sqrt (cweight E a.1) • u)
      apply Lp.ext
      have q := (tag_fold_qmp (hl:=hl) a.2).ae (Lp.coeFn_add f g)
      filter_upwards [q,E.foldedTestColumn_ae cap (Lp.memLp (f+g)) ht a.2,
        E.foldedTestColumn_ae cap (Lp.memLp f) ht a.2,E.foldedTestColumn_ae cap (Lp.memLp g) ht a.2,
        Lp.coeFn_add (E.foldedTestColumn cap (Lp.memLp f) a.1 a.2) (E.foldedTestColumn cap (Lp.memLp g) a.1 a.2)] with x h h1 h2 h3 h4
      simp only [Pi.add_apply] at *
      rw [h1,h4,h,h2,h3,add_mul]
    map_smul' := fun c f => by
      apply lp.ext
      funext a
      change Real.sqrt (cweight E a.1) • E.foldedTestColumn cap (Lp.memLp (c • f)) a.1 a.2 =
        c • (Real.sqrt (cweight E a.1) • E.foldedTestColumn cap (Lp.memLp f) a.1 a.2)
      by_cases ht : E.weight a.1 = 0
      · simp [cweight_eq_zero E ht]
      rw [smul_comm c]
      apply congrArg (fun u : H => Real.sqrt (cweight E a.1) • u)
      apply Lp.ext
      have q := (tag_fold_qmp (hl:=hl) a.2).ae (Lp.coeFn_smul c f)
      filter_upwards [q,E.foldedTestColumn_ae cap (Lp.memLp (c • f)) ht a.2,
        E.foldedTestColumn_ae cap (Lp.memLp f) ht a.2,Lp.coeFn_smul c (E.foldedTestColumn cap (Lp.memLp f) a.1 a.2)] with x h h1 h2 h3
      simp only [Pi.smul_apply,smul_eq_mul] at *
      rw [h1,h3,h,h2,mul_assoc] }
  apply T.mkContinuous (Real.sqrt ((ENNReal.ofReal U).toReal*L.vol))
  intro f
  have eqn := columns_norm E _ (multiplier_energy E cap f)
  apply le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (vol_pos L).le)]
  exact eqn.le.trans (multiplier_energy_bound E cap f)

private theorem derivative_energy (E : GroundCell M l hl) (j : Fin 3)
    (ek : Summable (fun t => E.weight t * (sectorKin S (E.cell.ψ t) (E.cell.ψ t)).re)) :
    Summable (fun t => cweight E t * ∑ i, ‖WardPilot.first S (E.cell.ψ t) i j‖^2) := by
  apply Summable.of_nonneg_of_le (fun t => mul_nonneg (cweight_nonneg E t)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _ (ek.mul_left (2*((l:ℝ)^3)⁻¹))
  intro t
  have h : (∑ i, ‖WardPilot.first S (E.cell.ψ t) i j‖^2) ≤
      ∑ i : Fin N, ∑ k : Fin 3, ‖WardPilot.first S (E.cell.ψ t) i k‖^2 := by
    exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum
      (fun k _ => sq_nonneg ‖WardPilot.first S (E.cell.ψ t) i k‖) (Finset.mem_univ j))
  rw [SharedWard.first_trace S _ (E.cell.graph t)] at h
  exact (mul_le_mul_of_nonneg_left h (cweight_nonneg E t)).trans_eq (by unfold cweight; ring)

/-- The Riesz representative of the first, unsymmetrized diagonal derivative of the ground
ensemble (ground twin of `GibbsCell.exists_folded_current_representer`). -/
theorem GroundCell.exists_folded_current_representer (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) (j : Fin 3)
    (ek : Summable (fun t => E.weight t * (sectorKin S (E.cell.ψ t) (E.cell.ψ t)).re)) :
    ∃ z : P₂, ∀ f : P₂,
      HasSum (fun t => ((((l:ℝ)^3)⁻¹ * E.weight t : ℝ):ℂ) *
        ∑ i, inner ℂ (WardPilot.first S (E.cell.ψ t) i j) (E.foldedTestColumn cap (Lp.memLp f) t i))
        (inner ℂ z f) := by
  let D t i := WardPilot.first S (E.cell.ψ t) i j
  let dd : C₂ := columns E D (derivative_energy E j ek).hasSum
  let T := E.foldedCurrentColumns cap
  let F := (innerSL ℂ dd).comp T
  refine ⟨(InnerProductSpace.toDual ℂ P₂).symm F,?_⟩
  intro f
  rw [InnerProductSpace.toDual_symm_apply]
  change HasSum _ (inner ℂ dd (T f))
  have innerSum : HasSum (fun a : ℕ × Fin N => inner ℂ (dd a) (T f a)) (inner ℂ dd (T f)) :=
    lp.hasSum_inner dd (T f)
  have both := innerSum.prod_fiberwise (fun t => hasSum_fintype (fun i : Fin N => inner ℂ (dd (t,i)) (T f (t,i))))
  apply both.congr_fun
  intro t
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let a := Real.sqrt (cweight E t)
  have sq : ((a:ℂ)*(a:ℂ)) = (cweight E t:ℂ) := by
    rw [←Complex.ofReal_mul, ←sq,Real.sq_sqrt (cweight_nonneg E t)]
  symm
  change inner ℂ (a • D t i) (a • E.foldedTestColumn cap (Lp.memLp f) t i) = _
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_left,inner_smul_right]
  change conj (a:ℂ) * ((a:ℂ) * _) = (cweight E t:ℂ) * _
  rw [Complex.conj_ofReal,←mul_assoc,sq]

/-- Fourier coefficients of the derivative of the folded ground density (ground twin of
`GibbsCell.canonical_density_derivative`). -/
theorem GroundCell.density_derivative (E : GroundCell M l hl) (m : Fin 3 → ℤ) (j : Fin 3) :
    let k := l • (-m)
    let fold : ℂ := (((l:ℝ)^3)⁻¹:ℝ)
    let D t i := WardPilot.first S (E.cell.ψ t) i j
    HasSum (fun t => fold * ((E.weight t:ℂ) *
      ∑ i, (tagCross S i k (D t i) (E.cell.ψ t) + tagCross S i k (E.cell.ψ t) (D t i))))
      ((-(I*(L.momentum 0 (-m) j:ℂ))) *
        ((L.vol:ℂ)*coeff (fun y => (E.primitiveDensity y:ℂ)) m)) := by
  intro k fold D
  let c := -(I*(L.momentum 0 (-m) j:ℂ))
  have mom : (L.supercell l hl).momentum 0 k = L.momentum 0 (-m) := folded_tag_momentum L l hl (-m)
  have sums := E.density_mode m
  apply (sums.mul_left c).congr_fun
  intro t
  have de i : tagCross S i k (D t i) (E.cell.ψ t) + tagCross S i k (E.cell.ψ t) (D t i) =
      c * tagCross S i k (E.cell.ψ t) (E.cell.ψ t) := by
    simpa only [D,c,←mom] using tag_density_derivative S i j k (E.cell.ψ t) (E.cell.graph t).memH1
  simp_rw [de,←Finset.mul_sum]
  dsimp only [fold,k]
  ring

/-! ## The folded current against `L²` tests -/

private def rowCurrent (E : GroundCell M l hl) (j : Fin 3) (t : ℕ) (i : Fin N) (f : Cell → ℂ) :=
  let D := WardPilot.first S (E.cell.ψ t) i j
  ∫ x, f (l • (x i).1) * (conj (D x)*E.cell.ψ t x + conj (E.cell.ψ t x)*D x)
    ∂fermionConfigMeasure S N

private theorem rowCurrent_inner (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) (j : Fin 3) {t : ℕ} (ht : E.weight t ≠ 0)
    (i : Fin N) (f : P₂) :
    let D := WardPilot.first S (E.cell.ψ t) i j
    rowCurrent E j t i f = inner ℂ D (E.foldedTestColumn cap (Lp.memLp f) t i) +
      inner ℂ (E.foldedTestColumn cap (Lp.memLp (star f)) t i) D := by
  intro D
  rw [L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner (𝕜:=ℂ) D _)
    (L2.integrable_inner (𝕜:=ℂ) _ D)]
  apply integral_congr_ae
  filter_upwards [E.foldedTestColumn_ae cap (Lp.memLp f) ht i,
    E.foldedTestColumn_ae cap (Lp.memLp (star f)) ht i,(tag_fold_qmp (hl:=hl) i).ae (Lp.coeFn_star f)] with x h1 h2 h3
  simp only [RCLike.inner_apply,h1,h2,h3,Pi.star_apply,Complex.star_def,map_mul,Complex.conj_conj]
  ring

private theorem current_represents (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) (j : Fin 3)
    (ek : Summable (fun t => E.weight t * (sectorKin S (E.cell.ψ t) (E.cell.ψ t)).re)) :
    ∃ J : Cell → ℂ, MemLp J 2 μcell ∧ ∀ {f : Cell → ℂ}, MemLp f 2 μcell →
      HasSum (fun t => ((((l:ℝ)^3)⁻¹ * E.weight t:ℝ):ℂ) *
        ∑ i, rowCurrent E j t i f) (∫ y, f y * J y ∂μcell) := by
  obtain ⟨z,hz⟩ := E.exists_folded_current_representer cap j ek
  let J (x : Cell) := conj (z x)+z x
  refine ⟨J,(Lp.memLp z).star.add (Lp.memLp z),?_⟩
  intro f hf
  let F := hf.toLp f
  have h := (hz F).add ((RCLike.hasSum_conj' ℂ).mpr (hz (star F)))
  have id : inner ℂ z F + conj (inner ℂ z (star F)) = ∫ y, f y * J y ∂μcell := by
    rw [inner_conj_symm,L2.inner_def,L2.inner_def,←integral_add (L2.integrable_inner (𝕜:=ℂ) z F)
      (L2.integrable_inner (𝕜:=ℂ) (star F) z)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star F,hf.coeFn_toLp] with x hx he
    simp only [RCLike.inner_apply,hx,Pi.star_apply,Complex.star_def,Complex.conj_conj,J,F] at *
    rw [he]
    ring
  rw [←id]
  apply h.congr_fun
  intro t
  by_cases ht : E.weight t = 0
  · simp [ht]
  simp only [map_mul, map_sum,Complex.conj_ofReal,inner_conj_symm,←mul_add,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [←rowCurrent_inner E cap j ht i F]
  exact integral_congr_ae (((tag_fold_qmp (hl:=hl) i).ae hf.coeFn_toLp).mono
    fun x hx => by dsimp only; rw [hx])

private theorem row_fourier (E : GroundCell M l hl) (j : Fin 3) (m : Fin 3 → ℤ) (t : ℕ) (i : Fin N) :
    let D := WardPilot.first S (E.cell.ψ t) i j
    rowCurrent E j t i (UnitAddTorus.mFourier (-m)) =
      tagCross S i (l • (-m)) D (E.cell.ψ t) + tagCross S i (l • (-m)) (E.cell.ψ t) D := by
  intro D
  rw [rowCurrent,tagCross_integral,tagCross_integral]
  let k := l • (-m)
  have hi (u v : H) : Integrable (fun x => tagMode i k x * (conj (u x)*v x)) (fermionConfigMeasure S N) := by
    have h := L2.integrable_inner (𝕜:=ℂ) (tagModeKet S i (-k) u) v
    apply h.congr
    filter_upwards [tagModeKet_ae S i (-k) u] with x hx
    simp [RCLike.inner_apply,hx,tagMode,UnitAddTorus.mFourier_neg]
    ring
  rw [←integral_add (hi D (E.cell.ψ t)) (hi (E.cell.ψ t) D)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [k,D,folded_tag_mode,mul_add]

/-- With a density ceiling and finite kinetic trace, any folded `L²` test pairs the tagged
current of the ground ensemble against the weak derivative of the folded ground density
(ground twin of `GibbsCell.folded_current_derivative`). -/
theorem GroundCell.folded_current_derivative (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) (j : Fin 3)
    (ek : Summable (fun t => E.weight t * (sectorKin S (E.cell.ψ t) (E.cell.ψ t)).re))
    (hd : MemH1 (fun x => (E.primitiveDensity x:ℂ))) {f : Cell → ℂ} (hf : MemLp f 2 μcell) :
    HasSum (fun t => ((((l:ℝ)^3)⁻¹ * E.weight t:ℝ):ℂ) * ∑ i,
      ∫ x, f (l • (x i).1) * (conj (WardPilot.first S (E.cell.ψ t) i j x)*E.cell.ψ t x +
        conj (E.cell.ψ t x)*WardPilot.first S (E.cell.ψ t) i j x) ∂fermionConfigMeasure S N)
      ((L.vol:ℂ)*(∫ y, f y * Quotient.covGrad L 0 hd j y ∂μcell)) := by
  obtain ⟨J,hJ,sums⟩ := current_represents E cap j ek
  let d := Quotient.covGrad L 0 hd j
  have hder : J =ᵐ[μcell] fun y => (L.vol:ℂ)*d y := by
    have hvec : hJ.toLp J = (L.vol:ℂ) • d := by
      apply (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr.injective
      apply lp.ext
      funext m
      let base : HilbertBasis (Fin 3 → ℤ) ℂ P₂ := UnitAddTorus.mFourierBasis
      have mult := congrArg (fun a : lp (fun _ : Fin 3 → ℤ => ℂ) 2 => a m) (base.repr.map_smul (L.vol:ℂ) d)
      apply Eq.trans _ mult.symm
      change (UnitAddTorus.mFourierBasis (d:=Fin 3)).repr (cellToLp hJ) m =
        (L.vol:ℂ)*(UnitAddTorus.mFourierBasis (d:=Fin 3)).repr d m
      rw [←coeff_eq_repr hJ, ←coeff_coeFn_eq_repr]
      let e := UnitAddTorus.mFourier (-m)
      have he : MemLp (e : Cell → ℂ) 2 μcell := e.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
      have id := (sums he).unique ((E.density_derivative m j).congr_fun (fun t => by
        simp only [e,row_fourier,Complex.ofReal_mul,mul_assoc]))
      have mom : L.momentum 0 (-m) j = - L.momentum 0 m j := by
        simp [Lattice.momentum,Matrix.mulVec,dotProduct,Finset.sum_neg_distrib]
      change (∫ y, e y*J y ∂μcell) = _
      rw [id,show d = Quotient.covGrad L 0 hd j from rfl, Quotient.coeff_covGrad,mom]
      push_cast
      ring
    exact hJ.coeFn_toLp.symm.trans (hvec ▸ Lp.coeFn_smul (L.vol:ℂ) d)
  have hs := sums hf
  convert hs using 1 <;> try rfl
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hder] with y hy
  rw [hy]
  ring

/-! ## The bare nuclear force -/

private theorem folded_inner_integrable (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U) {f : Cell → ℂ} (hf : MemLp f 2 μcell)
    {t : ℕ} (ht : E.weight t ≠ 0) (i : Fin N) (D : H) :
    let a := fun x : SectorConfig N => f (l • (x i).1)
    Integrable (fun x => a x * (conj (D x)*E.cell.ψ t x)) (fermionConfigMeasure S N) ∧
      Integrable (fun x => a x * (conj (E.cell.ψ t x)*D x)) (fermionConfigMeasure S N) := by
  intro a
  constructor
  · apply (L2.integrable_inner (𝕜:=ℂ) D (E.foldedTestColumn cap hf t i)).congr
    filter_upwards [E.foldedTestColumn_ae cap hf ht i] with x hx
    simp only [RCLike.inner_apply,hx,a]
    ring
  · have hbar : MemLp (fun x => conj (f x)) 2 μcell := hf.star
    apply (L2.integrable_inner (𝕜:=ℂ) (E.foldedTestColumn cap hbar t i) D).congr
    filter_upwards [E.foldedTestColumn_ae cap hbar ht i] with x hx
    simp only [RCLike.inner_apply,hx,a,map_mul,conj_conj]
    ring

/-- Fourier Ward readout of the positive nuclear multiplier `V` on the ground ensemble: the
density term and the term with the weak derivative of the folded ground density (ground twin
of `GibbsCell.canonical_bare_nuclear_force`). -/
theorem GroundCell.bare_nuclear_force (E : GroundCell M l hl) {U : ℝ}
    (cap : ∀ᵐ x ∂μcell, E.primitiveDensity x ≤ U)
    (ek : Summable (fun t => E.weight t * (sectorKin S (E.cell.ψ t) (E.cell.ψ t)).re))
    (hd : MemH1 (fun y => (E.primitiveDensity y:ℂ)))
    {V : Cell → ℝ} (hV : MemLp V 2 μcell) (m : Fin 3 → ℤ) (j : Fin 3) :
    let k := l • (-m)
    let a := I*(L.momentum 0 (-m) j:ℂ)
    let D t i := WardPilot.first S (E.cell.ψ t) i j
    let d := Quotient.covGrad L 0 hd j
    HasSum (fun t => ((((l:ℝ)^3)⁻¹ * E.weight t:ℝ):ℂ) *
      ∑ i : Fin N, ∫ x, (V (l • (x i).1):ℂ)*tagMode i k x*
        (a*(conj (E.cell.ψ t x)*E.cell.ψ t x) + conj (D t i x)*E.cell.ψ t x + conj (E.cell.ψ t x)*D t i x)
          ∂fermionConfigMeasure S N)
      (a*((L.vol:ℂ)*coeff (fun y => ((V y*E.primitiveDensity y:ℝ):ℂ)) m) +
        (L.vol:ℂ)*coeff (fun y => (V y:ℂ)*d y) m) := by
  intro k a D d
  let χ := UnitAddTorus.mFourier (-m)
  let f (y : Cell) := χ y*(V y:ℂ)
  have hχ : MemLp (χ : Cell → ℂ) ∞ μcell := χ.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hf : MemLp f 2 μcell := hχ.fun_mul (r:=2) hV.ofReal
  have current := E.folded_current_derivative cap j ek hd hf
  have mass := (E.nuclear_product_mode cap hV m).mul_left a
  have cid : (∫ y, f y*d y ∂μcell) = coeff (fun y => (V y:ℂ)*d y) m := by
    unfold coeff
    exact integral_congr_ae (.of_forall fun y => by dsimp only [f,χ]; ring)
  rw [←cid]
  apply (mass.add current).congr_fun
  intro t
  by_cases ht : E.weight t = 0
  · simp [ht]
  let w : ℂ := (((l:ℝ)^3)⁻¹ * E.weight t:ℝ)
  let ν := fermionConfigMeasure S N
  let s (i : Fin N) (x : SectorConfig N) := l • (x i).1
  let P (i : Fin N) (x : SectorConfig N) := ‖E.cell.ψ t x‖^2 • f (s i x)
  let J (i : Fin N) (x : SectorConfig N) := f (s i x)*(conj (D t i x)*E.cell.ψ t x+conj (E.cell.ψ t x)*D t i x)
  have ip i : Integrable (P i) ν := by
    apply (folded_inner_integrable E cap hf ht i (E.cell.ψ t)).1.congr
    filter_upwards with x
    simp only [P,s,Complex.conj_mul',Complex.real_smul,Complex.ofReal_pow]
    ring
  have ij i : Integrable (J i) ν := by
    have q := folded_inner_integrable E cap hf ht i (D t i)
    exact (q.1.add q.2).congr (.of_forall fun x => by simp only [Pi.add_apply,J,s]; ring)
  let T (i : Fin N) := ∫ x, (V (s i x):ℂ)*tagMode i k x*
    (a*(conj (E.cell.ψ t x)*E.cell.ψ t x) + conj (D t i x)*E.cell.ψ t x + conj (E.cell.ψ t x)*D t i x) ∂ν
  have scalar (i : Fin N) : T i = a*(∫ x, P i x ∂ν) + ∫ x, J i x ∂ν := by
    unfold T
    rw [←integral_const_mul,←integral_add ((ip i).const_mul a) (ij i)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    simp only [k,folded_tag_mode,s,J,P,f,χ,Complex.conj_mul',Complex.real_smul,Complex.ofReal_pow]
    ring
  change w*(∑ i, T i) = a*(((l:ℝ)^3)⁻¹ • (E.weight t • ∑ i, ∫ x, P i x ∂ν)) +
    w*∑ i, ∫ x, J i x ∂ν
  simp only [scalar,Finset.sum_add_distrib,←Finset.mul_sum,Complex.real_smul,w,Complex.ofReal_mul]
  ring

end ThermalCrystals.Ground
