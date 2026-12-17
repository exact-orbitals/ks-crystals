import ThermalCrystals.SharedWardLongMoment
import ThermalCrystals.SharedWardLongCurrent
import ThermalCrystals.SharedWardPairSplit
import ThermalCrystals.SharedWardNuclearMode

/-! # The long electron–electron pair force

The Ward row of the doubly smeared pair energy is, by
`long_electronic_current`, minus the canonical expectation of the restored
neutral field at the moving tag plus the folded smooth nuclear gradient. Summed
over the canonical levels, the restored part is a Fourier coefficient of the
force density of the folded marked law, and the nuclear part is a Fourier
coefficient of the smooth nuclear gradient times the density.
`intensive_restored_force` bounds the first in strong `L^(3/2)` with the
fourth window moment, the density ceiling and the collar field energy; the
density ceiling bounds the second. -/
noncomputable section
open MeasureTheory Set Filter Complex ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate
namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3

/-- A spatial force density identified on all measurable sets with the
marked folded law is also identified against every continuous test. -/
theorem GibbsCell.folded_mark_test (B : GibbsCell M β l hl) {mark : Fin N → SectorConfig N → Phys}
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) B.configurationLaw)
    {F : Cell → Phys} (hF : Integrable F (cellMeasure Λ))
    (pair : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw mark)
    (L : Phys →L[ℝ] ℂ) (g : C(Cell, ℂ)) :
    (∫ z, g z.1 * L z.2 ∂B.foldedMarkLaw mark) = ∫ y, g y * L (F y) ∂cellMeasure Λ := by
  let η := B.foldedMarkLaw mark
  let : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (B.foldedMarkLaw mark))
  let ν := cellMeasure Λ
  let ρ (x : Cell) := (B.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := B.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = ν.withDensity fun x => (ρ x:ℝ≥0∞) :=
    (B.foldedMarkLaw_fst hm).trans B.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (B.foldedMarkLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F' := longForceDensity η ρ (fun y => y) im
  have inF' : Integrable F' ν := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have same : F =ᵐ[ν] F' := by
    apply hF.ae_eq_of_forall_setIntegral_eq _ _ inF'
    intro s hs _
    rw [pair s hs, longForceDensity_pairing (mark := fun y : Phys => y) mρ marg im hs]
  let φ (z : Cell × Phys) : ℂ := g z.1 * L z.2
  have gb : ∀ x, ‖g x‖ ≤ ‖g‖ := g.norm_coe_le_norm
  have iφ : Integrable φ η := by
    refine (im.norm.const_mul (‖g‖ * ‖L‖)).mono'
      ((g.continuous.comp continuous_fst).mul (L.continuous.comp continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [φ, norm_mul]
    calc ‖g z.1‖ * ‖L z.2‖ ≤ ‖g‖ * (‖L‖ * ‖z.2‖) :=
          mul_le_mul (gb _) (L.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have inner (x : Cell) (hx : Integrable (fun y : Phys => y) (η.condKernel x)) :
      (∫ y, φ (x, y) ∂η.condKernel x) = g x * L (∫ y, y ∂η.condKernel x) := by
    simp only [φ]
    rw [integral_const_mul, L.integral_comp_comm hx]
  have fibers : ∀ᵐ x ∂η.fst, Integrable (fun y : Phys => y) (η.condKernel x) := by
    have dis := im
    rw [← η.disintegrate η.condKernel] at dis
    exact ((Measure.integrable_compProd_iff dis.aestronglyMeasurable).1 dis).1
  rw [← η.integral_condKernel iφ, integral_congr_ae (g := fun x => g x * L (∫ y, y ∂η.condKernel x))
    (fibers.mono fun x hx => inner x hx), marg,
    integral_withDensity_eq_integral_smul mρ]
  apply integral_congr_ae
  filter_upwards [same] with x hx
  rw [hx]
  simp only [F', longForceDensity, map_smul, NNReal.smul_def, smul_eq_mul, Complex.real_smul]
  ring

/-- Level series of a bounded continuous tagged observable of the Gibbs columns. -/
theorem GibbsCell.level_observable (B : GibbsCell M β l hl) (f : Fin N → SectorConfig N → ℂ)
    (hf : ∀ i, Integrable (f i) B.configurationLaw) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t •
      ∑ i : Fin N, ∫ x, ‖B.ψ t x‖^2 • f i x ∂fermionConfigMeasure (Λ.supercell l hl) N))
      (((l:ℝ)^3)⁻¹ • ∑ i : Fin N, ∫ x, f i x ∂B.configurationLaw) := by
  let μ := fermionConfigMeasure (Λ.supercell l hl) N
  let one (t : ℕ) := ENNReal.ofReal (canonicalGibbs B.levels t) •
      μ.withDensity (fun x => ENNReal.ofReal (‖B.ψ t x‖^2))
  have occ i : HasSum (fun t => canonicalGibbs B.levels t •
      ∫ x, ‖B.ψ t x‖^2 • f i x ∂μ) (∫ x, f i x ∂B.configurationLaw) := by
    have H := hasSum_integral_measure (μ:=one) (hf i)
    apply H.congr_fun
    intro t
    have m : AEMeasurable (fun x => ENNReal.ofReal (‖B.ψ t x‖^2)) μ :=
      ((Lp.aestronglyMeasurable (B.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [show one t = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (canonicalGibbs_pos _ _).le,
      integral_withDensity_eq_integral_toReal_smul₀ m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  simpa only [Finset.smul_sum] using
    (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => occ i).const_smul ((l:ℝ)^3)⁻¹

/-- The restored-field part of the long Ward rows, summed over the levels, is a
Fourier coefficient of the spatial restored force. -/
theorem GibbsCell.restored_force_mode (B : GibbsCell M β l hl) (η : NeutralSmear)
    {F : Cell → Phys} (hF : Integrable F (cellMeasure Λ))
    (pair : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw (B.restoredFieldMark η))
    (m : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t •
      ∑ i : Fin N, ∫ x, ‖B.ψ t x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
        ((B.restoredFieldMark η i x j : ℝ) : ℂ)) ∂fermionConfigMeasure (Λ.supercell l hl) N))
      ((Λ.vol:ℂ) * coeff (fun y => ((F y j : ℝ) : ℂ)) m) := by
  let mark := B.restoredFieldMark η
  have c := B.continuous_restoredFieldMark η
  have hm : ∀ i, Measurable (mark i) := fun i => (c i).measurable
  have mi : ∀ i, Integrable (mark i) B.configurationLaw :=
    fun i => (c i).integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : Phys →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  let g : C(Cell, ℂ) := UnitAddTorus.mFourier (-m)
  let f (i : Fin N) (x : SectorConfig N) : ℂ := g (l • (x i).1) * L (mark i x)
  have fc i : Continuous (f i) :=
    (g.continuous.comp (by fun_prop)).mul (L.continuous.comp (c i))
  have hf i : Integrable (f i) B.configurationLaw :=
    (fc i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have series := B.level_observable f hf
  let φ (z : Cell × Phys) : ℂ := g z.1 * L z.2
  have obs := B.foldedMarkLaw_observable hm (f := φ)
    ((g.continuous.comp continuous_fst).mul (L.continuous.comp continuous_snd)).stronglyMeasurable hf
  have test := B.folded_mark_test hm mi hF pair L g
  have val : ((Λ.vol:ℂ) * coeff (fun y => ((F y j : ℝ) : ℂ)) m) =
      ((l:ℝ)^3)⁻¹ • ∑ i : Fin N, ∫ x, f i x ∂B.configurationLaw := by
    calc _ = ∫ y, g y * L (F y) ∂cellMeasure Λ := by
          rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,
            Complex.real_smul]
          rfl
      _ = ∫ z, φ z ∂B.foldedMarkLaw mark := test.symm
      _ = _ := obs.2
  rw [val]
  exact series

/-- Each long Ward row is minus the restored-field term minus the folded smooth
nuclear term, in the level-observable form. -/
theorem GibbsCell.long_row_eq (B : GibbsCell M β l hl) (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) {H : Cell → ℝ} (hH : IsPeriodicGreen Λ H)
    (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    let μ := fermionConfigMeasure (Λ.supercell l hl) N
    let V := fun y => smoothNuclearGradient M H η hr y j
    B.wardLevelRow m j t (fun _ => electronPairEnergy M l (symmetricSmearPair (Λ.supercell l hl) B.green η)) =
      -(((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t •
          ∑ i : Fin N, ∫ x, ‖B.ψ t x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
            ((B.restoredFieldMark η i x j : ℝ) : ℂ)) ∂μ) +
        ((l:ℝ)^3)⁻¹ • (canonicalGibbs B.levels t •
          ∑ i : Fin N, ∫ x, ‖B.ψ t x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
            (V (l • (x i).1) : ℂ)) ∂μ)) := by
  intro μ V
  let S := Λ.supercell l hl
  let u := B.ψ t
  have hu2 : Integrable (fun x => ‖u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have cR := B.continuous_restoredFieldMark η
  have cV : Continuous V :=
    (EuclideanSpace.proj j).continuous.comp (continuous_smoothNuclearGradient M hH η hr)
  have bdd (w : SectorConfig N → ℂ) (hw : Continuous w) :
      Integrable (fun x => ‖u x‖^2 • w x) μ := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
    simp only [Complex.real_smul]
    exact (hu2.ofReal.mul_bdd (c := C) hw.aestronglyMeasurable
      (ae_of_all _ fun x => hC x (mem_univ x)))
  have mom : ((Λ.supercell l hl).momentum 0 (l • (-m)) j : ℂ) = (Λ.momentum 0 (-m) j : ℂ) := by
    rw [folded_tag_momentum Λ l hl (-m)]
  have each (i : Fin N) :
      (∫ x, ((electronPairEnergy M l (symmetricSmearPair S B.green η) x : ℝ) : ℂ) *
          tagMode i (l • (-m)) x * (I*(Λ.momentum 0 (-m) j:ℂ)*(conj (u x)*u x) +
          conj (WardPilot.first S u i j x)*u x + conj (u x)*WardPilot.first S u i j x) ∂μ) =
        -((∫ x, ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
            ((B.restoredFieldMark η i x j : ℝ) : ℂ)) ∂μ) +
          ∫ x, ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) * (V (l • (x i).1) : ℂ)) ∂μ) := by
    have e := B.long_electronic_current η hr hH i j (l • (-m)) t
    dsimp only at e
    rw [mom] at e
    have fold : Continuous fun x : SectorConfig N => l • (x i).1 := by fun_prop
    have iR : Integrable (fun x => ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
        ((B.restoredFieldMark η i x j : ℝ) : ℂ))) μ :=
      bdd _ ((UnitAddTorus.mFourier (-m)).continuous.comp fold |>.mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp (cR i))))
    have iV : Integrable (fun x => ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
        (V (l • (x i).1) : ℂ))) μ :=
      bdd _ ((UnitAddTorus.mFourier (-m)).continuous.comp fold |>.mul
      (Complex.continuous_ofReal.comp (cV.comp fold)))
    rw [← integral_add iR iV]
    refine e.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_)))
    simp only [tagMode, ← cell_character_fold, smul_neg, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_pow, V]
    rw [Complex.conj_mul']
    change _ = ((‖(B.ψ t) x‖ : ℂ))^2 * _ + ((‖(B.ψ t) x‖ : ℂ))^2 * _
    ring
  simp only [GibbsCell.wardLevelRow]
  rw [Finset.sum_congr rfl fun i _ => each i]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring

/-- Strong `L^(3/2)` membership and norm from the integral of the `3/2` power. -/
theorem lpNorm_three_halves_le {f : Cell → ℂ} (hf : AEStronglyMeasurable f μcell) {C : ℝ}
    (hi : Integrable (fun y => ‖f y‖^(3/2:ℝ)) μcell) (h : (∫ y, ‖f y‖^(3/2:ℝ) ∂μcell) ≤ C) :
    MemLp f p₀ μcell ∧ lpNorm f p₀ μcell ≤ C^(2/3:ℝ) := by
  have t : (ENNReal.ofReal (3/2:ℝ)).toReal = 3/2 := ENNReal.toReal_ofReal (by norm_num)
  refine ⟨(integrable_norm_rpow_iff hf (by simp) (by simp)).1 (by rwa [t]), ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf, t,
    show (3/2:ℝ)⁻¹ = 2/3 by norm_num]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h (by norm_num)

/-- The long Ward rows of one Gibbs cell, summed over the levels, are minus the
Fourier coefficients of the restored force plus the smooth nuclear force density. -/
theorem GibbsCell.long_pair_mode (B : GibbsCell M β l hl) (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) {H : Cell → ℝ} (hH : IsPeriodicGreen Λ H)
    {F : Cell → Phys} (hF : Integrable F (cellMeasure Λ))
    (pair : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw (B.restoredFieldMark η))
    {U : ℝ} (cap : ∀ᵐ y ∂μcell, B.primitiveDensity y ≤ U) (m : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => B.wardLevelRow m j t
        (fun _ => electronPairEnergy M l (symmetricSmearPair (Λ.supercell l hl) B.green η)))
      (-((Λ.vol:ℂ) * coeff (fun y => ((F y j : ℝ) : ℂ) +
        ((smoothNuclearGradient M H η hr y j * B.primitiveDensity y : ℝ) : ℂ)) m)) := by
  let V := fun y => smoothNuclearGradient M H η hr y j
  have cV : Continuous V :=
    (EuclideanSpace.proj j).continuous.comp (continuous_smoothNuclearGradient M hH η hr)
  have hV : MemLp V 2 μcell := cV.memLp_of_hasCompactSupport (.of_compactSpace _)
  have restored := B.restored_force_mode η hF pair m j
  have nuclear := B.canonical_nuclear_product_mode cap hV m
  have total := (restored.add nuclear).neg
  have hFj : Integrable (fun y => ((F y j : ℝ) : ℂ)) μcell := by
    have h1 : Integrable F μcell := hF.of_measure_le_smul (c := (ENNReal.ofReal Λ.vol)⁻¹)
      (ENNReal.inv_ne_top.mpr (by simpa using vol_pos Λ)) (by
        rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel (by simpa using vol_pos Λ) (by simp), one_smul])
    exact (((EuclideanSpace.proj j : Phys →L[ℝ] ℝ)).integrable_comp h1).ofReal
  have hVρ : Integrable (fun y => ((V y * B.primitiveDensity y : ℝ) : ℂ)) μcell := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cV.continuousOn
    have ρi : Integrable B.primitiveDensity μcell := by
      refine Integrable.of_bound (C := max U 0) B.measurable_primitiveDensity.aestronglyMeasurable ?_
      filter_upwards [cap] with y hy
      rw [Real.norm_of_nonneg (show 0 ≤ B.primitiveDensity y from ENNReal.toReal_nonneg)]
      exact hy.trans (le_max_left _ _)
    exact (ρi.bdd_mul (c := C) cV.aestronglyMeasurable (ae_of_all _ fun y => hC y (mem_univ y))).ofReal
  rw [Quotient.coeff_add_integrable hFj hVρ, mul_add]
  refine total.congr_fun fun t => ?_
  rw [B.long_row_eq η hr hH m j t]

end ThermalCrystals.PhysicalBoundary

namespace ThermalCrystals.PhysicalBoundary
open SharedWard
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)

/-- **The long pair force.** For a smear of radius `a`, the uniform collar field
energy, the intensive Hessian (density ceiling) and a uniform exponential
moment of the ball count at radius `a` give the uniform long pair force. -/
theorem uniformLongPairForce_of_collar {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (η : NeutralSmear) {a : ℝ} (ha : GreenSmear a η.profile)
    (collar : UniformGibbsCollarEnergy Λ M β η (Metric.closedBall 0 (2*a)))
    (hessian : UniformTaggedHessian Λ M β) {c E : ℝ} (hc : 0 < c)
    (count : ∀ l (hl : 1 ≤ l) (B : GibbsCell M β l hl) (z : Phys),
      (∫ x, Real.exp (c * (taggedCount (N := M.q*l^3)
        (radialCoreBall (Λ.supercell l hl) z a) x)^(5/4:ℝ)) ∂B.configurationLaw) ≤ E) :
    UniformLongPairForce Λ M β η := by
  have : IsFiniteMeasure (cellMeasure Λ) := ⟨by
    rw [cellMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨U,_,reg⟩ := folded_density_of_intensive_hessian Λ M H
  let U' := max U 0
  obtain ⟨Mη,hMη⟩ := η.smooth.continuous.bddAbove_range_of_hasCompactSupport η.compact
  have hM : ∀ v, η.profile v ≤ Mη := fun v => hMη ⟨v, rfl⟩
  let A := Mη^4 * ((Nat.factorial 4 * Real.exp (2*c) / c^4) * E)
  obtain ⟨C,restored⟩ := intensive_restored_force η ha collar A.toNNReal U'.toNNReal
  obtain ⟨Gp,hGp,_⟩ := periodicGreen_exists Λ
  have cN := continuous_smoothNuclearGradient M hGp η ha
  obtain ⟨Vm,hVm⟩ := isCompact_univ.exists_bound_of_continuousOn cN.continuousOn
  obtain ⟨l₀,chart⟩ := SharedWard.eventual_collision_chart Λ ha.radius_pos.le
  let bF := (C / Λ.vol)^(2/3:ℝ)
  let bV := ((Vm * U')^(3/2:ℝ))^(2/3:ℝ)
  refine ⟨3*(bF + bV), (hH.and (eventually_ge_atTop l₀)).mono fun l h hl B => ?_⟩
  obtain ⟨summ,bd⟩ := h.1 hl B
  obtain ⟨D,_,ae,bound,_⟩ := reg B summ bd
  have cap : ∀ᵐ y ∂μcell, B.primitiveDensity y ≤ U :=
    ae.mono fun x hx => hx ▸ (le_abs_self _).trans (bound x)
  have cap' : ∀ᵐ y ∂cellMeasure Λ, B.primitiveDensity y ≤ (U'.toNNReal:ℝ) := by
    refine Measure.smul_absolutelyContinuous.ae_le (cap.mono fun y hy => ?_)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact hy.trans (le_max_left _ _)
  have moment (p : Cell) : (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂B.configurationLaw) ≤
      (A.toNNReal : ℝ) :=
    (B.smearWindow_fourth_moment η ha le_rfl _ (chart l h.2 hl) hM hc (count l hl B) p).trans
      (Real.le_coe_toNNReal A)
  obtain ⟨F,rest⟩ := restored l hl B moment cap'
  have hFm : MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) := rest.1
  have hFC := rest.2.1
  have pairF := rest.2.2
  have hFi : Integrable F (cellMeasure Λ) := hFm.integrable (by norm_num)
  have hF32 : Integrable (fun y => ‖F y‖^(3/2:ℝ)) μcell := by
    have h1 := hFm.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1.of_measure_le_smul (c := (ENNReal.ofReal Λ.vol)⁻¹)
      (ENNReal.inv_ne_top.mpr (by simpa using vol_pos Λ)) (by
        rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel (by simpa using vol_pos Λ) (by simp), one_smul])
  have hFμ : (∫ y, ‖F y‖^(3/2:ℝ) ∂μcell) ≤ C / Λ.vol := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le, smul_eq_mul] at hFC
    rw [le_div_iff₀ (vol_pos Λ)]
    linarith
  let V (j : Fin 3) (y : Cell) := smoothNuclearGradient M Gp η ha y j
  have parts (j : Fin 3) :
      MemLp (fun y => ((F y j : ℝ) : ℂ)) p₀ μcell ∧ lpNorm (fun y => ((F y j : ℝ) : ℂ)) p₀ μcell ≤ bF ∧
      MemLp (fun y => ((V j y * B.primitiveDensity y : ℝ) : ℂ)) p₀ μcell ∧
      lpNorm (fun y => ((V j y * B.primitiveDensity y : ℝ) : ℂ)) p₀ μcell ≤ bV := by
    have comp (y : Cell) : ‖((F y j : ℝ) : ℂ)‖ ≤ ‖F y‖ := by
      rw [Complex.norm_real]
      exact PiLp.norm_apply_le (F y) j
    have mF : AEStronglyMeasurable (fun y => ((F y j : ℝ) : ℂ)) μcell := by
      have h1 : AEStronglyMeasurable F μcell := hFm.aestronglyMeasurable.mono_ac
        (Measure.absolutelyContinuous_smul (by simpa using vol_pos Λ))
      exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).comp_aestronglyMeasurable h1
    have pF := lpNorm_three_halves_le mF
      (hF32.mono' (mF.norm.aemeasurable.pow_const (3/2:ℝ)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (norm_nonneg _) (comp y) (by norm_num)))
      ((integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) hF32
        (ae_of_all _ fun y => Real.rpow_le_rpow (norm_nonneg _) (comp y) (by norm_num))).trans hFμ)
    let f (y : Cell) : ℂ := ((V j y * B.primitiveDensity y : ℝ) : ℂ)
    have mV : AEStronglyMeasurable f μcell :=
      (Complex.measurable_ofReal.comp
        ((((EuclideanSpace.proj j).continuous.comp cN).measurable).mul
          B.measurable_primitiveDensity)).aestronglyMeasurable
    have fb : ∀ᵐ y ∂μcell, ‖f y‖^(3/2:ℝ) ≤ (Vm * U')^(3/2:ℝ) := by
      filter_upwards [cap] with y hy
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ B.primitiveDensity y from ENNReal.toReal_nonneg)]
      have v1 : |V j y| ≤ Vm :=
        (PiLp.norm_apply_le (smoothNuclearGradient M Gp η ha y) j).trans (hVm y (mem_univ y))
      exact mul_le_mul v1 (hy.trans (le_max_left _ _)) ENNReal.toReal_nonneg ((abs_nonneg _).trans v1)
    have fi : Integrable (fun y => ‖f y‖^(3/2:ℝ)) μcell :=
      Integrable.of_bound (mV.norm.aemeasurable.pow_const _).aestronglyMeasurable _
        (fb.mono fun y hy => by rwa [Real.norm_of_nonneg (by positivity)])
    have pV := lpNorm_three_halves_le (C := (Vm * U')^(3/2:ℝ)) mV fi ((integral_mono_ae fi (integrable_const _) fb).trans
      (by simp))
    exact ⟨pF.1, pF.2, pV.1, pV.2⟩
  refine ⟨fun j y => ((F y j : ℝ) : ℂ) + ((V j y * B.primitiveDensity y : ℝ) : ℂ),
    fun j => (parts j).1.add (parts j).2.2.1, ?_, fun m _ j => B.long_pair_mode η ha hGp hFi pairF cap m j⟩
  calc _ ≤ ∑ j : Fin 3, (bF + bV) := Finset.sum_le_sum fun j _ =>
        (lpNorm_add_le (parts j).1 (by norm_num)).trans (add_le_add (parts j).2.1 (parts j).2.2.2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

end ThermalCrystals.PhysicalBoundary
