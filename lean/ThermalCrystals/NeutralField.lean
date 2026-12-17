import ThermalCrystals.PeriodicGreenSymbol
import ThermalCrystals.Smooth
import ThermalCrystals.WeakDensityFloor
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Smeared signed configurations in physical volume. The lattice parameter below is the physical supercell lattice. -/

open MeasureTheory Filter Set Topology Metric
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace ThermalCrystals

private abbrev Reduced := Fin 3 → ℝ
private abbrev IntegerCoord := Fin 3 → ℤ

private def integerCoord (m : IntegerCoord) : Reduced := fun i => (m i : ℝ)

private theorem toCell_add (x y : Reduced) : toCell (x + y) = toCell x + toCell y := by
  funext i
  exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

private theorem toCell_sub (x y : Reduced) : toCell (x - y) = toCell x - toCell y := by
  funext i
  exact AddCircle.coe_sub (1 : ℝ) (x i) (y i)

private theorem toCell_quotient : IsOpenQuotientMap toCell := by
  change IsOpenQuotientMap (Pi.map fun _ : Fin 3 => ((↑) : ℝ → UnitAddCircle))
  exact IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

private def cellRepresentative (θ : Cell) : Reduced := toCell_quotient.surjective θ |>.choose

private theorem toCell_representative (θ : Cell) : toCell (cellRepresentative θ) = θ :=
  toCell_quotient.surjective θ |>.choose_spec

private theorem toCell_eq_integer_shift {x y : Reduced} (h : toCell x = toCell y) :
    ∃ m : IntegerCoord, x = y + integerCoord m := by
  have hcoord (i : Fin 3) : ∃ m : ℤ, (m : ℝ) = x i - y i := by
    have hz : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      have hi : ((x i : ℝ) : UnitAddCircle) = (y i : UnitAddCircle) := congrFun h i
      rw [AddCircle.coe_sub, hi, sub_self]
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  choose m hm using hcoord
  refine ⟨m, funext fun i => ?_⟩
  change x i = y i + (m i : ℝ)
  linarith [hm i]

private def translateSum (f : Reduced → ℝ) (x : Reduced) : ℝ :=
  ∑' m : IntegerCoord, f (x + integerCoord m)

private theorem translateSum_shift (f : Reduced → ℝ) (x : Reduced) (n : IntegerCoord) :
    translateSum f (x + integerCoord n) = translateSum f x := by
  unfold translateSum
  rw [← (Equiv.addLeft n).tsum_eq (fun m : IntegerCoord => f (x + integerCoord m))]
  apply tsum_congr
  intro m
  congr 1
  ext i
  change x i + (n i : ℝ) + (m i : ℝ) = x i + ((n i + m i : ℤ) : ℝ)
  push_cast
  ring

/-- Periodization of a function written in the reduced coordinates of a cell.
For a compactly supported function the series is locally finite. -/
def periodizedSmear (S : Lattice) (η : Phys → ℝ) (θ : Cell) : ℝ :=
  translateSum (η ∘ fromCoord S) (cellRepresentative θ)

theorem periodizedSmear_toCell (S : Lattice) (η : Phys → ℝ) (x : Reduced) :
    periodizedSmear S η (toCell x) = ∑' m : IntegerCoord, η (fromCoord S (x + integerCoord m)) := by
  obtain ⟨m, hm⟩ := toCell_eq_integer_shift (toCell_representative (toCell x))
  unfold periodizedSmear
  rw [hm, translateSum_shift]
  rfl

private theorem translateSum_bounded_support {f : Reduced → ℝ} (hf : HasCompactSupport f)
    (R : ℝ) :
    ∃ F : Finset IntegerCoord, ∀ x : Reduced, ‖x‖ ≤ R →
      ∀ m ∉ F, f (x + integerCoord m) = 0 := by
  obtain ⟨C, hC⟩ := hf.isBounded.subset_closedBall (0 : Reduced)
  obtain ⟨M, hM⟩ := exists_int_gt (C + R)
  refine ⟨Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-M) M), fun x hx m hm => ?_⟩
  by_contra! hn
  apply hm
  have hsum : ‖x + integerCoord m‖ ≤ C := by
    simpa only [mem_closedBall, dist_zero_right] using hC (subset_tsupport f hn)
  have hiNorm : ‖integerCoord m‖ ≤ C + R := by
    calc
      _ = ‖(x + integerCoord m) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + integerCoord m‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  apply Fintype.mem_piFinset.mpr
  intro i
  have habs : |(m i : ℝ)| ≤ C + R :=
    (by simpa only [integerCoord, Real.norm_eq_abs] using norm_le_pi_norm (integerCoord m) i :
      |(m i : ℝ)| ≤ ‖integerCoord m‖).trans hiNorm
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · exact_mod_cast (show -(M : ℝ) ≤ (m i : ℝ) by linarith [(abs_le.mp habs).1])
  · exact_mod_cast (show (m i : ℝ) ≤ (M : ℝ) by linarith [(abs_le.mp habs).2])

private theorem translateSum_smooth {f : Reduced → ℝ} (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) : ContDiff ℝ ∞ (translateSum f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨F, hF⟩ := translateSum_bounded_support hc (‖x‖ + 1)
  have hsF : ContDiff ℝ ∞ (fun y : Reduced => ∑ m ∈ F, f (y + integerCoord m)) :=
    ContDiff.sum fun m _ => hs.comp (contDiff_id.add contDiff_const)
  apply hsF.contDiffAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ y : Reduced in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖x‖)
  filter_upwards [hnear] with y hy
  exact tsum_eq_sum (hF y hy.le)

private theorem cellCube_zero_norm {x : Reduced} (hx : x ∈ cellCube 0) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro i
  have hi : 0 < x i ∧ x i ≤ 1 := by simpa [cellCube] using hx i
  simpa only [Real.norm_of_nonneg hi.1.le] using hi.2

private theorem cellCube_translate_preimage (m : IntegerCoord) :
    (fun x : Reduced => x + integerCoord m) ⁻¹' cellCube m = cellCube 0 := by
  ext x
  simp only [mem_preimage, cellCube, mem_ofPred_eq, Pi.add_apply, integerCoord,
    Pi.zero_apply, Int.cast_zero, zero_add, mem_Ioc]
  exact forall_congr' fun i => by constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem integral_translateSum {f : Reduced → ℝ} (hint : Integrable f volume)
    (hc : HasCompactSupport f) :
    (∫ x in cellCube 0, translateSum f x) = ∫ x, f x := by
  classical
  obtain ⟨F, hF⟩ := translateSum_bounded_support hc 1
  have ha (m : IntegerCoord) :
      (∫ x in cellCube 0, f (x + integerCoord m)) = ∫ x in cellCube m, f x := by
    rw [← cellCube_translate_preimage m]
    exact (measurePreserving_add_right volume (integerCoord m)).setIntegral_preimage_emb
      (Homeomorph.addRight (integerCoord m)).measurableEmbedding f _
  have hcover : (⋃ m : IntegerCoord, cellCube m) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => ⌈x i⌉ - 1, fun i => ?_⟩
    constructor
    · push_cast
      linarith [Int.ceil_lt_add_one (x i)]
    · push_cast
      linarith [Int.le_ceil (x i)]
  have hpair : Pairwise (fun m n : IntegerCoord => Disjoint (cellCube m) (cellCube n)) := by
    intro m n hmn
    rw [Set.disjoint_iff]
    rintro x ⟨hm, hn⟩
    apply hmn
    funext i
    have h₁ : (m i : ℝ) < (n i : ℝ) + 1 := (hm i).1.trans_le (hn i).2
    have h₂ : (n i : ℝ) < (m i : ℝ) + 1 := (hn i).1.trans_le (hm i).2
    have hi₁ : m i < n i + 1 := by exact_mod_cast h₁
    have hi₂ : n i < m i + 1 := by exact_mod_cast h₂
    exact le_antisymm (by omega) (by omega)
  calc
    _ = ∫ x in cellCube 0, ∑ m ∈ F, f (x + integerCoord m) := by
      apply setIntegral_congr_fun (measurableSet_cellCube 0)
      intro x hx
      exact tsum_eq_sum (hF x (cellCube_zero_norm hx))
    _ = ∑ m ∈ F, ∫ x in cellCube m, f x := by
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun m _ => ha m
      · intro m _
        exact ((measurePreserving_add_right volume (integerCoord m)).integrable_comp_of_integrable hint).integrableOn
    _ = ∑' m, ∫ x in cellCube m, f x := by
      symm
      apply tsum_eq_sum
      intro m hm
      rw [← ha]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hF x (cellCube_zero_norm hx) m hm
    _ = _ := by
      rw [← integral_iUnion measurableSet_cellCube hpair hint.integrableOn, hcover, Measure.restrict_univ]

private def fromCoordLinear (S : Lattice) : Reduced →L[ℝ] Phys :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (Matrix.toLin' S.A).toContinuousLinearMap

private def coordHomeomorph (S : Lattice) : Reduced ≃ₜ Phys where
  toFun := fromCoord S
  invFun := toCoord S
  left_inv := toCoord_fromCoord S
  right_inv := fromCoord_toCoord S
  continuous_toFun := continuous_fromCoord S
  continuous_invFun :=
    (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous

theorem periodizedSmear_smooth (S : Lattice) {η : Phys → ℝ} (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) : IsSmoothCell (periodizedSmear S η) := by
  change ContDiff ℝ ∞ (fun x : Reduced => periodizedSmear S η (toCell x))
  simp_rw [periodizedSmear_toCell]
  exact translateSum_smooth (hη.comp (fromCoordLinear S).contDiff)
    (hc.comp_homeomorph (coordHomeomorph S))

private theorem integral_cellMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Lattice) (f : Cell → E) :
    (∫ x, f x ∂cellMeasure S) = S.vol • (∫ x, f x ∂μcell) := by
  rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ S.vol from abs_nonneg _)]

/-- Unfold a compactly supported physically integrable function over the supercell. -/
theorem integral_periodized_of_integrable (S : Lattice) {η : Phys → ℝ}
    (hi : Integrable η volume) (hc : HasCompactSupport η)
    (hmeas : AEStronglyMeasurable (periodizedSmear S η) μcell) :
    (∫ θ, periodizedSmear S η θ ∂cellMeasure S) = ∫ x, η x := by
  rw [integral_cellMeasure]
  have hmp := measurePreserving_toCell_cellCube (0 : IntegerCoord)
  have hmap := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hmeas : AEStronglyMeasurable (periodizedSmear S η)
      (Measure.map toCell (volume.restrict (cellCube 0))))
  rw [hmp.map_eq] at hmap
  rw [hmap]
  change S.vol • (∫ x in cellCube 0, periodizedSmear S η (toCell x)) = _
  simp_rw [periodizedSmear_toCell]
  change S.vol • (∫ x in cellCube 0, translateSum (η ∘ fromCoord S) x) = _
  have hiMap : Integrable η (Measure.map (fromCoord S) volume) := by
    rw [map_fromCoord_volume]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  rw [integral_translateSum (hiMap.comp_measurable (continuous_fromCoord S).measurable)
    (hc.comp_homeomorph (coordHomeomorph S))]
  rw [show (η ∘ fromCoord S) = (fun x => η (fromCoord S x)) from rfl,
    ← integral_map (continuous_fromCoord S).measurable.aemeasurable hiMap.aestronglyMeasurable,
    map_fromCoord_volume, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
  have hv : S.vol ≠ 0 := abs_ne_zero.mpr S.det_ne_zero
  change S.vol * (S.vol⁻¹ * (∫ x, η x)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul]

theorem periodizedSmear_mass (S : Lattice) {η : Phys → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    (∫ θ, periodizedSmear S η θ ∂cellMeasure S) = ∫ x, η x :=
  integral_periodized_of_integrable S (hη.continuous.integrable_of_hasCompactSupport hc) hc
    (continuous_of_isSmoothCell (periodizedSmear_smooth S hη hc)).aestronglyMeasurable

/-- A smooth, nonnegative, compactly supported radial smear of physical unit mass. -/
structure NeutralSmear where
  profile : Phys → ℝ
  smooth : ContDiff ℝ ∞ profile
  compact : HasCompactSupport profile
  nonneg : ∀ x, 0 ≤ profile x
  radial : ∀ x y, ‖x‖ = ‖y‖ → profile x = profile y
  mass : (∫ x, profile x) = 1

theorem NeutralSmear.even (η : NeutralSmear) (x : Phys) : η.profile (-x) = η.profile x :=
  η.radial _ _ (norm_neg x)

/-- Charge density of a finite signed configuration in reduced cell coordinates. -/
def smearedCharge (S : Lattice) (η : NeutralSmear) (X : List (ℝ × Cell)) (θ : Cell) : ℝ :=
  (X.map fun q => q.1 * periodizedSmear S η.profile (θ - q.2)).sum

theorem smearedCharge_append (S : Lattice) (η : NeutralSmear) (X Y : List (ℝ × Cell)) :
    smearedCharge S η (X ++ Y) = smearedCharge S η X + smearedCharge S η Y := by
  funext θ
  simp [smearedCharge]

private theorem isSmoothCell_sub_const {f : Cell → ℝ} (hf : IsSmoothCell f) (a : Cell) :
    IsSmoothCell (fun θ => f (θ - a)) := by
  change ContDiff ℝ ∞ (fun x : Reduced => f (toCell x - a))
  rw [← toCell_representative a]
  simp_rw [← toCell_sub]
  exact hf.comp (contDiff_id.sub contDiff_const)

theorem smearedCharge_smooth (S : Lattice) (η : NeutralSmear) (X : List (ℝ × Cell)) :
    IsSmoothCell (smearedCharge S η X) := by
  induction X with
  | nil => exact contDiff_const
  | cons q X ih =>
    exact isSmoothCell_add (isSmoothCell_mul (contDiff_const (c := q.1))
      (isSmoothCell_sub_const (periodizedSmear_smooth S η.smooth η.compact) q.2)) ih

theorem smearedCharge_integral (S : Lattice) (η : NeutralSmear) (X : List (ℝ × Cell)) :
    (∫ θ, smearedCharge S η X θ ∂cellMeasure S) = (X.map Prod.fst).sum := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  have hshift (a : Cell) :
      (∫ θ, periodizedSmear S η.profile (θ - a) ∂cellMeasure S) = 1 := by
    rw [integral_cellMeasure, integral_sub_right_eq_self,
      ← integral_cellMeasure, periodizedSmear_mass S η.smooth η.compact, η.mass]
  induction X with
  | nil => simp [smearedCharge]
  | cons q X ih =>
    have hhead : Integrable (fun θ => periodizedSmear S η.profile (θ - q.2)) (cellMeasure S) :=
      (continuous_of_isSmoothCell
        (isSmoothCell_sub_const (periodizedSmear_smooth S η.smooth η.compact) q.2))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have htail : Integrable (smearedCharge S η X) (cellMeasure S) :=
      (continuous_of_isSmoothCell (smearedCharge_smooth S η X)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    change (∫ θ, q.1 * periodizedSmear S η.profile (θ - q.2) + smearedCharge S η X θ
      ∂cellMeasure S) = q.1 + (X.map Prod.fst).sum
    rw [integral_add (hhead.const_mul q.1) htail, integral_const_mul, hshift, mul_one, ih]

theorem smearedCharge_integral_eq_zero (S : Lattice) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (hX : (X.map Prod.fst).sum = 0) :
    (∫ θ, smearedCharge S η X θ ∂cellMeasure S) = 0 := by
  rw [smearedCharge_integral, hX]

/-- Periodic convolution with the Green kernel, using physical cell volume. -/
def smearedPotential (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (θ : Cell) : ℝ :=
  ∫ y, G y * smearedCharge S η X (θ - y) ∂cellMeasure S

private theorem continuous_integrable_mul {f : Cell → ℝ} (hf : Continuous f)
    {μ : Measure Cell} {G : Cell → ℝ} (hG : Integrable G μ) :
    Integrable (fun y => G y * f y) μ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hG.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall fun x => hM x (mem_univ x))

private theorem integrable_cellMeasure {S : Lattice} {G : Cell → ℝ} (hG : Integrable G μcell) :
    Integrable G (cellMeasure S) :=
  hG.smul_measure ENNReal.ofReal_ne_top

theorem smearedPotential_append (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X Y : List (ℝ × Cell)) :
    smearedPotential S G η (X ++ Y) = smearedPotential S G η X + smearedPotential S G η Y := by
  funext θ
  have hi (Z : List (ℝ × Cell)) :
      Integrable (fun y => G y * smearedCharge S η Z (θ - y)) (cellMeasure S) :=
    continuous_integrable_mul
      ((continuous_of_isSmoothCell (smearedCharge_smooth S η Z)).comp (continuous_const.sub continuous_id))
      (integrable_cellMeasure hG.1)
  simp only [smearedPotential, smearedCharge_append, Pi.add_apply, mul_add]
  exact integral_add (hi X) (hi Y)

theorem smearedPotential_mean_zero (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    (∫ θ, smearedPotential S G η X θ ∂cellMeasure S) = 0 := by
  let _ : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
  let f := smearedCharge S η X
  have hf := continuous_of_isSmoothCell (smearedCharge_smooth S η X)
  have hC : Continuous (fun z : Cell × Cell => f (z.1 - z.2)) :=
    hf.comp (continuous_fst.sub continuous_snd)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hC.continuousOn
  have hi : Integrable (fun z : Cell × Cell => G z.2 * f (z.1 - z.2)) (μcell.prod μcell) :=
    (hG.1.comp_snd μcell).mul_bdd hC.aestronglyMeasurable (Eventually.of_forall fun z => hM z (mem_univ z))
  have hSwap : (∫ θ, ∫ y, G y * f (θ - y) ∂μcell ∂μcell) =
      ∫ y, ∫ θ, G y * f (θ - y) ∂μcell ∂μcell := integral_integral_swap hi
  change (∫ θ, (∫ y, G y * f (θ - y) ∂cellMeasure S) ∂cellMeasure S) = 0
  simp_rw [integral_cellMeasure, smul_eq_mul]
  rw [integral_const_mul, hSwap]
  simp_rw [integral_const_mul, integral_sub_right_eq_self]
  rw [integral_mul_const, hG.2.1]
  simp

private theorem smooth_haar_convolution {f G : Cell → ℝ} (hf : IsSmoothCell f)
    (hG : Integrable G μcell) :
    IsSmoothCell (fun θ => ∫ y, G y * f (θ - y) ∂μcell) := by
  let C := cellCube (0 : IntegerCoord)
  let g : Reduced → ℝ := G ∘ toCell
  have hC : MeasurableSet C := measurableSet_cellCube 0
  have hmp : MeasurePreserving toCell (volume.restrict C) μcell := measurePreserving_toCell_cellCube 0
  have hg : IntegrableOn g C volume := hmp.integrable_comp_of_integrable hG
  have hf' : ContDiff ℝ ∞ (Function.uncurry (fun x y : Reduced => f (toCell (x - y)))) :=
    hf.comp (contDiff_fst.sub contDiff_snd)
  obtain ⟨M, hM⟩ := bounded_of_isSmoothCell hf
  have hpos (a : Reduced → ℝ) (ha : IntegrableOn a C volume) :
      ContDiff ℝ ∞ (fun x : Reduced =>
        ∫ y in C, max (a y) 0 * f (toCell (x - y))) := by
    have hfinite : ((volume : Measure Reduced).withDensity (fun y => ENNReal.ofReal (a y))) C ≠ ⊤ := by
      let _ := isFiniteMeasure_withDensity_ofReal ha.2
      have hh := measure_ne_top ((volume.restrict C).withDensity (fun y => ENNReal.ofReal (a y))) univ
      rwa [← restrict_withDensity hC, Measure.restrict_apply_univ] at hh
    have hp := hf'.parametric_integral (μ := (volume : Measure Reduced).withDensity
      (fun y => ENNReal.ofReal (a y))) (k := closedBall 0 1) (s₀ := C) (isCompact_closedBall 0 1)
      (fun x hx => by simpa only [mem_closedBall, dist_zero_right] using cellCube_zero_norm hx)
      hfinite
    simp_rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
      ha.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      _ hC, ENNReal.toReal_ofReal', smul_eq_mul] at hp
    exact hp
  have heq (x : Reduced) :
      (∫ y, G y * f (toCell x - y) ∂μcell) =
        ∫ y in C, g y * f (toCell (x - y)) := by
    have hi : Integrable (fun y => G y * f (toCell x - y)) μcell :=
      continuous_integrable_mul
        ((continuous_of_isSmoothCell hf).comp (continuous_const.sub continuous_id)) hG
    have hmap := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hi.aestronglyMeasurable : AEStronglyMeasurable (fun y => G y * f (toCell x - y))
        (Measure.map toCell (volume.restrict C)))
    rw [hmp.map_eq] at hmap
    simpa only [g, Function.comp_apply, toCell_sub] using hmap
  change ContDiff ℝ ∞ (fun x : Reduced => ∫ y, G y * f (toCell x - y) ∂μcell)
  simp_rw [heq]
  convert (hpos g hg).sub (hpos (-g) hg.neg) using 1
  funext x
  have hi (a : Reduced → ℝ) (ha : IntegrableOn a C volume) :
      IntegrableOn (fun y => max (a y) 0 * f (toCell (x - y))) C volume := by
    apply (Integrable.pos_part ha).mul_bdd
      (((continuous_of_isSmoothCell hf).comp
        (toCell_quotient.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    exact Eventually.of_forall fun y => hM (toCell (x - y))
  rw [← integral_sub (hi g hg) (hi (-g) hg.neg)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change g y * f (toCell (x - y)) =
      max (g y) 0 * f (toCell (x - y)) - max (-g y) 0 * f (toCell (x - y))
    have hsplit : max (g y) 0 - max (-g y) 0 = g y := by
      by_cases h : 0 ≤ g y <;> simp [h, le_of_not_ge]
    rw [← sub_mul, hsplit]

/-- Smoothness follows by differentiating the translated smear against the
integrable Green kernel. The positive and negative parts give finite measures. -/
theorem smearedPotential_contDiff (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) : IsSmoothCell (smearedPotential S G η X) := by
  unfold smearedPotential
  simp_rw [integral_cellMeasure]
  exact isSmoothCell_smul (contDiff_const (c := S.vol))
    (smooth_haar_convolution (smearedCharge_smooth S η X) hG.1)

private theorem toCell_integerCoord (m : IntegerCoord) : toCell (integerCoord m) = 0 := by
  funext i
  exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).2 ⟨m i, by simp [integerCoord, zsmul_eq_mul]⟩

private def reducedPartials (f : Cell → ℝ) (θ : Cell) : Reduced :=
  fun i => fderiv ℝ (f ∘ toCell) (cellRepresentative θ) (Pi.single i 1)

private theorem reducedPartials_toCell (f : Cell → ℝ) (x : Reduced) :
    reducedPartials f (toCell x) = fun i => fderiv ℝ (f ∘ toCell) x (Pi.single i 1) := by
  obtain ⟨m, hm⟩ := toCell_eq_integer_shift (toCell_representative (toCell x))
  have hper : (fun y => (f ∘ toCell) (y + integerCoord m)) = f ∘ toCell := by
    funext y
    simp [Function.comp_apply, toCell_add, toCell_integerCoord]
  funext i
  rw [reducedPartials, hm, ← fderiv_comp_add_right, hper]

/-- The physical electrostatic field is `−∇φ`. In reduced coordinates the
conversion is the negative inverse-transpose of the supercell matrix applied to
the reduced coordinate derivatives of the potential. -/
def neutralField (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (θ : Cell) : Phys :=
  -(WithLp.toLp 2 ((Matrix.transpose S.A⁻¹).mulVec
    (reducedPartials (smearedPotential S G η X) θ)))

theorem neutralField_toCell (S : Lattice) (G : Cell → ℝ) (η : NeutralSmear)
    (X : List (ℝ × Cell)) (x : Reduced) :
    neutralField S G η X (toCell x) =
      -(WithLp.toLp 2 ((Matrix.transpose S.A⁻¹).mulVec
        (fun i => fderiv ℝ (smearedPotential S G η X ∘ toCell) x (Pi.single i 1)))) := by
  rw [neutralField, reducedPartials_toCell]

theorem neutralField_continuous (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X : List (ℝ × Cell)) :
    Continuous (neutralField S G η X) := by
  apply toCell_quotient.isQuotientMap.continuous_iff.mpr
  change Continuous (fun x : Reduced => neutralField S G η X (toCell x))
  simp_rw [neutralField_toCell]
  have hf : ContDiff ℝ ∞ (smearedPotential S G η X ∘ toCell) := smearedPotential_contDiff S hG η X
  have hp : Continuous (fun x : Reduced => fun i : Fin 3 =>
      fderiv ℝ (smearedPotential S G η X ∘ toCell) x (Pi.single i 1)) :=
    continuous_pi fun i => (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
      (hf.continuous_fderiv (by simp))
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    ((Matrix.toLin' (Matrix.transpose S.A⁻¹)).continuous_of_finiteDimensional.comp hp)).neg

/-- Concatenation superposes fields, in particular for two neutral lists. -/
theorem neutralField_superpose (S : Lattice) {G : Cell → ℝ} (hG : IsPeriodicGreen S G)
    (η : NeutralSmear) (X Y : List (ℝ × Cell)) :
    neutralField S G η (X ++ Y) = neutralField S G η X + neutralField S G η Y := by
  have hpartial (θ : Cell) :
      reducedPartials (smearedPotential S G η (X ++ Y)) θ =
        reducedPartials (smearedPotential S G η X) θ +
          reducedPartials (smearedPotential S G η Y) θ := by
    have hx : Differentiable ℝ (smearedPotential S G η X ∘ toCell) :=
      (smearedPotential_contDiff S hG η X).differentiable (by simp)
    have hy : Differentiable ℝ (smearedPotential S G η Y ∘ toCell) :=
      (smearedPotential_contDiff S hG η Y).differentiable (by simp)
    rw [smearedPotential_append S hG η]
    funext i
    simp only [reducedPartials, Pi.add_apply]
    rw [show (smearedPotential S G η X + smearedPotential S G η Y) ∘ toCell =
      (smearedPotential S G η X ∘ toCell) + (smearedPotential S G η Y ∘ toCell) from rfl,
      fderiv_add (hx _) (hy _), add_apply]
  funext θ
  simp only [neutralField, hpartial, Matrix.mulVec_add, WithLp.toLp_add, Pi.add_apply, neg_add]

end ThermalCrystals
