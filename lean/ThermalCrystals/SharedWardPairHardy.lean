import ThermalCrystals.SharedWardPairShear
import ThermalCrystals.SharedWardChartGradient
import ThermalCrystals.SharedWardCollisionChart
import ThermalCrystals.DirectCountPhysicalProfile

/-! # Hardy's inequality in the partner, centred at the tag (WF)

For an ordered pair `(t, c)` of distinct electrons and a smooth cutoff `ζ` of the
relative position, equal to one on the ball of radius `R`, the inverse-square
pole of the partner around the tag is paid by the partner gradient of the
cut-off wave:

`∫ G(x_t) 1{|x_c - x_t| ≤ R} |x_c - x_t|⁻² |ψ|² ≤ 4 Σ_e ∫ G(x_t) |∂_{c,e}(ζ(x_c - x_t) ψ)|²`.

This is Hardy's inequality `∫ f²/|y|² ≤ 4 ∫ |∇f|²` (proved in
`CoulombHardy.hardy_inverseSquare_h1`) on every slice of the partner position, after
the pair shear `x_c ↦ x_c + x_t` (`SharedWardPairShear`) has moved the pole to the
centre of a fixed chart. The weight `G` of the tag is arbitrary; no particle-number
constant enters. -/

noncomputable section
open MeasureTheory Set Complex
open scoped ENNReal ContDiff
namespace ThermalCrystals.SharedWard
open PhysicalBoundary
variable {N : ℕ}

/-- The truncated inverse-square pole of radius `R`. -/
def pairPole (R r : ℝ) : ℝ≥0∞ := if r ≤ R then (ENNReal.ofReal r)⁻¹ ^ 2 else 0

theorem pairPole_measurable (R : ℝ) : Measurable (pairPole R) := by
  unfold pairPole
  exact Measurable.ite measurableSet_Iic (ENNReal.measurable_ofReal.inv.pow_const 2) measurable_const

private theorem chartRegion_measurable (S : Lattice) (b : Fin 3 → ℝ) :
    MeasurableSet (hardyChartRegion S b) :=
  (coordMeasurableEquiv S).measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)

private theorem gradient_single (f : Phys → ℝ) (x : Phys) (e : Fin 3) :
    gradient f x e = fderiv ℝ f x (EuclideanSpace.single e 1) := by
  calc gradient f x e = inner ℝ (gradient f x) (EuclideanSpace.single e (1:ℝ)) := by
        rw [EuclideanSpace.inner_single_right]; simp
    _ = _ := by rw [gradient, InnerProductSpace.toDual_symm_apply]

private theorem gradient_out {f : Phys → ℝ} {y : Phys} (hy : y ∉ tsupport f) : gradient f y = 0 := by
  rw [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) hy, map_zero]

/-- The Fourier gradient is the physical first-derivative column on `H¹`. -/
theorem hardySectorGradient_eq_first (S : Lattice) (v : SpaceSpinL2 S N) (hv : sectorMemH1 S v)
    (i : Fin N) (j : Fin 3) : hardySectorGradient S v i j = WardPilot.first S v i j := by
  apply sector_ext_coeff
  intro s n
  rw [sectorCoeff_hardySectorGradient S v hv, first_coefficient S v hv]
  rfl

/-- **Slice Hardy.** On almost every frozen configuration the partner slice of an `H¹`
wave, cut off by `ζ`, obeys Hardy's inequality centred at the chart origin. -/
theorem chart_partner_hardy (S : Lattice) (b : Fin 3 → ℝ) {n : ℕ} (c : Fin (n+1))
    {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hD : tsupport ζ ⊆ hardyChartRegion S b) {R : ℝ} (hone : ∀ y : Phys, ‖y‖ ≤ R → ζ y = 1)
    (v : SpaceSpinL2 S (n+1)) (hv : sectorMemH1 S v) :
    ∀ᵐ z ∂frozenMeasure S n,
      (∫⁻ y in hardyChartRegion S b, pairPole R ‖y‖ * ENNReal.ofReal (‖v (chartTag S c (z,y))‖^2)) ≤
        4 * ∫⁻ y in hardyChartRegion S b, ENNReal.ofReal (∑ j, ‖(gradient ζ y j : ℂ) *
          v (chartTag S c (z,y)) + (ζ y : ℂ) * hardySectorGradient S v c j (chartTag S c (z,y))‖^2) := by
  filter_upwards [chart_column_H1 S b c ζ hζ hc hD Complex.reCLM v hv,
    chart_column_H1 S b c ζ hζ hc hD Complex.imCLM v hv] with z hre him
  set D := hardyChartRegion S b
  let V y := v (chartTag S c (z,y))
  let W (j : Fin 3) y := hardySectorGradient S v c j (chartTag S c (z,y))
  let w (j : Fin 3) y : ℂ := (gradient ζ y j : ℂ) * V y + (ζ y : ℂ) * W j y
  let fr y := ζ y * Complex.reCLM (V y)
  let fi y := ζ y * Complex.imCLM (V y)
  let gr : Phys → Phys := fun y => WithLp.toLp 2 (fun j => gradient ζ y j * Complex.reCLM (V y) +
    ζ y * Complex.reCLM (W j y))
  let gi : Phys → Phys := fun y => WithLp.toLp 2 (fun j => gradient ζ y j * Complex.imCLM (V y) +
    ζ y * Complex.imCLM (W j y))
  change RealAnalysis.H1.IsH1Gradient fr gr at hre
  change RealAnalysis.H1.IsH1Gradient fi gi at him
  have Hr := AdjointCoulomb.hardy_inverseSquare_h1 0 hre
  have Hi := AdjointCoulomb.hardy_inverseSquare_h1 0 him
  simp only [sub_zero] at Hr Hi
  -- step 1: the pole is dominated by the two Hardy integrands
  have ne0 : ∀ᵐ y ∂(volume : Measure Phys), y ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, setOf_eq_eq_singleton]
    exact measure_singleton 0
  have point : ∀ᵐ y ∂(volume : Measure Phys), pairPole R ‖y‖ * ENNReal.ofReal (‖V y‖^2) ≤
      ENNReal.ofReal (fr y ^ 2 / ‖y‖ ^ 2) + ENNReal.ofReal (fi y ^ 2 / ‖y‖ ^ 2) := by
    filter_upwards [ne0] with y hy
    unfold pairPole
    split_ifs with hR
    · have yp : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have h1 : ζ y = 1 := hone y hR
      rw [← ENNReal.ofReal_inv_of_pos yp, ← ENNReal.ofReal_pow (inv_nonneg.mpr yp.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply le_of_eq
      congr 1
      simp only [fr, fi, h1, one_mul, Complex.reCLM_apply, Complex.imCLM_apply]
      rw [Complex.sq_norm, Complex.normSq_apply]
      field_simp
    · rw [zero_mul]; exact bot_le
  have m1 : AEMeasurable (fun y => ENNReal.ofReal (fr y ^ 2 / ‖y‖ ^ 2)) volume :=
    Hr.1.aemeasurable.ennreal_ofReal
  have mgr : MemLp gr 2 volume := hre.2.1
  have mgi : MemLp gi 2 volume := him.2.1
  have gri : Integrable (fun y => ‖gr y‖ ^ 2) volume := mgr.integrable_norm_pow (by norm_num)
  have gii : Integrable (fun y => ‖gi y‖ ^ 2) volume := mgi.integrable_norm_pow (by norm_num)
  have step1 : (∫⁻ y in D, pairPole R ‖y‖ * ENNReal.ofReal (‖V y‖^2)) ≤
      ENNReal.ofReal (∫ y, fr y ^ 2 / ‖y‖ ^ 2) + ENNReal.ofReal (∫ y, fi y ^ 2 / ‖y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal Hr.1 (ae_of_all _ fun y => by positivity),
      ofReal_integral_eq_lintegral_ofReal Hi.1 (ae_of_all _ fun y => by positivity),
      ← lintegral_add_left' m1]
    exact (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae point)
  have step2 : ENNReal.ofReal (∫ y, fr y ^ 2 / ‖y‖ ^ 2) + ENNReal.ofReal (∫ y, fi y ^ 2 / ‖y‖ ^ 2) ≤
      4 * ∫⁻ y, ENNReal.ofReal (‖gr y‖ ^ 2 + ‖gi y‖ ^ 2) := by
    rw [lintegral_congr fun y => ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      lintegral_add_left' gri.aemeasurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal gri (ae_of_all _ fun y => by positivity),
      ← ofReal_integral_eq_lintegral_ofReal gii (ae_of_all _ fun y => by positivity), mul_add,
      ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact add_le_add (ENNReal.ofReal_le_ofReal Hr.2) (ENNReal.ofReal_le_ofReal Hi.2)
  have pointsq (y : Phys) : ‖gr y‖ ^ 2 + ‖gi y‖ ^ 2 = ∑ j, ‖w j y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gr, gi, w, Complex.reCLM_apply, Complex.imCLM_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have outside (y : Phys) (hy : y ∉ D) : ∑ j, ‖w j y‖ ^ 2 = 0 := by
    have hy' : y ∉ tsupport ζ := fun h => hy (hD h)
    have z0 : ζ y = 0 := image_eq_zero_of_notMem_tsupport hy'
    have g0 : gradient ζ y = 0 := gradient_out hy'
    simp [w, z0, g0]
  have step3 : (∫⁻ y, ENNReal.ofReal (‖gr y‖ ^ 2 + ‖gi y‖ ^ 2)) =
      ∫⁻ y in D, ENNReal.ofReal (∑ j, ‖w j y‖ ^ 2) := by
    rw [← lintegral_indicator (chartRegion_measurable S b)]
    refine lintegral_congr fun y => ?_
    rw [pointsq]
    by_cases hy : y ∈ D
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, outside y hy, ENNReal.ofReal_zero]
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ = _ := by rw [step3]

/-- **Configuration Hardy in chart coordinates.** The pole of the partner `c` at the chart
origin, weighted by any function of the tag `t`, is paid by the partner gradient of the wave
cut off by the periodized `ζ` of the partner. -/
theorem config_partner_hardy (S : Lattice) (b : Fin 3 → ℝ) {n : ℕ} {t c : Fin (n+1)} (ht : t ≠ c)
    {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hD : tsupport ζ ⊆ hardyChartRegion S b) {R : ℝ} (hone : ∀ y : Phys, ‖y‖ ≤ R → ζ y = 1)
    (v : SpaceSpinL2 S (n+1)) (hv : sectorMemH1 S v) (G : Cell → ℝ≥0∞) (hG : Measurable G) :
    let P := compactPhysicalProfile S hζ hc
    (∫⁻ q, G (q t).1 * pairPole R ‖hardyChartPosition S b (q c).1‖ * ENNReal.ofReal (‖v q‖^2)
        ∂fermionConfigMeasure S (n+1)) ≤
      4 * ∫⁻ q, G (q t).1 * ENNReal.ofReal (∑ j, ‖(P.d j (q c).1 : ℂ) * v q +
        (P.val (q c).1 : ℂ) * hardySectorGradient S v c j q‖^2) ∂fermionConfigMeasure S (n+1) := by
  intro P
  set D := hardyChartRegion S b
  have pres := chartTag_preserving S b c
  have mv : Measurable fun q => v q := (Lp.stronglyMeasurable v).measurable
  have mgr (j : Fin 3) : Measurable fun q => hardySectorGradient S v c j q :=
    (Lp.stronglyMeasurable _).measurable
  have mch : Measurable (hardyChartPosition S b) := (measurePreserving_hardyChartPosition S b).measurable
  have mt : Measurable (fun q : SectorConfig (n+1) => (q t).1) := by fun_prop
  have mc : Measurable (fun q : SectorConfig (n+1) => (q c).1) := by fun_prop
  have mP (f : C(Cell, ℝ)) : Measurable (fun q : SectorConfig (n+1) => (f (q c).1 : ℂ)) :=
    Complex.measurable_ofReal.comp (f.continuous.measurable.comp mc)
  let L : SectorConfig (n+1) → ℝ≥0∞ := fun q =>
    G (q t).1 * pairPole R ‖hardyChartPosition S b (q c).1‖ * ENNReal.ofReal (‖v q‖^2)
  let Rt : SectorConfig (n+1) → ℝ≥0∞ := fun q => G (q t).1 * ENNReal.ofReal (∑ j, ‖(P.d j (q c).1 : ℂ) * v q +
        (P.val (q c).1 : ℂ) * hardySectorGradient S v c j q‖^2)
  have mL : Measurable L :=
    ((hG.comp mt).mul ((pairPole_measurable R).comp (mch.comp mc).norm)).mul
      ((mv.norm.pow_const 2).ennreal_ofReal)
  have mR : Measurable Rt :=
    (hG.comp mt).mul (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ =>
      ((((mP (P.d j)).mul mv).add ((mP P.val).mul (mgr j))).norm.pow_const 2)))
  change (∫⁻ q, L q ∂_) ≤ 4 * ∫⁻ q, Rt q ∂_
  rw [← pres.lintegral_comp mL, ← pres.lintegral_comp mR,
    lintegral_prod (fun z => L (chartTag S c z)) (mL.comp pres.measurable).aemeasurable,
    lintegral_prod (fun z => Rt (chartTag S c z)) (mR.comp pres.measurable).aemeasurable,
    ← lintegral_const_mul' 4 _ (by norm_num)]
  apply lintegral_mono_ae
  filter_upwards [chart_partner_hardy S b c hζ hc hD hone v hv] with z hz
  obtain ⟨t', rfl⟩ := Fin.exists_succAbove_eq ht
  have tag (y : Phys) : chartTag S c (z,y) (c.succAbove t') = z.2 t' := by
    simp only [chartTag, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
  have part (y : Phys) : chartTag S c (z,y) c = (S.lift id y, z.1) := by
    simp only [chartTag, frozenTag, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have inv (y : Phys) (hy : y ∈ D) : hardyChartPosition S b (S.lift id y) = y :=
    (chart_relative_inverse S b).1 y hy
  have mslice : Measurable fun y : Phys => chartTag S c (z,y) := pres.measurable.comp measurable_prodMk_left
  set a := G (z.2 t').1
  have lhs : (∫⁻ y in D, L (chartTag S c (z,y))) =
      a * ∫⁻ y in D, pairPole R ‖y‖ * ENNReal.ofReal (‖v (chartTag S c (z,y))‖^2) := by
    rw [← lintegral_const_mul a (show Measurable (fun y : Phys => pairPole R ‖y‖ *
      ENNReal.ofReal (‖v (chartTag S c (z,y))‖^2)) from ((pairPole_measurable R).comp measurable_norm).mul
      ((mv.comp mslice).norm.pow_const 2).ennreal_ofReal)]
    refine setLIntegral_congr_fun (chartRegion_measurable S b) fun y hy => ?_
    simp only [L, tag, part, inv y hy, a, mul_assoc]
  have val (y : Phys) (hy : y ∈ D) : P.val (S.lift id y) = ζ y := by
    change periodizedSmear S ζ (greenProjection S y) = ζ y
    rw [periodized_chart_value S b hD, (chart_relative_inverse S b).1 y hy]
  have der (j : Fin 3) (y : Phys) (hy : y ∈ D) : P.d j (S.lift id y) = gradient ζ y j := by
    change periodizedSmear S (fun x => fderiv ℝ ζ x (EuclideanSpace.single j 1)) (greenProjection S y) = _
    rw [periodized_chart_value S b ((tsupport_fderiv_apply_subset ℝ _).trans hD),
      (chart_relative_inverse S b).1 y hy, gradient_single]
  have rhs : (∫⁻ y in D, Rt (chartTag S c (z,y))) =
      a * ∫⁻ y in D, ENNReal.ofReal (∑ j, ‖(gradient ζ y j : ℂ) * v (chartTag S c (z,y)) +
        (ζ y : ℂ) * hardySectorGradient S v c j (chartTag S c (z,y))‖^2) := by
    have m : Measurable fun y : Phys => ENNReal.ofReal (∑ j, ‖(gradient ζ y j : ℂ) * v (chartTag S c (z,y)) +
        (ζ y : ℂ) * hardySectorGradient S v c j (chartTag S c (z,y))‖^2) := by
      have gc : Continuous (gradient ζ) :=
        (InnerProductSpace.toDual ℝ Phys).symm.continuous.comp (hζ.continuous_fderiv (by simp))
      refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ => ?_)
      refine (((Complex.measurable_ofReal.comp ?_).mul (mv.comp mslice)).add
        ((Complex.measurable_ofReal.comp hζ.continuous.measurable).mul ((mgr j).comp mslice))).norm.pow_const 2
      exact ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp gc)).measurable
    rw [← lintegral_const_mul _ m]
    refine setLIntegral_congr_fun (chartRegion_measurable S b) fun y hy => ?_
    simp only [Rt, tag, part, val y hy, der _ y hy, a]
  rw [lhs, rhs, mul_left_comm]
  gcongr

/-- **Hardy in the partner, centred at the tag.** For an `H²` wave `ψ` and distinct
electrons `t ≠ c`, the inverse-square pole of the relative chart position of the partner,
weighted by any function `G` of the tag, is at most four times the partner gradient of the
wave cut off by the relative pair profile `ζ(x_c - x_t)`. -/
theorem partner_hardy (S : Lattice) (b : Fin 3 → ℝ) {t c : Fin N} (ht : t ≠ c)
    {ζ : Phys → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ)
    (hD : tsupport ζ ⊆ hardyChartRegion S b) {R : ℝ} (hone : ∀ y : Phys, ‖y‖ ≤ R → ζ y = 1)
    (ψ : SpaceSpinL2 S N) (hψ : sectorMemH2 S ψ) (G : Cell → ℝ≥0∞) (hG : Measurable G) :
    let P := compactPhysicalProfile S hζ hc
    let w := GateKinetic.mult S (pairProfile c t P.val) ψ
    (∫⁻ q, G (q t).1 * pairPole R ‖hardyChartPosition S b ((q c).1 - (q t).1)‖ *
        ENNReal.ofReal (‖ψ q‖^2) ∂fermionConfigMeasure S N) ≤
      4 * ∫⁻ q, G (q t).1 * ENNReal.ofReal (∑ j, ‖WardPilot.first S w c j q‖^2)
        ∂fermionConfigMeasure S N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.pos; omega⟩
  intro P w
  let ψ' := shearPull S ht 1 ψ
  have h2 : sectorMemH2 S ψ' := shearPull_memH2 S ht hψ
  have pres := pairShear_preserving S ht 1
  have mt : Measurable (fun q : SectorConfig (n+1) => (q t).1) := by fun_prop
  have mc : Measurable (fun q : SectorConfig (n+1) => (q c).1) := by fun_prop
  have mch : Measurable (hardyChartPosition S b) := (measurePreserving_hardyChartPosition S b).measurable
  have mψ : Measurable fun q => ψ q := (Lp.stronglyMeasurable ψ).measurable
  have mL : Measurable fun q : SectorConfig (n+1) => G (q t).1 *
      pairPole R ‖hardyChartPosition S b ((q c).1 - (q t).1)‖ * ENNReal.ofReal (‖ψ q‖^2) :=
    ((hG.comp mt).mul ((pairPole_measurable R).comp (mch.comp (mc.sub mt)).norm)).mul
      ((mψ.norm.pow_const 2).ennreal_ofReal)
  have mR : Measurable fun q : SectorConfig (n+1) => G (q t).1 *
      ENNReal.ofReal (∑ j, ‖WardPilot.first S w c j q‖^2) :=
    (hG.comp mt).mul (ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun j _ =>
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2)))
  have eL : (∫⁻ q, G (q t).1 * pairPole R ‖hardyChartPosition S b ((q c).1 - (q t).1)‖ *
        ENNReal.ofReal (‖ψ q‖^2) ∂fermionConfigMeasure S (n+1)) =
      ∫⁻ q, G (q t).1 * pairPole R ‖hardyChartPosition S b (q c).1‖ * ENNReal.ofReal (‖ψ' q‖^2)
        ∂fermionConfigMeasure S (n+1) := by
    rw [← pres.lintegral_comp mL]
    apply lintegral_congr_ae
    filter_upwards [shearPull_ae S ht 1 ψ] with q hq
    rw [hq, pairShear_ne _ _ _ _ ht, pairShear_self, one_smul, add_sub_cancel_right]
  obtain ⟨hw, -⟩ := GateKinetic.graph_mult S (pairProfileDerivatives S c t ht P) ψ hψ
  have w' : shearPull S ht 1 w = GateKinetic.mult S (tagCut c P.val) ψ' := by
    have hZ : (⟨fun q => pairProfile c t P.val (pairShear t c 1 q),
        (pairProfile c t P.val).continuous.comp (continuous_pairShear t c 1)⟩ : GateKinetic.Rep (n+1)) =
        tagCut c P.val := by
      ext q
      exact pairProfile_shear ht P.val q
    rw [shearPull_mult, hZ]
  have fj (j : Fin 3) : WardPilot.first S (GateKinetic.mult S (tagCut c P.val) ψ') c j =
      shearPull S ht 1 (WardPilot.first S w c j) := by
    rw [← w', first_shearPull S ht hw.memH1]
  have ae_id (j : Fin 3) : ∀ᵐ q ∂fermionConfigMeasure S (n+1),
      (P.d j (q c).1 : ℂ) * ψ' q + (P.val (q c).1 : ℂ) * hardySectorGradient S ψ' c j q =
        WardPilot.first S w c j (pairShear t c 1 q) := by
    have dp := (GateKinetic.directional_product S (tagCutJet c P) ψ' h2 c j).1
    have hg := hardySectorGradient_eq_first S ψ' h2.memH1 c j
    filter_upwards [Lp.coeFn_add (GateKinetic.mult S ((tagCutJet c P).d c j) ψ')
        (GateKinetic.mult S (tagCut c P.val) (WardPilot.first S ψ' c j)),
      GateKinetic.mult_ae S ((tagCutJet c P).d c j) ψ',
      GateKinetic.mult_ae S (tagCut c P.val) (WardPilot.first S ψ' c j),
      shearPull_ae S ht 1 (WardPilot.first S w c j)] with q h₁ h₂ h₃ h₄
    rw [hg, ← h₄, ← fj j, dp, h₁, Pi.add_apply, h₂, h₃]
    simp [tagCutJet, tagCut]
  calc _ = _ := eL
    _ ≤ 4 * ∫⁻ q, G (q t).1 * ENNReal.ofReal (∑ j, ‖(P.d j (q c).1 : ℂ) * ψ' q +
        (P.val (q c).1 : ℂ) * hardySectorGradient S ψ' c j q‖^2) ∂fermionConfigMeasure S (n+1) :=
      config_partner_hardy S b ht hζ hc hD hone ψ' h2.memH1 G hG
    _ = 4 * ∫⁻ q, G (pairShear t c 1 q t).1 *
        ENNReal.ofReal (∑ j, ‖WardPilot.first S w c j (pairShear t c 1 q)‖^2)
          ∂fermionConfigMeasure S (n+1) := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.mpr ae_id] with q hq
      simp only [hq, pairShear_ne _ _ _ _ ht]
    _ = _ := by rw [pres.lintegral_comp mR]

end ThermalCrystals.SharedWard
