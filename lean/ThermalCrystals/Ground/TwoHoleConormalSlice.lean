import ThermalCrystals.Ground.TwoHoleTailLeavesStatements

/-!
# Slicing an `L²_y`-valued conormal weak derivative

Route. For a test function `φ` the conormal test expression `a = V.testDerivative φ + div · φ` is
continuous with compact support, so the `Lp`-valued integral `∫ a x • U x` has the a.e. slice
`y ↦ ∫ a x • u (x, y)` (`slice_integral`; Fubini against indicator test vectors). Hence each fixed
`φ` gives the weak-derivative identity on almost every `y`-slice. The pairing
`(a, φ) ↦ ∫ a • u(·, y) + ∫ φ • w(·, y)` is `L²`-Lipschitz on a.e. slice (`Xi_sub`), and the
`L²` data `(a, φ)` of test functions lie in a second-countable space, so a countable family of
test functions is dense; one null set of slices serves all test functions.
-/

noncomputable section
open MeasureTheory Set
namespace ThermalCrystals.Ground
namespace ConormalSlice
universe u
set_option linter.unusedSectionVars false
variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

theorem pairing_integrable {f : Phys → ℝ} {g : Phys → B} (hf : MemLp f 2 (volume : Measure Phys))
    (hg : MemLp g 2 (volume : Measure Phys)) : Integrable (fun x => f x • g x) (volume : Measure Phys) := by
  have h : MemLp (f • g) 1 (volume : Measure Phys) := MemLp.smul (p := 2) (q := 2) (r := 1) hf hg
  exact memLp_one_iff_integrable.1 h

theorem pairing_bound {f : Phys → ℝ} {g : Phys → B} (hf : MemLp f 2 (volume : Measure Phys))
    (hg : MemLp g 2 (volume : Measure Phys)) :
    ‖∫ x, f x • g x‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have h1 := pairing_integrable hf hg
  have h2 : MemLp (f • g) 1 (volume : Measure Phys) := MemLp.smul (p := 2) (q := 2) (r := 1) hf hg
  have h3 : eLpNorm (f • g) 1 (volume : Measure Phys) ≤ eLpNorm f 2 volume * eLpNorm g 2 volume :=
    eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hf.aestronglyMeasurable hg.aestronglyMeasurable
  calc ‖∫ x, f x • g x‖ ≤ ∫ x, ‖f x • g x‖ := norm_integral_le_integral_norm _
    _ = (eLpNorm (f • g) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable]
        rfl
        exact h2.aestronglyMeasurable
    _ ≤ _ := by
        rw [← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) h3

open scoped InnerProductSpace

theorem slice_prod_integrable (u : Phys × Phys → B) (hu : MemLp u 2 (volume : Measure (Phys × Phys)))
    (a : Phys → ℝ) (ha : Continuous a) (hac : HasCompactSupport a)
    (E : Set Phys) (hEfin : volume E ≠ ⊤) :
    Integrable (fun p : Phys × Phys => a p.1 • u p) ((volume : Measure Phys).prod (volume.restrict E)) := by
  set K := tsupport a with hK
  have hKc : IsCompact K := hac
  set ν : Measure Phys := volume.restrict E with hν
  have hP1 : ((volume : Measure Phys).restrict K).prod ν
      = (volume : Measure (Phys × Phys)).restrict (K ×ˢ E) := by
    rw [hν, Measure.prod_restrict, Measure.volume_eq_prod]
  have hP2 : ((volume : Measure Phys).restrict K).prod ν
      = ((volume : Measure Phys).prod ν).restrict (K ×ˢ (univ : Set Phys)) := by
    have := Measure.prod_restrict (μ := (volume : Measure Phys)) (ν := ν) K univ
    rwa [Measure.restrict_univ] at this
  have hfin : (volume : Measure (Phys × Phys)).restrict (K ×ˢ E) univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hKc.measure_lt_top (lt_top_iff_ne_top.2 hEfin)
  have : IsFiniteMeasure ((volume : Measure (Phys × Phys)).restrict (K ×ˢ E)) := ⟨hfin⟩
  have hu1 : Integrable u ((volume : Measure (Phys × Phys)).restrict (K ×ˢ E)) :=
    (hu.restrict (K ×ˢ E)).integrable (by norm_num)
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support hac
  have hF : Integrable (fun p : Phys × Phys => a p.1 • u p) (((volume : Measure Phys).restrict K).prod ν) := by
    rw [hP1]
    refine (hu1.norm.const_mul C).mono' ?_ ?_
    · exact (ha.comp continuous_fst).aestronglyMeasurable.smul hu1.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC p.1) (norm_nonneg _)
  rw [hP2] at hF
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero hF ?_
  intro p hp
  have : a p.1 = 0 := by
    by_contra h
    exact hp ⟨subset_tsupport a (by simpa using h), mem_univ _⟩
  simp [this]


theorem inner_real_smul' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (h v : E) (r : ℝ) :
    ⟪h, r • v⟫_ℂ = (r : ℂ) * ⟪h, v⟫_ℂ := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  simp

theorem slice_integral
    (U : Lp (Lp B 2 (volume : Measure Phys)) 2 (volume : Measure Phys))
    (u : Phys × Phys → B) (hu : MemLp u 2 (volume : Measure (Phys × Phys)))
    (hU : ∀ᵐ x ∂(volume : Measure Phys), ⇑(U x) =ᵐ[volume] fun y => u (x, y))
    (a : Phys → ℝ) (ha : Continuous a) (hac : HasCompactSupport a) :
    ⇑(∫ x : Phys, a x • U x : Lp B 2 (volume : Measure Phys)) =ᵐ[volume]
      fun y => ∫ x : Phys, a x • u (x, y) := by
  set g0 : Lp B 2 (volume : Measure Phys) := ∫ x : Phys, a x • U x with hg0
  have hUi : Integrable (fun x : Phys => a x • U x) (volume : Measure Phys) :=
    ((Lp.memLp U).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport ha hac
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro E hE hEfin
    exact integrableOn_Lp_of_measure_ne_top g0 fact_one_le_two_ennreal.elim hEfin.ne
  · intro E hE hEfin
    have hF := slice_prod_integrable u hu a ha hac E hEfin.ne
    exact hF.integral_prod_right
  · intro E hE hEfin
    have hF := slice_prod_integrable u hu a ha hac E hEfin.ne
    have hEne : volume E ≠ ⊤ := hEfin.ne
    refine ext_inner_left ℂ fun b => ?_
    have h1 : ⟪b, ∫ y in E, g0 y⟫_ℂ = ⟪indicatorConstLp 2 hE hEne b, g0⟫_ℂ :=
      (L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hE hEne b g0).symm
    have hG : ∫ y in E, ∫ x : Phys, a x • u (x, y) = ∫ x : Phys, ∫ y in E, a x • u (x, y) :=
      (integral_integral_swap (f := fun (x y : Phys) => a x • u (x, y)) hF).symm
    have hGi : Integrable (fun x : Phys => ∫ y in E, a x • u (x, y)) (volume : Measure Phys) :=
      hF.integral_prod_left
    rw [h1, hG, ← integral_inner hGi]
    set h := indicatorConstLp 2 hE hEne b with hh
    rw [hg0, ← integral_inner hUi]
    refine integral_congr_ae ?_
    filter_upwards [hU] with x hx
    refine (inner_real_smul' _ _ _).trans ?_
    rw [hh, L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hE hEne b (U x),
      integral_smul, inner_real_smul']
    congr 2
    exact integral_congr_ae (ae_restrict_of_ae hx)


open scoped ContDiff

/-- The test expression of the conormal weak derivative. -/
def testFn (V : ColumnEngine.ConormalGenerator) (φ : Phys → ℝ) (x : Phys) : ℝ :=
  V.testDerivative φ x + V.div * φ x

theorem testFn_continuous (V : ColumnEngine.ConormalGenerator) {φ : Phys → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (testFn V φ) := by
  unfold testFn ColumnEngine.ConormalGenerator.testDerivative
  have h1 : Continuous fun x => ∑ j, (V.coeff j) x * (fderiv ℝ φ x) (EuclideanSpace.single j (1:ℝ)) :=
    continuous_finsetSum _ fun j _ =>
      (V.coeff j).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
  exact h1.add (continuous_const.mul hφ.continuous)

theorem testFn_compactSupport (V : ColumnEngine.ConormalGenerator) {φ : Phys → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (testFn V φ) := by
  refine HasCompactSupport.intro hc fun x hx => ?_
  have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h2 : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [testFn, ColumnEngine.ConormalGenerator.testDerivative, h1, h2]

theorem slice_memLp (u : Phys × Phys → B) (hu : MemLp u 2 (volume : Measure (Phys × Phys))) :
    ∀ᵐ y ∂(volume : Measure Phys), MemLp (fun x => u (x, y)) 2 (volume : Measure Phys) := by
  have h1 : Integrable (fun p : Phys × Phys => ‖u p‖ ^ 2) (volume : Measure (Phys × Phys)) :=
    hu.integrable_norm_pow (by norm_num)
  rw [Measure.volume_eq_prod] at h1
  have h2 := h1.prod_left_ae
  have h3 : ∀ᵐ y ∂(volume : Measure Phys), AEStronglyMeasurable (fun x => u (x, y)) (volume : Measure Phys) := by
    rw [Measure.volume_eq_prod] at hu
    exact hu.aestronglyMeasurable.prodMk_right
  filter_upwards [h2, h3] with y hy1 hy2
  exact (memLp_two_iff_integrable_sq_norm hy2).2 hy1


/-- The evaluation pairing of a pair of `L²` test data against a slice pair. -/
def Xi (g h : Phys → B) (p : Lp ℝ 2 (volume : Measure Phys) × Lp ℝ 2 (volume : Measure Phys)) : B :=
  (∫ x, p.1 x • g x) + ∫ x, p.2 x • h x

theorem pair_sub {g : Phys → B} (hg : MemLp g 2 (volume : Measure Phys))
    (p q : Lp ℝ 2 (volume : Measure Phys)) :
    ‖(∫ x, p x • g x) - ∫ x, q x • g x‖ ≤ ‖p - q‖ * (eLpNorm g 2 volume).toReal := by
  have hp := Lp.memLp p
  have hq := Lp.memLp q
  rw [← integral_sub (pairing_integrable hp hg) (pairing_integrable hq hg)]
  have e : ∀ x, p x • g x - q x • g x = (p x - q x) • g x := fun x => (sub_smul _ _ _).symm
  simp_rw [e]
  have hpq : MemLp (fun x => p x - q x) 2 (volume : Measure Phys) := hp.sub hq
  refine (pairing_bound hpq hg).trans ?_
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) ENNReal.toReal_nonneg
  rw [Lp.norm_def]
  congr 1
  exact eLpNorm_congr_ae (Lp.coeFn_sub p q).symm

theorem Xi_sub {g h : Phys → B} (hg : MemLp g 2 (volume : Measure Phys))
    (hh : MemLp h 2 (volume : Measure Phys))
    (p q : Lp ℝ 2 (volume : Measure Phys) × Lp ℝ 2 (volume : Measure Phys)) :
    ‖Xi g h p - Xi g h q‖ ≤
      dist p q * ((eLpNorm g 2 volume).toReal + (eLpNorm h 2 volume).toReal) := by
  have e : Xi g h p - Xi g h q = ((∫ x, p.1 x • g x) - ∫ x, q.1 x • g x) +
      ((∫ x, p.2 x • h x) - ∫ x, q.2 x • h x) := by
    unfold Xi; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := pair_sub hg p.1 q.1
  have h2 := pair_sub hh p.2 q.2
  have d1 : ‖p.1 - q.1‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have d2 : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have n1 := (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm g 2 (volume : Measure Phys)).toReal)
  have n2 := (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm h 2 (volume : Measure Phys)).toReal)
  nlinarith [mul_le_mul_of_nonneg_right d1 n1, mul_le_mul_of_nonneg_right d2 n2]


/-- Smooth compactly supported test functions inside `Ω`. -/
abbrev TestFn (Ω : Set Phys) : Type :=
  {φ : Phys → ℝ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- The `L²` data `(testFn V φ, φ)` of a test function. -/
def psi (V : ColumnEngine.ConormalGenerator) {Ω : Set Phys} (φ : TestFn Ω) :
    Lp ℝ 2 (volume : Measure Phys) × Lp ℝ 2 (volume : Measure Phys) :=
  (((testFn_continuous V φ.2.1).memLp_of_hasCompactSupport (p := 2) (μ := volume)
      (testFn_compactSupport V φ.2.2.1)).toLp (testFn V φ.1),
   (φ.2.1.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) φ.2.2.1).toLp φ.1)

theorem Xi_psi (V : ColumnEngine.ConormalGenerator) {Ω : Set Phys} (φ : TestFn Ω) (g h : Phys → B) :
    Xi g h (psi V φ) = (∫ x, testFn V φ.1 x • g x) + ∫ x, φ.1 x • h x := by
  unfold Xi psi
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((testFn_continuous V φ.2.1).memLp_of_hasCompactSupport
      (p := 2) (μ := volume) (testFn_compactSupport V φ.2.2.1))] with x hx
    simp only [hx]
  · refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (φ.2.1.continuous.memLp_of_hasCompactSupport
      (p := 2) (μ := volume) φ.2.2.1)] with x hx
    simp only [hx]

theorem conormalSlice_holds : conormalSlice_slice_weakDeriv_statement := by
  intro B _ _ _ _ V Ω hΩ U W u w hu hw hUu hWw hW
  classical
  -- every test function gives an a.e. identity of slices
  have hone : ∀ φ : TestFn Ω, ∀ᵐ y ∂(volume : Measure Phys),
      (∫ x, testFn V φ.1 x • u (x, y)) + ∫ x, φ.1 x • w (x, y) = 0 := by
    intro φ
    have hW' : (∫ x : Phys, testFn V φ.1 x • U x : Lp B 2 (volume : Measure Phys)) =
        -∫ x : Phys, φ.1 x • W x := hW φ.1 φ.2.1 φ.2.2.1 φ.2.2.2
    have s1 := slice_integral U u hu hUu _ (testFn_continuous V φ.2.1) (testFn_compactSupport V φ.2.2.1)
    have s2 := slice_integral W w hw hWw φ.1 φ.2.1.continuous φ.2.2.1
    have s3 := Lp.coeFn_neg (∫ x : Phys, φ.1 x • W x : Lp B 2 (volume : Measure Phys))
    filter_upwards [s1, s2, s3] with y h1 h2 h3
    have : (⇑(∫ x : Phys, testFn V φ.1 x • U x : Lp B 2 (volume : Measure Phys))) y =
        (⇑(-∫ x : Phys, φ.1 x • W x : Lp B 2 (volume : Measure Phys))) y := by rw [hW']
    rw [h1, h3] at this
    simp only [Pi.neg_apply, h2] at this
    simp only [this, neg_add_cancel]
  -- a countable family of test functions dense for the `L²` data
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have h1c : SecondCountableTopology (Lp ℝ 2 (volume : Measure Phys)) := Lp.SecondCountableTopology
  have h2c : SecondCountableTopology (Lp ℝ 2 (volume : Measure Phys) × Lp ℝ 2 (volume : Measure Phys)) := inferInstance
  have hsep : TopologicalSpace.SeparableSpace (Set.range (psi V (Ω := Ω))) := inferInstance
  obtain ⟨T, hTc, hTsub, hTd⟩ := TopologicalSpace.exists_countable_dense_subset (Set.range (psi V (Ω := Ω)))
  have hpre : ∀ t : T, ∃ φ : TestFn Ω, psi V φ = t := fun t => hTsub t.2
  choose ι hι using hpre
  have : Countable T := hTc.to_subtype
  have hall : ∀ᵐ y ∂(volume : Measure Phys), ∀ t : T,
      (∫ x, testFn V (ι t).1 x • u (x, y)) + ∫ x, (ι t).1 x • w (x, y) = 0 :=
    ae_all_iff.2 fun t => hone (ι t)
  filter_upwards [slice_memLp u hu, slice_memLp w hw, hall] with y hu_y hw_y hD
  intro φ hφ hcφ hsub
  let φ' : TestFn Ω := ⟨φ, hφ, hcφ, hsub⟩
  have hzero : ‖Xi (fun x => u (x, y)) (fun x => w (x, y)) (psi V φ')‖ = 0 := by
    set C := (eLpNorm (fun x => u (x, y)) 2 (volume : Measure Phys)).toReal +
      (eLpNorm (fun x => w (x, y)) 2 (volume : Measure Phys)).toReal with hC
    have hC0 : 0 ≤ C := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    by_contra hne
    have hpos : 0 < ‖Xi (fun x => u (x, y)) (fun x => w (x, y)) (psi V φ')‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set η := ‖Xi (fun x => u (x, y)) (fun x => w (x, y)) (psi V φ')‖ with hη
    have hε : 0 < η / (2 * (C + 1)) := by positivity
    obtain ⟨t, htT, hdist⟩ := Metric.mem_closure_iff.1 (hTd (Set.mem_range_self φ')) _ hε
    have hXt : Xi (fun x => u (x, y)) (fun x => w (x, y)) t = 0 := by
      have e : psi V (ι ⟨t, htT⟩) = t := hι ⟨t, htT⟩
      have h0 : Xi (fun x => u (x, y)) (fun x => w (x, y)) (psi V (ι ⟨t, htT⟩)) = 0 := by
        rw [Xi_psi]
        exact hD ⟨t, htT⟩
      rwa [e] at h0
    have hb := Xi_sub hu_y hw_y (psi V φ') t
    rw [hXt, sub_zero] at hb
    have h1 : dist (psi V φ') t * C ≤ η / (2 * (C + 1)) * C :=
      mul_le_mul_of_nonneg_right hdist.le hC0
    have h2 : η / (2 * (C + 1)) * C < η := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hz : Xi (fun x => u (x, y)) (fun x => w (x, y)) (psi V φ') = 0 := norm_eq_zero.1 hzero
  rw [Xi_psi] at hz
  exact eq_neg_of_add_eq_zero_left hz

end ConormalSlice

/-- **`ConormalSlice`: slicing an `L²_y`-valued conormal weak derivative.** -/
theorem conormalSlice_slice_weakDeriv_holds : conormalSlice_slice_weakDeriv_statement := ConormalSlice.conormalSlice_holds

end ThermalCrystals.Ground
