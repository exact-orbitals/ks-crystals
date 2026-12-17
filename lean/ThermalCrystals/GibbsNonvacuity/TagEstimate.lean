import ThermalCrystals.GibbsNonvacuity.KineticHeat

/-! # The tagged three-dimensional estimate

For one tagged electron `i`, a kernel `g ∈ L²(cell)` evaluated at the displacement of
the tag from a point `τ x` that does not move with the tag satisfies
`‖g((x i) - τ x) u‖ ≤ ‖g‖ √A ‖u + 2 T u‖` on the physical H² domain, where
`A = ∑ₘ (1 + 2 kin m)⁻²` is a convergent three-dimensional lattice sum.
Fubini over the tag coordinate and the absolutely convergent Fourier series in that
coordinate give the estimate. It is not a Sobolev embedding of the whole
configuration space.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal

namespace ThermalCrystals.GibbsNonvacuity

variable {N : ℕ}

/-! ## Averaging over translations of the tag -/

/-- Translate the spatial coordinate of particle `i` by `a`. -/
def shiftTag (i : Fin N) (a : Cell) (j : Fin N) (q : Cell × Fin 2) : Cell × Fin 2 :=
  if j = i then (q.1 + a, q.2) else q

theorem cell_add_preserving (S : Lattice) (a : Cell) :
    MeasurePreserving (fun θ : Cell => θ + a) (cellMeasure S) (cellMeasure S) := by
  have h : MeasurePreserving (fun θ : Cell => θ + a) μcell μcell := by
    unfold μcell; exact measurePreserving_add_right _ _
  simpa only [cellMeasure] using h.smul_measure (ENNReal.ofReal S.vol)

theorem shiftTag_preserving (S : Lattice) (i : Fin N) (a : Cell) :
    MeasurePreserving (fun (x : Fin N → Cell × Fin 2) j => shiftTag i a j (x j))
      (fermionConfigMeasure S N) (fermionConfigMeasure S N) := by
  apply measurePreserving_pi
  intro j
  by_cases h : j = i
  · have e : shiftTag i a j = Prod.map (fun θ : Cell => θ + a) id := by
      funext q; simp [shiftTag, h]; rfl
    rw [e]
    exact (cell_add_preserving S a).prod (MeasurePreserving.id _)
  · have e : shiftTag i a j = id := by funext q; simp [shiftTag, h]
    rw [e]
    exact MeasurePreserving.id _

theorem shiftTag_eq_update (i : Fin N) (a : Cell) (x : Fin N → Cell × Fin 2) :
    (fun j => shiftTag i a j (x j)) = Function.update x i ((x i).1 + a, (x i).2) := by
  funext j
  by_cases h : j = i
  · subst h; simp [shiftTag]
  · simp [shiftTag, h, Function.update_of_ne h]

instance : IsProbabilityMeasure μcell := by unfold μcell; infer_instance

/-- Fubini over the tag: a kernel of the tag displacement factors out of any weight
that does not move with the tag. -/
theorem tag_lintegral (S : Lattice) (i : Fin N) (τ : (Fin N → Cell × Fin 2) → Cell)
    (hτm : Measurable τ) (hτ : ∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x)
    (Φ : (Fin N → Cell × Fin 2) → ℝ≥0∞) (hΦm : Measurable Φ)
    (hΦ : ∀ x θ, Φ (Function.update x i (θ, (x i).2)) = Φ x)
    (h : Cell → ℝ≥0∞) (hhm : Measurable h) :
    ∫⁻ x, h ((x i).1 - τ x) * Φ x ∂fermionConfigMeasure S N =
      (∫⁻ θ, h θ ∂μcell) * ∫⁻ x, Φ x ∂fermionConfigMeasure S N := by
  set μ := fermionConfigMeasure S N
  let F := fun x : Fin N → Cell × Fin 2 => h ((x i).1 - τ x) * Φ x
  have hFm : Measurable F := by
    apply Measurable.mul _ hΦm
    exact hhm.comp ((measurable_fst.comp (measurable_pi_apply i)).sub hτm)
  have hshift (a : Cell) : ∫⁻ x, F x ∂μ = ∫⁻ x, h ((x i).1 + a - τ x) * Φ x ∂μ := by
    rw [← (shiftTag_preserving S i a).lintegral_comp hFm]
    apply lintegral_congr
    intro x
    simp only [F, shiftTag_eq_update, Function.update_self, hτ, hΦ]
  have hmeas : AEMeasurable (Function.uncurry fun (a : Cell) (x : Fin N → Cell × Fin 2) =>
      h ((x i).1 + a - τ x) * Φ x) (μcell.prod μ) := by
    apply Measurable.aemeasurable
    apply Measurable.mul
    · exact hhm.comp (((measurable_fst.comp ((measurable_pi_apply i).comp measurable_snd)).add
        measurable_fst).sub (hτm.comp measurable_snd))
    · exact hΦm.comp measurable_snd
  calc ∫⁻ x, F x ∂μ = ∫⁻ (a : Cell), ∫⁻ x, F x ∂μ ∂μcell := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ (a : Cell), ∫⁻ x, h ((x i).1 + a - τ x) * Φ x ∂μ ∂μcell := by
        congr 1; funext a; exact hshift a
    _ = ∫⁻ x, ∫⁻ (a : Cell), h ((x i).1 + a - τ x) * Φ x ∂μcell ∂μ :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ x, (∫⁻ θ, h θ ∂μcell) * Φ x ∂μ := by
        congr 1; funext x
        have hm1 : Measurable fun a : Cell => h ((x i).1 + a - τ x) :=
          hhm.comp ((measurable_const.add measurable_id).sub measurable_const)
        rw [lintegral_mul_const (Φ x) hm1]
        congr 1
        have hp : MeasurePreserving (fun a : Cell => a + ((x i).1 - τ x)) μcell μcell := by
          unfold μcell; exact measurePreserving_add_right _ _
        rw [← hp.lintegral_comp hhm]
        congr 1; funext a; congr 1; abel
    _ = _ := lintegral_const_mul _ hΦm

/-! ## Characters along the tag -/

theorem fourier_add_arg (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem mFourier_add_arg (n : Fin 3 → ℤ) (x y : Cell) :
    UnitAddTorus.mFourier n (x + y) = UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_add_arg,
    Finset.prod_mul_distrib]

/-- Moving the tag multiplies a plane wave by the character of its tag frequency. -/
theorem modeValue_update (S : Lattice) (s : SectorSpin N) (n : SectorFreq N)
    (x : Fin N → Cell × Fin 2) (i : Fin N) (θ : Cell) :
    sectorModeValue S s n (Function.update x i (θ, (x i).2)) =
      UnitAddTorus.mFourier (n i) (θ - (x i).1) * sectorModeValue S s n x := by
  classical
  rw [sectorModeValue_eq, sectorModeValue_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i,
      (constantOrbitalValue S * UnitAddTorus.mFourier (n j) ((Function.update x i (θ, (x i).2)) j).1) *
        (if ((Function.update x i (θ, (x i).2)) j).2 = s j then 1 else 0)) =
      ∏ j ∈ Finset.univ.erase i, (constantOrbitalValue S * UnitAddTorus.mFourier (n j) (x j).1) *
        (if (x j).2 = s j then 1 else 0) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  have hθ : θ = (θ - (x i).1) + (x i).1 := by abel
  conv_lhs => rw [hθ, mFourier_add_arg]
  simp only [add_sub_cancel_right]
  ring

end ThermalCrystals.GibbsNonvacuity

namespace ThermalCrystals.GibbsNonvacuity

variable {N : ℕ}

/-! ## The three-dimensional lattice sum -/

/-- The weight `1 + 2 kin m` of one tag frequency. -/
def tagWeight (S : Lattice) (m : Fin 3 → ℤ) : ℝ := 1 + 2 * S.kin 0 m

theorem tagWeight_pos (S : Lattice) (m : Fin 3 → ℤ) : 0 < tagWeight S m := by
  have := kin_nonneg S m; unfold tagWeight; linarith

private theorem one_dim_summable :
    Summable fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-(2/3 : ℝ)) := by
  have hb := Real.summable_abs_int_rpow (b := 4/3) (by norm_num)
  have hz : Summable fun k : ℤ => if k = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hb.add hz)
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    simp only [hk, if_false, add_zero]
    have h1 : (|(k : ℝ)| ^ 2) ^ (-(2/3 : ℝ)) = |(k : ℝ)| ^ (-(4/3 : ℝ)) := by
      rw [← Real.rpow_natCast_mul hk'.le]; norm_num
    rw [← h1, sq_abs]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

theorem tagWeight_summable (S : Lattice) :
    Summable fun m : Fin 3 → ℤ => (tagWeight S m ^ 2)⁻¹ := by
  set c := kinCoercConst S
  have hc : 0 < c := kinCoercConst_pos S
  set d := min 1 (2 * c) / (1 + 12 * c)
  have hd : 0 < d := div_pos (lt_min one_pos (by linarith)) (by linarith)
  have hprod := product_summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ (-(2/3 : ℝ)))
    (fun k => by positivity) one_dim_summable 3
  refine Summable.of_nonneg_of_le (fun m => by have := tagWeight_pos S m; positivity)
    (fun m => ?_) (hprod.mul_left (d ^ 2)⁻¹)
  set s : ℝ := ∑ j, ((m j : ℝ)) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlow := kin_ge_of_mem_BZ S zero_mem_BZ m
  have hK := kin_nonneg S m
  -- linear comparison `1 + 2 kin ≥ d (1 + s)`
  have hw : d * (1 + s) ≤ tagWeight S m := by
    unfold tagWeight
    have hmin1 : min 1 (2 * c) ≤ 1 := min_le_left _ _
    have hmin2 : min 1 (2 * c) ≤ 2 * c := min_le_right _ _
    have hmin0 : 0 < min 1 (2 * c) := lt_min one_pos (by linarith)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  -- `(1 + s)^2 ≥ ∏ (1 + m_j²)^(2/3)`
  have hprodle : (∏ j, (1 + ((m j : ℤ) : ℝ) ^ 2) ^ (-(2/3 : ℝ))) ≥ ((1 + s) ^ 2)⁻¹ := by
    have hj (j : Fin 3) : (1 + s) ^ (-(2/3 : ℝ)) ≤ (1 + ((m j : ℤ) : ℝ) ^ 2) ^ (-(2/3 : ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
      have : ((m j : ℝ)) ^ 2 ≤ s :=
        Finset.single_le_sum (f := fun j => ((m j : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      linarith
    calc ((1 + s) ^ 2)⁻¹ = ∏ _j : Fin 3, (1 + s) ^ (-(2/3 : ℝ)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_mul_natCast (by positivity),
            show (-(2/3 : ℝ)) * ((3 : ℕ) : ℝ) = -2 by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_two]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => hj j)
  have hW := tagWeight_pos S m
  calc (tagWeight S m ^ 2)⁻¹ ≤ (d ^ 2)⁻¹ * ((1 + s) ^ 2)⁻¹ := by
        rw [← mul_inv, ← mul_pow]
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hw 2
    _ ≤ (d ^ 2)⁻¹ * ∏ j, (1 + ((m j : ℤ) : ℝ) ^ 2) ^ (-(2/3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprodle (by positivity)

/-- The lattice constant `A = ∑ₘ (1 + 2 kin m)⁻²`. -/
def tagConst (S : Lattice) : ℝ := ∑' m : Fin 3 → ℤ, (tagWeight S m ^ 2)⁻¹

theorem tagConst_nonneg (S : Lattice) : 0 ≤ tagConst S :=
  tsum_nonneg fun m => by have := tagWeight_pos S m; positivity

/-! ## The product rule for one tag -/

theorem eLpNorm_tag_mul (S : Lattice) (i : Fin N) (τ : (Fin N → Cell × Fin 2) → Cell)
    (hτm : Measurable τ) (hτ : ∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x)
    (g : Cell → ℂ) (hg : Measurable g) (U : (Fin N → Cell × Fin 2) → ℂ) (hU : Measurable U)
    (hUi : ∀ x θ, ‖U (Function.update x i (θ, (x i).2))‖ = ‖U x‖) :
    eLpNorm (fun x => g ((x i).1 - τ x) * U x) 2 (fermionConfigMeasure S N) =
      eLpNorm g 2 μcell * eLpNorm U 2 (fermionConfigMeasure S N) := by
  have hm1 : Measurable fun x : Fin N → Cell × Fin 2 => g ((x i).1 - τ x) * U x :=
    (hg.comp ((measurable_fst.comp (measurable_pi_apply i)).sub hτm)).mul hU
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hm1.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hU.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ (2 : ℝ≥0∞).toReal)]
  apply tag_lintegral S i τ hτm hτ _ ((hU.enorm).pow_const _) _ _ ((hg.enorm).pow_const _)
  intro x θ
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, hUi]

end ThermalCrystals.GibbsNonvacuity

namespace ThermalCrystals.GibbsNonvacuity

variable {N : ℕ}

/-! ## Finite plane-wave sums -/

/-- A finite plane-wave sum as an explicit continuous function. -/
def modeSum (S : Lattice) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ)
    (x : Fin N → Cell × Fin 2) : ℂ :=
  ∑ p ∈ F, c p * sectorModeValue S p.1 p.2 x

theorem modeSum_measurable (S : Lattice) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ) :
    Measurable (modeSum S F c) := by
  unfold modeSum
  exact Finset.measurable_sum _ fun p _ =>
    measurable_const.mul (sectorModeContinuous S p.1 p.2).continuous.measurable

theorem modeSum_ae (S : Lattice) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ) :
    ⇑(∑ p ∈ F, c p • sectorMode S p.1 p.2) =ᵐ[fermionConfigMeasure S N] modeSum S F c := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S N)] with x hx
    simp only [Finset.sum_empty, modeSum]
    rw [hx]; rfl
  | insert p F hp ih =>
    rw [Finset.sum_insert hp]
    filter_upwards [Lp.coeFn_add (c p • sectorMode S p.1 p.2) (∑ q ∈ F, c q • sectorMode S q.1 q.2),
      Lp.coeFn_smul (c p) (sectorMode S p.1 p.2), sectorMode_apply_ae S p.1 p.2, ih]
      with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, modeSum, modeSum, Finset.sum_insert hp,
      smul_eq_mul]

theorem norm_modeSum_lp (S : Lattice) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ) :
    ‖∑ p ∈ F, c p • sectorMode S p.1 p.2‖ ^ 2 = ∑ p ∈ F, ‖c p‖ ^ 2 := by
  have h := (modes_orthonormal (N := N) S).inner_sum c c F
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' := congrArg Complex.re h
  simp only [Complex.conj_mul', Complex.re_sum] at h'
  norm_cast at h'

theorem eLpNorm_modeSum (S : Lattice) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ) :
    eLpNorm (modeSum S F c) 2 (fermionConfigMeasure S N) =
      ENNReal.ofReal (Real.sqrt (∑ p ∈ F, ‖c p‖ ^ 2)) := by
  rw [← eLpNorm_congr_ae (modeSum_ae S F c), ← norm_modeSum_lp,
    Real.sqrt_sq (norm_nonneg _), Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

theorem norm_mFourier_apply (n : Fin 3 → ℤ) (x : Cell) : ‖UnitAddTorus.mFourier n x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

theorem modeSum_fiber_update (S : Lattice) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ)
    (i : Fin N) (m : Fin 3 → ℤ) (x : Fin N → Cell × Fin 2) (θ : Cell) :
    ‖modeSum S (F.filter fun p => p.2 i = m) c (Function.update x i (θ, (x i).2))‖ =
      ‖modeSum S (F.filter fun p => p.2 i = m) c x‖ := by
  have h : modeSum S (F.filter fun p => p.2 i = m) c (Function.update x i (θ, (x i).2)) =
      UnitAddTorus.mFourier m (θ - (x i).1) * modeSum S (F.filter fun p => p.2 i = m) c x := by
    unfold modeSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [modeValue_update, (Finset.mem_filter.mp hp).2]
    ring
  rw [h, norm_mul, norm_mFourier_apply, one_mul]

/-- The tagged estimate for finite plane-wave sums. -/
theorem tag_bound_finite (S : Lattice) (i : Fin N) (τ : (Fin N → Cell × Fin 2) → Cell)
    (hτm : Measurable τ) (hτ : ∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x)
    (g : Cell → ℂ) (hg : Measurable g) (F : Finset (ModeIdx N)) (c : ModeIdx N → ℂ) :
    eLpNorm (fun x => g ((x i).1 - τ x) * modeSum S F c x) 2 (fermionConfigMeasure S N) ≤
      eLpNorm g 2 μcell * ENNReal.ofReal
        (Real.sqrt (tagConst S * ∑ p ∈ F, tagWeight S (p.2 i) ^ 2 * ‖c p‖ ^ 2)) := by
  classical
  set I := F.image fun p => p.2 i
  let Fm (m : Fin 3 → ℤ) := F.filter fun p => p.2 i = m
  let r (m : Fin 3 → ℤ) := Real.sqrt (∑ p ∈ Fm m, ‖c p‖ ^ 2)
  have hsplit : (fun x => g ((x i).1 - τ x) * modeSum S F c x) =
      ∑ m ∈ I, fun x => g ((x i).1 - τ x) * modeSum S (Fm m) c x := by
    funext x
    rw [Finset.sum_apply, ← Finset.mul_sum]
    congr 1
    unfold modeSum
    exact (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
  have hterm (m : Fin 3 → ℤ) :
      eLpNorm (fun x => g ((x i).1 - τ x) * modeSum S (Fm m) c x) 2 (fermionConfigMeasure S N) =
        eLpNorm g 2 μcell * ENNReal.ofReal (r m) := by
    rw [eLpNorm_tag_mul S i τ hτm hτ g hg _ (modeSum_measurable S _ c)
      (modeSum_fiber_update S F c i m), eLpNorm_modeSum]
  have hr2 (m : Fin 3 → ℤ) : r m ^ 2 = ∑ p ∈ Fm m, ‖c p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun m => (tagWeight S m)⁻¹)
    (fun m => tagWeight S m * r m)
  have hprod (m : Fin 3 → ℤ) : (tagWeight S m)⁻¹ * (tagWeight S m * r m) = r m := by
    have := (tagWeight_pos S m).ne'
    field_simp
  simp only [hprod] at hcs
  have hA : (∑ m ∈ I, ((tagWeight S m)⁻¹) ^ 2) ≤ tagConst S := by
    simp only [inv_pow]
    exact (tagWeight_summable S).sum_le_tsum I (fun m _ => by
      have := tagWeight_pos S m; positivity)
  have hB : (∑ m ∈ I, (tagWeight S m * r m) ^ 2) =
      ∑ p ∈ F, tagWeight S (p.2 i) ^ 2 * ‖c p‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := I) (g := fun p => p.2 i)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    apply Finset.sum_congr rfl
    intro m _
    rw [mul_pow, hr2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hreal : (∑ m ∈ I, r m) ≤
      Real.sqrt (tagConst S * ∑ p ∈ F, tagWeight S (p.2 i) ^ 2 * ‖c p‖ ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    calc (∑ m ∈ I, r m) ^ 2 ≤ (∑ m ∈ I, ((tagWeight S m)⁻¹) ^ 2) *
          ∑ m ∈ I, (tagWeight S m * r m) ^ 2 := hcs
      _ ≤ tagConst S * ∑ p ∈ F, tagWeight S (p.2 i) ^ 2 * ‖c p‖ ^ 2 := by
        rw [hB]
        exact mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun p _ => by positivity)
  rw [hsplit]
  calc eLpNorm (∑ m ∈ I, fun x => g ((x i).1 - τ x) * modeSum S (Fm m) c x) 2
        (fermionConfigMeasure S N)
      ≤ ∑ m ∈ I, eLpNorm (fun x => g ((x i).1 - τ x) * modeSum S (Fm m) c x) 2
        (fermionConfigMeasure S N) := eLpNorm_sum_le (by norm_num)
    _ = ∑ m ∈ I, eLpNorm g 2 μcell * ENNReal.ofReal (r m) :=
        Finset.sum_congr rfl fun m _ => hterm m
    _ = eLpNorm g 2 μcell * ENNReal.ofReal (∑ m ∈ I, r m) := by
        rw [← Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun m _ => Real.sqrt_nonneg _)]
    _ ≤ _ := by gcongr

end ThermalCrystals.GibbsNonvacuity

namespace ThermalCrystals.GibbsNonvacuity

variable {N : ℕ}

/-! ## Passage from finite plane-wave sums to the H² domain -/

theorem truncate_eq_sum (S : Lattice) (M : ℕ) (u : SpaceSpinL2 S N) :
    sectorTruncate S M u = ∑ p ∈ (Finset.univ ×ˢ sectorCutoff N M : Finset (ModeIdx N)),
      sectorCoeff S u p.1 p.2 • sectorMode S p.1 p.2 := by
  rw [sectorTruncate, Finset.sum_product]

theorem tagWeight_le_symbol (S : Lattice) (n : SectorFreq N) (i : Fin N) :
    tagWeight S (n i) ≤ 1 + 2 * sectorSymbol S n := by
  unfold tagWeight sectorSymbol
  have : S.kin 0 (n i) ≤ ∑ j, S.kin 0 (n j) :=
    Finset.single_le_sum (fun j _ => kin_nonneg S (n j)) (Finset.mem_univ i)
  linarith

theorem weighted_mass_le (S : Lattice) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) (i : Fin N)
    (F : Finset (ModeIdx N)) :
    ∑ p ∈ F, tagWeight S (p.2 i) ^ 2 * ‖sectorCoeff S u p.1 p.2‖ ^ 2 ≤
      (‖u‖ + 2 * ‖sectorKinOp S u hu‖) ^ 2 := by
  set w := u + (2 : ℂ) • sectorKinOp S u hu
  have hw (p : ModeIdx N) : ‖sectorCoeff S w p.1 p.2‖ ^ 2 =
      (1 + 2 * sectorSymbol S p.2) ^ 2 * ‖sectorCoeff S u p.1 p.2‖ ^ 2 := by
    simp only [w, sectorCoeff_add, sectorCoeff_smul, sectorCoeff_kinOp]
    rw [show sectorCoeff S u p.1 p.2 + 2 * ((sectorSymbol S p.2 : ℂ) * sectorCoeff S u p.1 p.2) =
        ((1 + 2 * sectorSymbol S p.2 : ℝ) : ℂ) * sectorCoeff S u p.1 p.2 by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by have := sectorSymbol_nonneg S p.2; linarith), mul_pow]
  calc ∑ p ∈ F, tagWeight S (p.2 i) ^ 2 * ‖sectorCoeff S u p.1 p.2‖ ^ 2
      ≤ ∑ p ∈ F, ‖sectorCoeff S w p.1 p.2‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro p _
        rw [hw]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (tagWeight_pos S _).le (tagWeight_le_symbol S p.2 i) 2) (sq_nonneg _)
    _ ≤ ‖w‖ ^ 2 := sum_le_hasSum F (fun _ _ => sq_nonneg _) (modes_mass S w)
    _ ≤ (‖u‖ + 2 * ‖sectorKinOp S u hu‖) ^ 2 := by
        have h : ‖w‖ ≤ ‖u‖ + 2 * ‖sectorKinOp S u hu‖ := by
          calc ‖w‖ ≤ ‖u‖ + ‖(2 : ℂ) • sectorKinOp S u hu‖ := norm_add_le _ _
            _ = _ := by rw [norm_smul]; norm_num
        exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **The tagged estimate.** For every state in the H² domain, multiplication by
`g((x i) - τ x)` is bounded by the L² norm of `g` times the graph norm of `u`. -/
theorem tag_bound (S : Lattice) (i : Fin N) (τ : (Fin N → Cell × Fin 2) → Cell)
    (hτm : Measurable τ) (hτ : ∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x)
    (g : Cell → ℂ) (hg : Measurable g) (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    eLpNorm (fun x => g ((x i).1 - τ x) * u x) 2 (fermionConfigMeasure S N) ≤
      eLpNorm g 2 μcell * ENNReal.ofReal
        (Real.sqrt (tagConst S) * (‖u‖ + 2 * ‖sectorKinOp S u hu‖)) := by
  classical
  set μ := fermionConfigMeasure S N
  let c : ModeIdx N → ℂ := fun p => sectorCoeff S u p.1 p.2
  let F (M : ℕ) : Finset (ModeIdx N) := Finset.univ ×ˢ sectorCutoff N M
  let f (M : ℕ) := modeSum S (F M) c
  have hgm : Measurable fun x : Fin N → Cell × Fin 2 => g ((x i).1 - τ x) :=
    hg.comp ((measurable_fst.comp (measurable_pi_apply i)).sub hτm)
  have hfae (M : ℕ) : ⇑(sectorTruncate S M u) =ᵐ[μ] f M := by
    rw [truncate_eq_sum]
    exact modeSum_ae S (F M) c
  have hconv : Tendsto (fun M => eLpNorm (f M - ⇑u) 2 μ) atTop (𝓝 0) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ u).mp (sectorTruncate_tendsto_L2 S u)
    refine h.congr fun M => eLpNorm_congr_ae ?_
    filter_upwards [hfae M] with x hx
    simp only [Pi.sub_apply, hx]
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv).exists_seq_tendsto_ae
  have hA : 0 ≤ ‖u‖ + 2 * ‖sectorKinOp S u hu‖ := by positivity
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop)
    (f := fun k x => g ((x i).1 - τ x) * f (ns k) x)
  · refine Eventually.of_forall fun k => (tag_bound_finite S i τ hτm hτ g hg (F (ns k)) c).trans ?_
    gcongr
    rw [Real.sqrt_mul (tagConst_nonneg S)]
    gcongr
    calc Real.sqrt (∑ p ∈ F (ns k), tagWeight S (p.2 i) ^ 2 * ‖c p‖ ^ 2)
        ≤ Real.sqrt ((‖u‖ + 2 * ‖sectorKinOp S u hu‖) ^ 2) :=
          Real.sqrt_le_sqrt (weighted_mass_le S u hu i _)
      _ = _ := Real.sqrt_sq hA
  · exact fun k => (hgm.mul (modeSum_measurable S _ c)).aestronglyMeasurable
  · exact hgm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  · filter_upwards [hns] with x hx
    exact tendsto_const_nhds.mul hx

/-- The tagged product lies in L². -/
theorem tag_memLp (S : Lattice) (i : Fin N) (τ : (Fin N → Cell × Fin 2) → Cell)
    (hτm : Measurable τ) (hτ : ∀ x θ, τ (Function.update x i (θ, (x i).2)) = τ x)
    (g : Cell → ℂ) (hg : Measurable g) (hg2 : MemLp g 2 μcell)
    (u : SpaceSpinL2 S N) (hu : sectorMemH2 S u) :
    MemLp (fun x => g ((x i).1 - τ x) * u x) 2 (fermionConfigMeasure S N) := by
  exact (tag_bound S i τ hτm hτ g hg u hu).trans_lt
    (ENNReal.mul_lt_top hg2.eLpNorm_lt_top ENNReal.ofReal_lt_top)

end ThermalCrystals.GibbsNonvacuity
