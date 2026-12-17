import ThermalCrystals.Defs

/-!
# Periodic `L^s` potentials (`s > 3/2`) are Kato

For a Bravais lattice `L`, an exponent `s > 3/2` and `v : Cell → ℝ` in `L^s(μcell)`,
we prove the explicit local Kato modulus bound on balls of radius `0 < r ≤ 1`:
`∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift v y| / dist x y) ≤ ENNReal.ofReal (C * r ^ (2 - 3 / s) * ‖v‖_{L^s})`
with an explicit constant `C = katoConst L s` depending only on `L` and `s`, and deduce
`Kato L v` (`kato_of_memLp`).
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

noncomputable section

namespace ThermalCrystals

/-! ## Part 1: Inverse-distance `L^{s'}` integral on a ball in `ℝ³` -/

section BallKernel

/-- The conjugate exponent `s' = s / (s - 1)` for `s > 3/2`. -/
def conjExp (s : ℝ) : ℝ := s / (s - 1)

lemma one_lt_of_three_half_lt {s : ℝ} (hs : 3 / 2 < s) : 1 < s := by linarith

lemma holderConjugate_conjExp {s : ℝ} (hs : 3 / 2 < s) : s.HolderConjugate (conjExp s) := by
  refine Real.holderConjugate_iff.mpr ⟨one_lt_of_three_half_lt hs, ?_⟩
  have hs1 : s - 1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  unfold conjExp
  field_simp
  ring

lemma conjExp_pos {s : ℝ} (hs : 3 / 2 < s) : 0 < conjExp s :=
  (holderConjugate_conjExp hs).symm.pos

lemma conjExp_lt_three {s : ℝ} (hs : 3 / 2 < s) : conjExp s < 3 := by
  unfold conjExp
  have hs1 : 0 < s - 1 := by linarith
  rw [div_lt_iff₀ hs1]
  linarith

lemma neg_one_lt_two_sub_conjExp {s : ℝ} (hs : 3 / 2 < s) : -1 < 2 - conjExp s := by
  linarith [conjExp_lt_three hs]

lemma three_sub_conjExp_pos {s : ℝ} (hs : 3 / 2 < s) : 0 < 3 - conjExp s := by
  linarith [conjExp_lt_three hs]

lemma three_sub_conjExp_div_eq {s : ℝ} (hs : 3 / 2 < s) :
    (3 - conjExp s) / conjExp s = 2 - 3 / s := by
  unfold conjExp
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma two_sub_three_div_pos {s : ℝ} (hs : 3 / 2 < s) : 0 < 2 - 3 / s := by
  have hs0 : 0 < s := by linarith
  rw [sub_pos, div_lt_iff₀ hs0]
  linarith

lemma finrank_phys : Module.finrank ℝ Phys = 3 := by
  simp [Phys]

/-- On `B(0, r) ⊆ ℝ³`, `‖z‖ ^ (-s')` is integrable when `s' < 3`. -/
lemma integrableOn_norm_rpow_ball {s r : ℝ} (hs : 3 / 2 < s) :
    IntegrableOn (fun z : Phys => ‖z‖ ^ (-conjExp s)) (Metric.ball 0 r) volume := by
  refine (MeasureTheory.integrableOn_fun_norm_addHaar
    (μ := (volume : Measure Phys)) (f := fun τ : ℝ => τ ^ (-conjExp s))).mpr ?_
  rw [finrank_phys]
  have hint : IntervalIntegrable (fun τ : ℝ => τ ^ (2 - conjExp s)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (neg_one_lt_two_sub_conjExp hs)
  have hintOn : IntegrableOn (fun τ : ℝ => τ ^ (2 - conjExp s)) (Ioo 0 r) volume :=
    hint.1.mono_set Ioo_subset_Ioc_self
  refine hintOn.congr_fun (fun τ hτ => ?_) measurableSet_Ioo
  have hτ0 : 0 < τ := hτ.1
  simp only [Nat.reduceSub, smul_eq_mul]
  rw [← rpow_natCast τ 2, ← rpow_add hτ0]
  ring_nf

/-- Value of `∫ z in B(0, r), ‖z‖ ^ (-s')` in `ℝ³` for `s > 3/2` and `r > 0`. -/
lemma integral_norm_rpow_ball {s r : ℝ} (hs : 3 / 2 < s) (hr : 0 < r) :
    ∫ z in Metric.ball (0 : Phys) r, ‖z‖ ^ (-conjExp s) =
      4 * Real.pi * r ^ (3 - conjExp s) / (3 - conjExp s) := by
  set f : ℝ → ℝ := (Iio r).indicator (fun τ => τ ^ (-conjExp s)) with hfdef
  have h_ind : ∀ z : Phys, (Metric.ball (0 : Phys) r).indicator (fun z : Phys => ‖z‖ ^ (-conjExp s)) z =
      f ‖z‖ := by
    intro z
    simp only [hfdef, indicator, mem_Iio, Metric.mem_ball, dist_zero_right]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [h_ind]
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Phys)) f]
  rw [finrank_phys]
  have hvol : (volume : Measure Phys).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  have hIoi : ∫ τ in Ioi (0 : ℝ), τ ^ (3 - 1) • f τ = ∫ τ in Ioo (0 : ℝ) r, τ ^ (2 - conjExp s) := by
    have hint_all : IntegrableOn (fun τ : ℝ => τ ^ (3 - 1) • f τ) (Ioi 0) volume := by
      rw [← finrank_phys]
      refine (MeasureTheory.integrable_fun_norm_addHaar
        (μ := (volume : Measure Phys)) (f := f)).mp ?_
      simp_rw [← h_ind]
      rw [integrable_indicator_iff measurableSet_ball]
      exact integrableOn_norm_rpow_ball hs
    have hint_Ioo : IntegrableOn (fun τ : ℝ => τ ^ (3 - 1) • f τ) (Ioo 0 r) volume :=
      hint_all.mono_set Ioo_subset_Ioi_self
    have hint_Ici : IntegrableOn (fun τ : ℝ => τ ^ (3 - 1) • f τ) (Ici r) volume :=
      hint_all.mono_set (Ici_subset_Ioi.mpr hr)
    have hdisj : Disjoint (Ioo (0 : ℝ) r) (Ici r) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_lt.mpr hx2 hx1.2
    rw [← Ioo_union_Ici_eq_Ioi hr,
      setIntegral_union hdisj measurableSet_Ici hint_Ioo hint_Ici]
    have hzero : ∫ τ in Ici r, τ ^ (3 - 1) • f τ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
      have hnot : ¬ τ < r := not_lt.mpr hτ
      simp [hfdef, hnot]
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    have hτ0 : 0 < τ := hτ.1
    have hτr : τ < r := hτ.2
    simp only [hfdef, indicator_of_mem (mem_Iio.mpr hτr), smul_eq_mul, Nat.reduceSub]
    rw [← rpow_natCast τ 2, ← rpow_add hτ0]
    ring_nf
  have hIoo : ∫ τ in Ioo (0 : ℝ) r, τ ^ (2 - conjExp s) = r ^ (3 - conjExp s) / (3 - conjExp s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le]
    rw [integral_rpow (Or.inl (neg_one_lt_two_sub_conjExp hs))]
    have h3 : 3 - conjExp s ≠ 0 := (three_sub_conjExp_pos hs).ne'
    rw [show 2 - conjExp s + 1 = 3 - conjExp s by ring, Real.zero_rpow h3, sub_zero]
  rw [hIoi, hIoo, hvol]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- `L^{s'}` norm of `(dist x y)⁻¹` on `Metric.ball x r` for `s > 3/2` and `r > 0`. -/
lemma lintegral_inv_dist_rpow_ball {s r : ℝ} (hs : 3 / 2 < s) (hr : 0 < r) (x : Phys) :
    (∫⁻ y in Metric.ball x r, (ENNReal.ofReal (dist x y)⁻¹) ^ conjExp s) ^ (1 / conjExp s) =
      ENNReal.ofReal ((4 * Real.pi / (3 - conjExp s)) ^ (1 / conjExp s) * r ^ (2 - 3 / s)) := by
  have hs' : 0 < conjExp s := conjExp_pos hs
  have htrans : ∫⁻ y in Metric.ball x r, (ENNReal.ofReal (dist x y)⁻¹) ^ conjExp s =
      ∫⁻ z in Metric.ball (0 : Phys) r, ENNReal.ofReal (‖z‖ ^ (-conjExp s)) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← lintegral_add_left_eq_self _ x]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Metric.ball (0 : Phys) r
    · have hxz : x + z ∈ Metric.ball x r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp only [indicator_of_mem hz, indicator_of_mem hxz, dist_self_add_right]
      rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (norm_nonneg z)) hs'.le,
        Real.inv_rpow (norm_nonneg z), Real.rpow_neg (norm_nonneg z)]
    · have hxz : x + z ∉ Metric.ball x r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      simp [indicator_of_notMem hz, indicator_of_notMem hxz]
  rw [htrans]
  have hint := integrableOn_norm_rpow_ball (r := r) hs
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => rpow_nonneg (norm_nonneg z) _)]
  rw [integral_norm_rpow_ball hs hr]
  have hc0 : 0 ≤ 4 * Real.pi * r ^ (3 - conjExp s) / (3 - conjExp s) := by
    have := three_sub_conjExp_pos hs
    have := Real.pi_pos
    positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hc0 (by positivity)]
  congr 1
  have h3 : 0 < 3 - conjExp s := three_sub_conjExp_pos hs
  rw [show 4 * Real.pi * r ^ (3 - conjExp s) / (3 - conjExp s) =
      (4 * Real.pi / (3 - conjExp s)) * r ^ (3 - conjExp s) by ring]
  rw [Real.mul_rpow (by positivity) (rpow_nonneg hr.le _)]
  rw [← Real.rpow_mul hr.le]
  rw [show (3 - conjExp s) * (1 / conjExp s) = (3 - conjExp s) / conjExp s by ring]
  rw [three_sub_conjExp_div_eq hs]

end BallKernel

/-! ## Part 2: Periodic lift `L^s` bound on a unit-scale ball -/

section PeriodicLift

variable (L : Lattice)

/-- Linear coordinate map from physical space `Phys` to reduced coordinates `Fin 3 → ℝ`,
sending `x` to `L.A⁻¹ *ᵥ x`. -/
def toCoord (x : Phys) : Fin 3 → ℝ := L.A⁻¹.mulVec (fun j => x j)

/-- Inverse coordinate map `θ ↦ WithLp.toLp 2 (L.A *ᵥ θ)` from `Fin 3 → ℝ` to `Phys`. -/
def fromCoord (θ : Fin 3 → ℝ) : Phys := WithLp.toLp 2 (L.A.mulVec θ)

lemma toCoord_fromCoord (θ : Fin 3 → ℝ) : toCoord L (fromCoord L θ) = θ := by
  simp only [toCoord, fromCoord]
  change L.A⁻¹.mulVec (L.A.mulVec θ) = θ
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ L.det_ne_zero.isUnit, Matrix.one_mulVec]

lemma fromCoord_toCoord (x : Phys) : fromCoord L (toCoord L x) = x := by
  ext j
  simp only [fromCoord, toCoord]
  change (L.A.mulVec (L.A⁻¹.mulVec fun k => x k)) j = x j
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ L.det_ne_zero.isUnit, Matrix.one_mulVec]

lemma measurable_toCoord : Measurable (toCoord L) := by
  unfold toCoord
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable

lemma continuous_fromCoord : Continuous (fromCoord L) := by
  unfold fromCoord
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  exact (Matrix.mulVecLin L.A).continuous_of_finiteDimensional

lemma measurable_quotientProj : Measurable (fun θ : Fin 3 → ℝ => (fun i => (θ i : UnitAddCircle))) :=
  measurable_pi_iff.mpr fun i => AddCircle.measurable_mk'.comp (measurable_pi_apply i)

lemma measurable_liftId : Measurable (L.lift (id : Cell → Cell)) :=
  (measurable_quotientProj).comp (measurable_toCoord L)

/-- Measurable equivalence between `Fin 3 → ℝ` and `Phys` given by `fromCoord L` / `toCoord L`. -/
def coordMeasurableEquiv : (Fin 3 → ℝ) ≃ᵐ Phys where
  toFun := fromCoord L
  invFun := toCoord L
  left_inv := toCoord_fromCoord L
  right_inv := fromCoord_toCoord L
  measurable_toFun := (continuous_fromCoord L).measurable
  measurable_invFun := measurable_toCoord L

/-- `fromCoord L` pushes `volume` on `Fin 3 → ℝ` to `|det A|⁻¹ • volume` on `Phys`. -/
lemma map_fromCoord_volume :
    Measure.map (fromCoord L) (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal (|L.A.det|⁻¹) • (volume : Measure Phys) := by
  have hcomp : fromCoord L = (WithLp.toLp 2 : (Fin 3 → ℝ) → Phys) ∘ Matrix.toLin' L.A := by
    ext θ i; rfl
  have hm1 : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → Phys) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable
  have hm2 : Measurable (Matrix.toLin' L.A) :=
    (Matrix.toLin' L.A).continuous_of_finiteDimensional.measurable
  rw [hcomp, ← Measure.map_map hm1 hm2]
  have hdet : LinearMap.det (Matrix.toLin' L.A) ≠ 0 := by
    rw [LinearMap.det_toLin']; exact L.det_ne_zero
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, LinearMap.det_toLin']
  rw [Measure.map_smul, (PiLp.volume_preserving_toLp (Fin 3)).map_eq, abs_inv]
  exact hm1.aemeasurable

/-- Translated reduced unit cube `(m, m + 1]` in `Fin 3 → ℝ`. -/
def cellCube (m : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  {θ : Fin 3 → ℝ | ∀ i, θ i ∈ Ioc (m i : ℝ) ((m i : ℝ) + 1)}

lemma measurableSet_cellCube (m : Fin 3 → ℤ) : MeasurableSet (cellCube m) := by
  have h : cellCube m = Set.pi Set.univ fun i => Ioc (m i : ℝ) ((m i : ℝ) + 1) := by
    ext θ; simp [cellCube]
  rw [h]
  exact MeasurableSet.univ_pi fun i => measurableSet_Ioc

lemma fromCoord_image_cellCube_eq (m : Fin 3 → ℤ) :
    fromCoord L '' cellCube m = toCoord L ⁻¹' cellCube m := by
  ext y
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    rwa [toCoord_fromCoord]
  · intro hy
    exact ⟨toCoord L y, hy, fromCoord_toCoord L y⟩

lemma measurableSet_cellImage (m : Fin 3 → ℤ) :
    MeasurableSet (fromCoord L '' cellCube m) := by
  rw [fromCoord_image_cellCube_eq]
  exact (measurableSet_cellCube m).preimage (measurable_toCoord L)

lemma pairwiseDisjoint_cellImage :
    Pairwise (fun m m' : Fin 3 → ℤ => Disjoint (fromCoord L '' cellCube m) (fromCoord L '' cellCube m')) := by
  intro m m' hne
  rw [Set.disjoint_iff]
  rintro y ⟨⟨θ, hθ, rfl⟩, ⟨θ', hθ', h_eq⟩⟩
  have hθeq : θ = θ' := by
    have := congrArg (toCoord L) h_eq
    simpa [toCoord_fromCoord] using this.symm
  subst hθeq
  apply hne
  ext i
  have hm := hθ i
  have hm' := hθ' i
  have hlt1 : (m i : ℝ) < (m' i : ℝ) + 1 := hm.1.trans_le hm'.2
  have hlt2 : (m' i : ℝ) < (m i : ℝ) + 1 := hm'.1.trans_le hm.2
  have hz1 : m i < m' i + 1 := by exact_mod_cast hlt1
  have hz2 : m' i < m i + 1 := by exact_mod_cast hlt2
  omega

/-- Integral of a `Cell`-periodic function over one translated lattice cell in `Phys` equals
`|det A|` times the `μcell` integral. -/
lemma setLIntegral_lift_cellImage (m : Fin 3 → ℤ) {F : Cell → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in fromCoord L '' cellCube m, F (L.lift id y) =
      ENNReal.ofReal |L.A.det| * ∫⁻ θ, F θ ∂μcell := by
  have h_eq : ∀ y : Phys, F (L.lift id y) = F (fun i => (toCoord L y i : UnitAddCircle)) :=
    fun y => rfl
  simp_rw [h_eq]
  have hdet_pos : 0 < |L.A.det| := abs_pos.mpr L.det_ne_zero
  have hsmul : (volume : Measure Phys) =
      ENNReal.ofReal |L.A.det| • Measure.map (fromCoord L) (volume : Measure (Fin 3 → ℝ)) := by
    rw [map_fromCoord_volume L, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
      mul_inv_cancel₀ hdet_pos.ne', ENNReal.ofReal_one, one_smul]
  have hpre : fromCoord L ⁻¹' (fromCoord L '' cellCube m) = cellCube m := by
    ext θ
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨θ', hθ', h_eq'⟩
      have h1 := congrArg (toCoord L) h_eq'
      rw [toCoord_fromCoord, toCoord_fromCoord] at h1
      rwa [← h1]
    · intro hθ
      exact ⟨θ, hθ, rfl⟩
  have hm_lift : Measurable (fun y : Phys => F (fun i => (toCoord L y i : UnitAddCircle))) :=
    hF.comp (measurable_quotientProj.comp (measurable_toCoord L))
  rw [hsmul, Measure.restrict_smul, lintegral_smul_measure]
  congr 1
  rw [setLIntegral_map (measurableSet_cellImage L m) hm_lift (continuous_fromCoord L).measurable, hpre]
  simp only [toCoord_fromCoord]
  unfold cellCube
  rw [← UnitAddTorus.lintegral_preimage F (fun i => (m i : ℝ))]
  rfl

/-- Null sets on `Cell` pull back along `L.lift id` to null sets on `Phys`. -/
lemma ae_lift_eq_of_ae {v w : Cell → ℝ} (hvw : v =ᵐ[μcell] w) :
    L.lift v =ᵐ[volume] L.lift w := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hvw)
  have hF : Measurable (N.indicator (1 : Cell → ℝ≥0∞)) := measurable_one.indicator hNm
  have hcover : (univ : Set Phys) = ⋃ m : Fin 3 → ℤ, fromCoord L '' cellCube m := by
    ext y
    simp only [mem_univ, mem_iUnion, true_iff]
    refine ⟨fun i => ⌈toCoord L y i⌉ - 1, toCoord L y, fun i => ?_, fromCoord_toCoord L y⟩
    have h1 : toCoord L y i ≤ (⌈toCoord L y i⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈toCoord L y i⌉ : ℝ) - 1 < toCoord L y i := by
      linarith [Int.ceil_lt_add_one (toCoord L y i)]
    refine ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hzero : ∀ m : Fin 3 → ℤ,
      volume ((fromCoord L '' cellCube m) ∩ (L.lift id ⁻¹' N)) = 0 := by
    intro m
    have hint := setLIntegral_lift_cellImage L m hF
    rw [lintegral_indicator_one hNm, hN0, mul_zero] at hint
    have h_ind : ∀ y : Phys,
        N.indicator (1 : Cell → ℝ≥0∞) (L.lift id y) = (L.lift id ⁻¹' N).indicator 1 y := fun _ => rfl
    simp_rw [h_ind] at hint
    rw [lintegral_indicator_one (hNm.preimage (measurable_liftId L))] at hint
    rwa [Measure.restrict_apply (hNm.preimage (measurable_liftId L)), Set.inter_comm] at hint
  have hnull : volume (L.lift id ⁻¹' N) = 0 := by
    have hsub : L.lift id ⁻¹' N ⊆ ⋃ m : Fin 3 → ℤ, (fromCoord L '' cellCube m) ∩ (L.lift id ⁻¹' N) := by
      intro y hy
      have hyu : y ∈ (univ : Set Phys) := mem_univ y
      rw [hcover, mem_iUnion] at hyu
      obtain ⟨m, hm⟩ := hyu
      exact mem_iUnion.mpr ⟨m, hm, hy⟩
    exact measure_mono_null hsub (measure_iUnion_null hzero)
  refine ae_iff.2 (measure_mono_null (fun y hy => ?_) hnull)
  exact hNsub hy

/-- Entrywise `ℓ¹` operator bound on `L.A⁻¹`: `‖L.A⁻¹‖_1` bounds each reduced coordinate change. -/
def invCoordLip : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |L.A⁻¹ i j|

lemma invCoordLip_nonneg : 0 ≤ invCoordLip L :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma abs_toCoord_sub_le (u v : Phys) (i : Fin 3) :
    |toCoord L u i - toCoord L v i| ≤ invCoordLip L * dist u v := by
  have hsub : toCoord L u i - toCoord L v i = ∑ j : Fin 3, L.A⁻¹ i j * (u j - v j) := by
    simp only [toCoord, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub]
  calc |∑ j : Fin 3, L.A⁻¹ i j * (u j - v j)|
      ≤ ∑ j : Fin 3, |L.A⁻¹ i j * (u j - v j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |L.A⁻¹ i j| * |u j - v j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin 3, |L.A⁻¹ i j| * dist u v := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hcoord : |u j - v j| = ‖(u - v) j‖ := (Real.norm_eq_abs _).symm
        rw [hcoord, dist_eq_norm]
        exact PiLp.norm_apply_le (u - v) j
    _ = (∑ j : Fin 3, |L.A⁻¹ i j|) * dist u v := (Finset.sum_mul _ _ _).symm
    _ ≤ invCoordLip L * dist u v := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        exact Finset.single_le_sum
          (f := fun k => ∑ j : Fin 3, |L.A⁻¹ k j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ i)

/-- Integer radius of reduced-coordinate cells met by any unit ball. -/
def cellRadius : ℤ := ⌈invCoordLip L⌉ + 1

lemma cellRadius_pos : 0 < cellRadius L := by
  have h0 : (0 : ℤ) ≤ ⌈invCoordLip L⌉ := Int.ceil_nonneg (invCoordLip_nonneg L)
  unfold cellRadius
  linarith

/-- Finite set of lattice cells meeting `Metric.ball x 1`. -/
def coverCells (x : Phys) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun i =>
    Finset.Icc ((⌈toCoord L x i⌉ - 1) - cellRadius L) ((⌈toCoord L x i⌉ - 1) + cellRadius L)

lemma coverCells_card (x : Phys) :
    ((coverCells L x).card : ℝ) ≤ (2 * (cellRadius L : ℝ) + 1) ^ 3 := by
  unfold coverCells
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have hcard : ∀ i : Fin 3,
      ((Finset.Icc ((⌈toCoord L x i⌉ - 1) - cellRadius L)
        ((⌈toCoord L x i⌉ - 1) + cellRadius L)).card : ℝ) ≤ 2 * (cellRadius L : ℝ) + 1 := by
    intro i
    rw [Int.card_Icc]
    have hK : 0 ≤ cellRadius L := (cellRadius_pos L).le
    have h1 : (⌈toCoord L x i⌉ - 1) + cellRadius L + 1 -
        ((⌈toCoord L x i⌉ - 1) - cellRadius L) = 2 * cellRadius L + 1 := by ring
    rw [h1]
    have hpos : (0 : ℤ) ≤ 2 * cellRadius L + 1 := by linarith
    have hcast : (((2 * cellRadius L + 1).toNat : ℤ) : ℝ) = (2 * cellRadius L + 1 : ℤ) := by
      rw [Int.toNat_of_nonneg hpos]
    rw [← Int.cast_natCast (R := ℝ), hcast]
    push_cast
    exact le_rfl
  calc ∏ i : Fin 3, ((Finset.Icc ((⌈toCoord L x i⌉ - 1) - cellRadius L)
          ((⌈toCoord L x i⌉ - 1) + cellRadius L)).card : ℝ)
      ≤ ∏ _i : Fin 3, (2 * (cellRadius L : ℝ) + 1) := by
        gcongr with i
        exact hcard i
    _ = (2 * (cellRadius L : ℝ) + 1) ^ 3 := by
        simp [Finset.prod_const]

lemma ball_subset_coverCells {x : Phys} {r : ℝ} (hr1 : r ≤ 1) :
    Metric.ball x r ⊆ ⋃ m ∈ coverCells L x, fromCoord L '' cellCube m := by
  intro y hy
  have hdist : dist y x < 1 := (Metric.mem_ball.1 hy).trans_le hr1
  have hLip : ∀ i : Fin 3, |toCoord L y i - toCoord L x i| < (cellRadius L : ℝ) := by
    intro i
    have h1 := abs_toCoord_sub_le L y x i
    have h2 : invCoordLip L * dist y x ≤ invCoordLip L := by
      have := mul_le_mul_of_nonneg_left hdist.le (invCoordLip_nonneg L)
      simpa using this
    have h3 : invCoordLip L ≤ (⌈invCoordLip L⌉ : ℝ) := Int.le_ceil _
    have h4 : (⌈invCoordLip L⌉ : ℝ) < (cellRadius L : ℝ) := by
      unfold cellRadius; push_cast; linarith
    linarith
  set m : Fin 3 → ℤ := fun i => ⌈toCoord L y i⌉ - 1 with hmdef
  refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨?_, ?_⟩⟩
  · unfold coverCells
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h_abs := abs_lt.1 (hLip i)
    have hcx1 : toCoord L x i ≤ (⌈toCoord L x i⌉ : ℝ) := Int.le_ceil _
    have hcx2 : (⌈toCoord L x i⌉ : ℝ) - 1 < toCoord L x i := by
      linarith [Int.ceil_lt_add_one (toCoord L x i)]
    have hcy1 : toCoord L y i ≤ (⌈toCoord L y i⌉ : ℝ) := Int.le_ceil _
    have hcy2 : (⌈toCoord L y i⌉ : ℝ) - 1 < toCoord L y i := by
      linarith [Int.ceil_lt_add_one (toCoord L y i)]
    have hlow : (⌈toCoord L x i⌉ - 1) - cellRadius L < m i + 1 := by
      have : ((⌈toCoord L x i⌉ - 1 - cellRadius L : ℤ) : ℝ) < ((m i + 1 : ℤ) : ℝ) := by
        simp only [hmdef]
        push_cast
        linarith
      exact_mod_cast this
    have hhigh : m i < (⌈toCoord L x i⌉ - 1) + cellRadius L + 1 := by
      have : ((m i : ℤ) : ℝ) < (((⌈toCoord L x i⌉ - 1) + cellRadius L + 1 : ℤ) : ℝ) := by
        simp only [hmdef]
        push_cast
        linarith
      exact_mod_cast this
    omega
  · refine ⟨toCoord L y, fun i => ?_, fromCoord_toCoord L y⟩
    have hcy1 : toCoord L y i ≤ (⌈toCoord L y i⌉ : ℝ) := Int.le_ceil _
    have hcy2 : (⌈toCoord L y i⌉ : ℝ) - 1 < toCoord L y i := by
      linarith [Int.ceil_lt_add_one (toCoord L y i)]
    simp only [hmdef, mem_Ioc]
    push_cast
    exact ⟨hcy2, by linarith⟩

/-- Cell-covering constant `((2 * cellRadius L + 1) ^ 3) * |L.A.det|`. -/
def latCoverConst : ℝ := (2 * (cellRadius L : ℝ) + 1) ^ 3 * |L.A.det|

lemma latCoverConst_pos : 0 < latCoverConst L := by
  unfold latCoverConst
  have h1 : (0 : ℝ) < cellRadius L := by exact_mod_cast cellRadius_pos L
  have h2 : 0 < |L.A.det| := abs_pos.mpr L.det_ne_zero
  positivity

/-- On any ball of radius `r ≤ 1`, the integral of a nonnegative `Cell`-periodic function is bounded
by `latCoverConst L` times its `μcell` integral. -/
lemma setLIntegral_lift_ball_le {x : Phys} {r : ℝ} (hr1 : r ≤ 1) {F : Cell → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ y in Metric.ball x r, F (L.lift id y) ≤
      ENNReal.ofReal (latCoverConst L) * ∫⁻ θ, F θ ∂μcell := by
  have hm_lift : Measurable (fun y : Phys => F (L.lift id y)) := hF.comp (measurable_liftId L)
  have hdisj : Set.PairwiseDisjoint (↑(coverCells L x)) (fun m => fromCoord L '' cellCube m) :=
    fun m _ m' _ hne => pairwiseDisjoint_cellImage L hne
  calc ∫⁻ y in Metric.ball x r, F (L.lift id y)
      ≤ ∫⁻ y in ⋃ m ∈ coverCells L x, fromCoord L '' cellCube m, F (L.lift id y) :=
        lintegral_mono_set (ball_subset_coverCells L hr1)
    _ = ∑ m ∈ coverCells L x, ∫⁻ y in fromCoord L '' cellCube m, F (L.lift id y) :=
        lintegral_biUnion_finset hdisj (fun m _ => measurableSet_cellImage L m) _
    _ = ∑ _m ∈ coverCells L x, ENNReal.ofReal |L.A.det| * ∫⁻ θ, F θ ∂μcell := by
        refine Finset.sum_congr rfl fun m _ => setLIntegral_lift_cellImage L m hF
    _ = ((coverCells L x).card : ℝ≥0∞) * (ENNReal.ofReal |L.A.det| * ∫⁻ θ, F θ ∂μcell) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal ((2 * (cellRadius L : ℝ) + 1) ^ 3) *
          (ENNReal.ofReal |L.A.det| * ∫⁻ θ, F θ ∂μcell) := by
        gcongr
        have hc := coverCells_card L x
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal hc
    _ = ENNReal.ofReal (latCoverConst L) * ∫⁻ θ, F θ ∂μcell := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by
          have h1 : (0 : ℝ) < cellRadius L := by exact_mod_cast cellRadius_pos L
          positivity)]
        rfl

end PeriodicLift

/-! ## Part 3: Hölder's inequality and the Kato modulus theorem -/

section KatoTheorem

/-- Explicit constant in the local Kato modulus bound for `L` and `s > 3/2`. -/
def katoConst (L : Lattice) (s : ℝ) : ℝ :=
  (latCoverConst L) ^ (1 / s) * (4 * Real.pi / (3 - conjExp s)) ^ (1 / conjExp s)

lemma katoConst_pos (L : Lattice) {s : ℝ} (hs : 3 / 2 < s) : 0 < katoConst L s := by
  unfold katoConst
  have h1 : 0 < latCoverConst L := latCoverConst_pos L
  have h2 : 0 < 4 * Real.pi / (3 - conjExp s) := by
    have := three_sub_conjExp_pos hs
    have := Real.pi_pos
    positivity
  positivity

/-- **Explicit Kato modulus bound** for periodic `L^s` potentials (`s > 3/2`) on balls of radius
`0 < r ≤ 1`:
`∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift v y| / dist x y) ≤ ENNReal.ofReal (katoConst L s * r ^ (2 - 3 / s) * ‖v‖_{L^s})`. -/
theorem katoModulus_of_memLp (L : Lattice) {s r : ℝ} (hs : 3 / 2 < s) (hr0 : 0 < r) (hr1 : r ≤ 1)
    {v : Cell → ℝ} (hv : MemLp v (ENNReal.ofReal s) μcell) (x : Phys) :
    ∫⁻ y in Metric.ball x r, ENNReal.ofReal (|L.lift v y| / dist x y) ≤
      ENNReal.ofReal (katoConst L s * r ^ (2 - 3 / s) * (eLpNorm v (ENNReal.ofReal s) μcell).toReal) := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 < s := one_lt_of_three_half_lt hs
  have hpq : s.HolderConjugate (conjExp s) := holderConjugate_conjExp hs
  -- Replace `v` by a measurable representative `v₀ =ᵐ[μcell] v`.
  set v₀ : Cell → ℝ := hv.aestronglyMeasurable.mk v with hv₀def
  have hv₀_meas : Measurable v₀ := hv.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hvae : v =ᵐ[μcell] v₀ := hv.aestronglyMeasurable.ae_eq_mk
  have hlift_ae : L.lift v =ᵐ[volume] L.lift v₀ := ae_lift_eq_of_ae L hvae
  have h_eq_ae : (fun y : Phys => ENNReal.ofReal (|L.lift v y| / dist x y)) =ᵐ[volume.restrict (Metric.ball x r)]
      fun y : Phys => ENNReal.ofReal (|L.lift v₀ y| / dist x y) := by
    filter_upwards [ae_restrict_of_ae hlift_ae] with y hy
    rw [hy]
  rw [lintegral_congr_ae h_eq_ae]
  have h_split : ∀ y : Phys, ENNReal.ofReal (|L.lift v₀ y| / dist x y) =
      ENNReal.ofReal |L.lift v₀ y| * ENNReal.ofReal (dist x y)⁻¹ := by
    intro y
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [h_split]
  have hF_meas : Measurable (fun y : Phys => ENNReal.ofReal |L.lift v₀ y|) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (hv₀_meas.comp (measurable_liftId L)).abs
  have hG_meas : Measurable (fun y : Phys => ENNReal.ofReal (dist x y)⁻¹) := by
    refine ENNReal.measurable_ofReal.comp ?_
    exact (measurable_const.dist measurable_id).inv
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Metric.ball x r)) hpq
    hF_meas.aemeasurable hG_meas.aemeasurable
  have hLp_lift : (∫⁻ y in Metric.ball x r, (ENNReal.ofReal |L.lift v₀ y|) ^ s) ^ (1 / s) ≤
      ENNReal.ofReal ((latCoverConst L) ^ (1 / s)) * eLpNorm v (ENNReal.ofReal s) μcell := by
    have hFcell : Measurable (fun θ : Cell => (ENNReal.ofReal |v₀ θ|) ^ s) :=
      (ENNReal.measurable_ofReal.comp hv₀_meas.abs).pow_const s
    have hcov := setLIntegral_lift_ball_le L (x := x) hr1 hFcell
    have heLp : ∫⁻ θ, (ENNReal.ofReal |v₀ θ|) ^ s ∂μcell =
        (eLpNorm v (ENNReal.ofReal s) μcell) ^ s := by
      have hp_ne0 : ENNReal.ofReal s ≠ 0 := by simp [hs0]
      have hp_neTop : ENNReal.ofReal s ≠ ⊤ := ENNReal.ofReal_ne_top
      have hcongr : ∫⁻ θ, (ENNReal.ofReal |v₀ θ|) ^ s ∂μcell =
          ∫⁻ θ, ‖v θ‖ₑ ^ (ENNReal.ofReal s).toReal ∂μcell := by
        refine lintegral_congr_ae ?_
        filter_upwards [hvae] with θ hθ
        rw [← hθ, ENNReal.toReal_ofReal hs0.le, Real.eNorm_eq_ofReal_abs]
      rw [hcongr,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop hv.aestronglyMeasurable,
        ENNReal.toReal_ofReal hs0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne',
        ENNReal.rpow_one]
    have h1 := ENNReal.rpow_le_rpow hcov (by positivity : 0 ≤ 1 / s)
    rw [heLp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / s)] at h1
    rw [ENNReal.ofReal_rpow_of_nonneg (latCoverConst_pos L).le (by positivity)] at h1
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one] at h1
    exact h1
  have hLq_dist := lintegral_inv_dist_rpow_ball hs hr0 x
  have hprod : (∫⁻ y in Metric.ball x r, ENNReal.ofReal |L.lift v₀ y| * ENNReal.ofReal (dist x y)⁻¹) ≤
      (ENNReal.ofReal ((latCoverConst L) ^ (1 / s)) * eLpNorm v (ENNReal.ofReal s) μcell) *
        ENNReal.ofReal ((4 * Real.pi / (3 - conjExp s)) ^ (1 / conjExp s) * r ^ (2 - 3 / s)) := by
    refine hholder.trans ?_
    rw [hLq_dist]
    gcongr
  refine hprod.trans_eq ?_
  have heLp_lt : eLpNorm v (ENNReal.ofReal s) μcell ≠ ⊤ := hv.eLpNorm_lt_top.ne
  conv_lhs => rw [← ENNReal.ofReal_toReal heLp_lt]
  have h0_lat : 0 ≤ (latCoverConst L) ^ (1 / s) := rpow_nonneg (latCoverConst_pos L).le _
  have h0_ker : 0 ≤ (4 * Real.pi / (3 - conjExp s)) ^ (1 / conjExp s) * r ^ (2 - 3 / s) := by
    have := three_sub_conjExp_pos hs
    have := Real.pi_pos
    positivity
  rw [← ENNReal.ofReal_mul h0_lat, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold katoConst
  ring

/-- **Periodic `L^s` potentials (`s > 3/2`) are Kato** (part of node R1.2). -/
theorem kato_of_memLp (L : Lattice) {s : ℝ} (hs : 3 / 2 < s) {v : Cell → ℝ}
    (hv : MemLp v (ENNReal.ofReal s) μcell) : Kato L v := by
  refine ⟨hv.aestronglyMeasurable, fun ε hε => ?_⟩
  set C := katoConst L s
  set N := (eLpNorm v (ENNReal.ofReal s) μcell).toReal
  have hC : 0 < C := katoConst_pos L hs
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  by_cases hCN : C * N = 0
  · refine ⟨1, one_pos, fun x => ?_⟩
    have hmod := katoModulus_of_memLp L hs one_pos le_rfl hv x
    have h0 : C * (1 : ℝ) ^ (2 - 3 / s) * N = 0 := by
      rw [Real.one_rpow, mul_one]; exact hCN
    rw [h0, ENNReal.ofReal_zero] at hmod
    exact hmod.trans bot_le
  · have hCN_pos : 0 < C * N := lt_of_le_of_ne (mul_nonneg hC.le hN) (Ne.symm hCN)
    have hexp_pos : 0 < 2 - 3 / s := two_sub_three_div_pos hs
    set r₀ : ℝ := (ε / (C * N)) ^ (1 / (2 - 3 / s))
    have hr₀_pos : 0 < r₀ := rpow_pos_of_pos (div_pos hε hCN_pos) _
    set r : ℝ := min 1 r₀
    have hr_pos : 0 < r := lt_min one_pos hr₀_pos
    have hr_le1 : r ≤ 1 := min_le_left _ _
    have hr_ler₀ : r ≤ r₀ := min_le_right _ _
    refine ⟨r, hr_pos, fun x => ?_⟩
    have hmod := katoModulus_of_memLp L hs hr_pos hr_le1 hv x
    refine hmod.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : r ^ (2 - 3 / s) ≤ r₀ ^ (2 - 3 / s) :=
      rpow_le_rpow hr_pos.le hr_ler₀ hexp_pos.le
    have hr₀pow : r₀ ^ (2 - 3 / s) = ε / (C * N) := by
      dsimp only [r₀]
      rw [← Real.rpow_mul (div_pos hε hCN_pos).le, one_div_mul_cancel hexp_pos.ne', Real.rpow_one]
    calc C * r ^ (2 - 3 / s) * N = (C * N) * r ^ (2 - 3 / s) := by ring
      _ ≤ (C * N) * r₀ ^ (2 - 3 / s) := mul_le_mul_of_nonneg_left hpow hCN_pos.le
      _ = (C * N) * (ε / (C * N)) := by rw [hr₀pow]
      _ = ε := mul_div_cancel₀ _ hCN_pos.ne'

end KatoTheorem

/-! ## Part 4: Probes -/

section Probes

end Probes

end ThermalCrystals
