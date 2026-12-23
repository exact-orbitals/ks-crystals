module

public import ThermalCrystals.Ground.TagCurry
public import ThermalCrystals.Ground.QuotientEnergy
public import ThermalCrystals.Ground.AngularDirichlet
public import ThermalCrystals.Ground.OneHoleJetLiftLocalTailHardy
public import ThermalCrystals.Ground.OneHoleJetLiftLocalTailCoordCut

/-! The angular tails of a two-tag column act in the first tag and commute with bounded operators
depending only on the second tag. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace
namespace ThermalCrystals.Ground.LiftRegularity
attribute [local instance] InnerProductSpace.complexToReal

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- A column in two tags as a column in the first tag with values in the columns of the second. -/
def tagCurry (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Column 6 H ≃ₗᵢ[ℝ] Column 3 (Column 3 H) := (exists_tagCurry H).choose

/-- The part of a two-tag column with angular degrees at least `d` in the first tag. -/
def twoTagTail (d : ℕ) : Column 6 H →L[ℝ] Column 6 H :=
  (tagCurry H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((angularTail d : Column 3 (Column 3 H) →L[ℂ] Column 3 (Column 3 H)).restrictScalars ℝ).comp
      (tagCurry H).toContinuousLinearEquiv.toContinuousLinearMap)

/-! ## Reading a column slice by slice -/

instance column_separable : TopologicalSpace.SeparableSpace (Column 3 H) := by
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

theorem tagCurry_ae_eq_slice (u : Column 6 H) :
    ∀ᵐ x ∂(volume : Measure Phys), ⇑(tagCurry H u x) =ᵐ[volume]
      fun y => u (jointTagCoords.symm (x, y)) :=
  (exists_tagCurry H).choose_spec.1 u

theorem tagCurry_twoTagTail (d : ℕ) (u : Column 6 H) :
    tagCurry H (twoTagTail d u) = angularTail d (tagCurry H u) :=
  (tagCurry H).apply_symm_apply _

theorem tagX_jointTagCoords_symm (x y : Phys) : tagX (jointTagCoords.symm (x, y)) = x := by
  change (jointTagCoords (jointTagCoords.symm (x, y))).1 = x
  rw [jointTagCoords.apply_symm_apply]

theorem tagY_jointTagCoords_symm (x y : Phys) : tagY (jointTagCoords.symm (x, y)) = y := by
  change (jointTagCoords (jointTagCoords.symm (x, y))).2 = y
  rw [jointTagCoords.apply_symm_apply]

/-- An almost-everywhere identity on the chart holds on almost every slice. -/
theorem ae_slices_of_ae {P : Euclid 6 → Prop} (h : ∀ᵐ z ∂(volume : Measure (Euclid 6)), P z) :
    ∀ᵐ x ∂(volume : Measure Phys), ∀ᵐ y ∂(volume : Measure Phys),
      P (jointTagCoords.symm (x, y)) :=
  Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
    (p := fun p => P (jointTagCoords.symm p)) (jointTagCoords_symm_preserving.quasiMeasurePreserving.ae h)

/-- Measurable functions which agree on almost every slice agree almost everywhere. -/
theorem ae_eq_of_ae_slices {G : Type*} [NormedAddCommGroup G] {f g : Euclid 6 → G}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (h : ∀ᵐ x ∂(volume : Measure Phys), ∀ᵐ y ∂(volume : Measure Phys),
      f (jointTagCoords.symm (x, y)) = g (jointTagCoords.symm (x, y))) :
    f =ᵐ[volume] g := by
  have mf : AEStronglyMeasurable (fun p : Phys × Phys => f (jointTagCoords.symm p))
      ((volume : Measure Phys).prod (volume : Measure Phys)) :=
    hf.comp_measurePreserving jointTagCoords_symm_preserving
  have mg : AEStronglyMeasurable (fun p : Phys × Phys => g (jointTagCoords.symm p))
      ((volume : Measure Phys).prod (volume : Measure Phys)) :=
    hg.comp_measurePreserving jointTagCoords_symm_preserving
  have product : (fun p : Phys × Phys => f (jointTagCoords.symm p)) =ᵐ[(volume : Measure Phys).prod
      (volume : Measure Phys)] fun p => g (jointTagCoords.symm p) := by
    have replace : mf.mk _ =ᵐ[(volume : Measure Phys).prod (volume : Measure Phys)] mg.mk _ := by
      refine (Measure.ae_prod_iff_ae_ae
        (mf.stronglyMeasurable_mk.measurableSet_eq_fun mg.stronglyMeasurable_mk)).mpr ?_
      filter_upwards [h, Measure.ae_ae_of_ae_prod mf.ae_eq_mk, Measure.ae_ae_of_ae_prod mg.ae_eq_mk]
        with x a b c
      filter_upwards [a, b, c] with y a b c
      rw [← b, ← c, a]
    exact mf.ae_eq_mk.trans (replace.trans mg.ae_eq_mk.symm)
  have back := (show MeasurePreserving (⇑jointTagCoords) (volume : Measure (Euclid 6))
      ((volume : Measure Phys).prod (volume : Measure Phys)) from
    jointTagCoords_preserving).quasiMeasurePreserving.ae_eq_comp product
  filter_upwards [back] with z hz
  simpa only [Function.comp_apply, jointTagCoords.symm_apply_apply] using hz

section Fibre
variable {G K : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [TopologicalSpace.SeparableSpace K]

/-- The tail commutes with every bounded real-linear map of the fibres. -/
private theorem angularTail_compLp_real (k : ℕ) (E : G →L[ℝ] K)
    (u : Lp G 2 (volume : Measure Phys)) :
    angularTail k (E.compLp u) = E.compLp (angularTail k u) := by
  have degree (d : ℕ) : angularProj d (E.compLp u) = E.compLp (angularProj d u) := by
    apply Lp.ext
    have hi := ae_memLp_sphereSlice (Lp.stronglyMeasurable u)
      ((memLp_two_iff_lintegral (Lp.aestronglyMeasurable u)).mp (Lp.memLp u))
    have hr : ∀ᵐ r ∂(volume.restrict (Ioi (0:ℝ))), ∀ i : Fin (2*d+1),
        angCoeff ⟨d,i⟩ (fun x => E (u x)) r = E (angCoeff ⟨d,i⟩ u r) := by
      filter_upwards [hi] with r hs i
      unfold angCoeff
      rw [← E.integral_comp_comm (integrable_Yk_smul _ (integrable_of_memLp_sphere hs))]
      exact integral_congr_ae (.of_forall fun _ => (E.map_smul _ _).symm)
    have h := (coeFn_angularProj d (E.compLp u)).trans (partialWave_congr_ae d (E.coeFn_compLp u))
    filter_upwards [h, E.coeFn_compLp (angularProj d u), coeFn_angularProj d u,
      ae_of_ae_radius hr] with x hx hE hd hc
    simp only [hx, hE, hd, partialWave, hc, map_sum, map_smul]
  have sum : ∑ d ∈ Finset.range k, angularProj d (E.compLp u) =
      E.compLp (∑ d ∈ Finset.range k, angularProj d u) := by
    change _ = E.compLpL 2 (volume : Measure Phys) (∑ d ∈ Finset.range k, angularProj d u)
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => degree d
  change _ = E.compLpL 2 (volume : Measure Phys) (angularTail k u)
  simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply, map_sub]
  rw [sum]
  rfl

/-- `v` is `c` times `u`. -/
def IsMultiple (c : Phys → ℝ) (u v : Lp G 2 (volume : Measure Phys)) : Prop :=
  ∀ᵐ x ∂(volume : Measure Phys), v x = c x • u x

private theorem IsMultiple.sub {c : Phys → ℝ} {u v u' v' : Lp G 2 (volume : Measure Phys)}
    (h : IsMultiple c u v) (h' : IsMultiple c u' v') : IsMultiple c (u - u') (v - v') := by
  filter_upwards [h, h', Lp.coeFn_sub u u', Lp.coeFn_sub v v'] with x a b d e
  rw [e, d, Pi.sub_apply, Pi.sub_apply, a, b, smul_sub]

private theorem IsMultiple.sum {c : Phys → ℝ} {ι : Type*} (s : Finset ι)
    {u v : ι → Lp G 2 (volume : Measure Phys)} (h : ∀ i ∈ s, IsMultiple c (u i) (v i)) :
    IsMultiple c (∑ i ∈ s, u i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero G 2 (volume : Measure Phys)] with x hx
    rw [hx, Pi.zero_apply, smul_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have first := h i (Finset.mem_insert_self _ _)
    have rest := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    filter_upwards [first, rest, Lp.coeFn_add (u i) (∑ j ∈ s, u j),
      Lp.coeFn_add (v i) (∑ j ∈ s, v j)] with x a b d e
    rw [e, d, Pi.add_apply, Pi.add_apply, a, b, smul_add]

private theorem IsMultiple.tail_bounded (d : ℕ) {η : ℝ → ℝ} (meas : Measurable η) {M : ℝ}
    (bound : ∀ r, |η r| ≤ M) {u v : Lp G 2 (volume : Measure Phys)}
    (h : IsMultiple (fun x => η ‖x‖) u v) :
    IsMultiple (fun x => η ‖x‖) (angularTail d u) (angularTail d v) := by
  have mem (w : Lp G 2 (volume : Measure Phys)) :
      MemLp (fun x => ((η ‖x‖ : ℝ) : ℂ) • w x) 2 volume := by
    refine (Lp.memLp w).of_le_mul (c := M)
      ((Complex.measurable_ofReal.comp (meas.comp measurable_norm)).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable w)) (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (bound _) (norm_nonneg _)
  have value : v = (mem u).toLp _ := by
    refine Lp.ext ?_
    filter_upwards [h, (mem u).coeFn_toLp] with x a b
    rw [a, b, Complex.coe_smul]
  have degree (e : ℕ) : IsMultiple (fun x => η ‖x‖) (angularProj e u) (angularProj e v) := by
    rw [value, angularProj_radial_smul e (fun r => ((η r : ℝ) : ℂ)) u (mem u) (mem _)]
    filter_upwards [(mem (angularProj e u)).coeFn_toLp] with x hx
    rw [hx, Complex.coe_smul]
  have total := h.sub (IsMultiple.sum (Finset.range d) fun e _ => degree e)
  simpa only [angularTail, sub_apply, one_apply_eq_self, sum_apply] using total

theorem IsMultiple.tail (d : ℕ) {η : ℝ → ℝ} (meas : Measurable η)
    {u v : Lp G 2 (volume : Measure Phys)} (h : IsMultiple (fun x => η ‖x‖) u v) :
    IsMultiple (fun x => η ‖x‖) (angularTail d u) (angularTail d v) := by
  -- truncate the multiplier
  set cut : ℕ → ℝ → ℝ := fun n r => if |η r| ≤ n then η r else 0 with hcut
  have cut_meas (n : ℕ) : Measurable (cut n) :=
    Measurable.ite (measurableSet_le meas.abs measurable_const) meas measurable_const
  have cut_bound (n : ℕ) (r : ℝ) : |cut n r| ≤ n := by
    simp only [hcut]
    split_ifs with hr
    · exact hr
    · simp
  have cut_eventually (r : ℝ) : ∀ᶠ n : ℕ in atTop, cut n r = η r := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop |η r|] with n hn
    simp only [hcut, hn, ite_true]
  have mem (n : ℕ) : MemLp (fun x => cut n ‖x‖ • u x) 2 volume := by
    refine (Lp.memLp u).of_le_mul (c := n)
      (((cut_meas n).comp measurable_norm).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
      (Eventually.of_forall fun x => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (cut_bound n _) (norm_nonneg _)
  set w : ℕ → Lp G 2 (volume : Measure Phys) := fun n => (mem n).toLp _ with hw
  have times (n : ℕ) : IsMultiple (fun x => cut n ‖x‖) u (w n) := (mem n).coeFn_toLp
  have lim : Tendsto w atTop (𝓝 v) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have point : ∀ᵐ x ∂(volume : Measure Phys), ∀ n, ‖w n x - v x‖ ≤ ‖v x‖ ∧
        (cut n ‖x‖ = η ‖x‖ → w n x - v x = 0) := by
      filter_upwards [h, ae_all_iff.mpr times] with x a b n
      rw [b n, a]
      refine ⟨?_, fun same => by rw [same, sub_self]⟩
      simp only [hcut]
      split_ifs
      · rw [sub_self, norm_zero]
        exact norm_nonneg _
      · rw [zero_smul, zero_sub, norm_neg]
    have zero := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure Phys))
      (F := fun n x => ‖w n x - v x‖ₑ ^ 2) (f := fun _ => 0) (fun x => ‖v x‖ₑ ^ 2)
      (fun n => ((Lp.aestronglyMeasurable (w n)).sub (Lp.aestronglyMeasurable v)).eNorm.pow_const 2)
      (fun n => by
        filter_upwards [point] with x hx
        refine pow_le_pow_left' ?_ 2
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hx n).1)
      (by
        have fin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
        exact fin.ne)
      (by
        filter_upwards [point] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [cut_eventually ‖x‖] with n hn
        rw [(hx n).2 hn, eNorm_zero, zero_pow two_ne_zero])
    rw [lintegral_zero] at zero
    have root := (ENNReal.continuous_rpow_const (y := (1:ℝ) / 2)).tendsto 0 |>.comp zero
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at root
    refine root.congr fun n => ?_
    rw [Function.comp_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((Lp.aestronglyMeasurable (w n)).sub (Lp.aestronglyMeasurable v))]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, Pi.sub_apply]
  have image : Tendsto (fun n => angularTail d (w n)) atTop (𝓝 (angularTail d v)) :=
    ((angularTail d).continuous.tendsto v).comp lim
  obtain ⟨s, smono, sae⟩ := (tendstoInMeasure_of_tendsto_Lp image).exists_seq_tendsto_ae
  have each : ∀ᵐ x ∂(volume : Measure Phys), ∀ n,
      angularTail d (w n) x = cut n ‖x‖ • angularTail d u x :=
    ae_all_iff.mpr fun n => (times n).tail_bounded d (cut_meas n) (cut_bound n)
  filter_upwards [sae, each] with x hx he
  refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [smono.tendsto_atTop.eventually (cut_eventually ‖x‖)] with n hn
  rw [he, hn]

/-- Two real inner products for the same norm agree. -/
theorem inner_of_norm {W : Type*} [NormedAddCommGroup W] (i j : InnerProductSpace ℝ W)
    (a b : W) : @inner ℝ W i.toInner a b = @inner ℝ W j.toInner a b := by
  have h1 := @norm_add_sq_real W _ i a b
  have h2 := @norm_add_sq_real W _ j a b
  linarith

/-! ### The tail of the first variable through an identification with columns -/

section Conj
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Φ : V ≃ₗᵢ[ℝ] Lp G 2 (volume : Measure Phys))

/-- The angular tail carried over to `V`. -/
def conjugateTail (d : ℕ) : V →L[ℝ] V :=
  Φ.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((angularTail d : Lp G 2 (volume : Measure Phys) →L[ℂ]
      Lp G 2 (volume : Measure Phys)).restrictScalars ℝ).comp
      Φ.toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateTail_apply (d : ℕ) (u : V) : Φ (conjugateTail Φ d u) = angularTail d (Φ u) :=
  Φ.apply_symm_apply _

private theorem conj_zero (u : V) : conjugateTail Φ 0 u = u := by
  refine Φ.injective ?_
  rw [conjugateTail_apply]
  simp only [angularTail, Finset.range_zero, Finset.sum_empty, sub_zero, one_apply_eq_self]

private theorem conj_norm_le (d : ℕ) (u : V) : ‖conjugateTail Φ d u‖ ≤ ‖u‖ := by
  rw [← Φ.norm_map (conjugateTail Φ d u), conjugateTail_apply, ← Φ.norm_map u]
  exact norm_angularTail_le d _

private theorem conj_inner (d : ℕ) (u v : V) :
    inner ℝ (conjugateTail Φ d u) v = inner ℝ u (conjugateTail Φ d v) := by
  have key (a b : V) : inner ℝ a b = (inner ℂ (Φ a) (Φ b) : ℂ).re := by
    have h1 := norm_add_sq_real a b
    have h2 := norm_add_sq (𝕜 := ℂ) (Φ a) (Φ b)
    rw [← map_add, Φ.norm_map, Φ.norm_map, Φ.norm_map] at h2
    simp only [RCLike.re_to_complex] at h2
    linarith
  rw [key, key, conjugateTail_apply, conjugateTail_apply, inner_angularTail_left]

private theorem conj_idem (d : ℕ) (u : V) : conjugateTail Φ d (conjugateTail Φ d u) = conjugateTail
    Φ d u := by
  refine Φ.injective ?_
  rw [conjugateTail_apply, conjugateTail_apply]
  exact oneHole_tail_fixed d _

private theorem angularTail_succ (d : ℕ) (u : Lp G 2 (volume : Measure Phys)) :
    angularTail (d + 1) (angularTail d u) = angularTail (d + 1) u ∧
      angularTail d (angularTail (d + 1) u) = angularTail (d + 1) u := by
  have expand (k : ℕ) (v : Lp G 2 (volume : Measure Phys)) :
      angularTail k v = v - ∑ e ∈ Finset.range k, angularProj e v := by
    simp only [angularTail, sub_apply, one_apply_eq_self, sum_apply]
  constructor
  · rw [expand (d + 1) (angularTail d u), Finset.sum_congr rfl fun e _ =>
      angularProj_angularTail e d u, Finset.sum_range_succ, Finset.sum_eq_zero fun e he =>
        ite_eq_left (Finset.mem_range.mp he), zero_add, ite_eq_right (lt_irrefl d), expand d,
      expand (d + 1), Finset.sum_range_succ]
    abel
  · rw [expand d (angularTail (d + 1) u), Finset.sum_eq_zero fun e he => ?_, sub_zero]
    rw [angularProj_angularTail, ite_eq_left]
    have := Finset.mem_range.mp he
    omega

private theorem conj_succ (d : ℕ) (u : V) :
    conjugateTail Φ (d + 1) (conjugateTail Φ d u) = conjugateTail Φ (d + 1) u ∧
      conjugateTail Φ d (conjugateTail Φ (d + 1) u) = conjugateTail Φ (d + 1) u := by
  constructor <;> refine Φ.injective ?_
  · rw [conjugateTail_apply, conjugateTail_apply, conjugateTail_apply]
    exact (angularTail_succ d _).1
  · rw [conjugateTail_apply, conjugateTail_apply]
    exact (angularTail_succ d _).2

private theorem conj_radial (d : ℕ) {η : ℝ → ℝ} (meas : Measurable η) {u v : V}
    (h : IsMultiple (fun x => η ‖x‖) (Φ u) (Φ v)) :
    IsMultiple (fun x => η ‖x‖) (Φ (conjugateTail Φ d u)) (Φ (conjugateTail Φ d v)) := by
  rw [conjugateTail_apply, conjugateTail_apply]
  exact h.tail d meas

private theorem conj_coordinate (d : ℕ) (i : Fin 3) {u v w : V}
    (full : IsMultiple (fun x => x i) (Φ u) (Φ v))
    (high : IsMultiple (fun x => x i) (Φ (conjugateTail Φ d u)) (Φ w)) :
    conjugateTail Φ (d + 1) v = conjugateTail Φ (d + 1) w := by
  refine Φ.injective ?_
  rw [conjugateTail_apply, conjugateTail_apply]
  rw [conjugateTail_apply] at high
  exact oneHole_tail_coord_eq d i _ _ _ full high

private theorem conj_compLp {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    (Φ' : V' ≃ₗᵢ[ℝ] Lp K 2 (volume : Measure Phys)) (d : ℕ) (M : K →L[ℝ] G) {u : V'} {v : V}
    (h : Φ v = M.compLp (Φ' u)) :
    Φ (conjugateTail Φ d v) = M.compLp (Φ' (conjugateTail Φ' d u)) := by
  rw [conjugateTail_apply, conjugateTail_apply, h]
  exact angularTail_compLp_real d M _

end Conj

end Fibre

/-! ## Algebra -/

theorem twoTagTail_zero (u : Column 6 H) : twoTagTail 0 u = u :=
  conj_zero (tagCurry H) u

theorem norm_twoTagTail_le (d : ℕ) (u : Column 6 H) : ‖twoTagTail d u‖ ≤ ‖u‖ :=
  conj_norm_le (tagCurry H) d u

theorem inner_twoTagTail (d : ℕ) (u v : Column 6 H) :
    inner ℝ (twoTagTail d u) v = inner ℝ u (twoTagTail d v) := by
  have two (a b : Column 6 H) := inner_of_norm (W := Column 6 H) (L2.innerProductSpace (𝕜 := ℝ))
    InnerProductSpace.complexToReal a b
  exact (two _ _).trans ((conj_inner (tagCurry H) d u v).trans (two _ _).symm)

theorem twoTagTail_idem (d : ℕ) (u : Column 6 H) :
    twoTagTail d (twoTagTail d u) = twoTagTail d u :=
  conj_idem (tagCurry H) d u

/-- Tails of consecutive degrees. -/
theorem twoTagTail_succ (d : ℕ) (u : Column 6 H) :
    twoTagTail (d + 1) (twoTagTail d u) = twoTagTail (d + 1) u ∧
      twoTagTail d (twoTagTail (d + 1) u) = twoTagTail (d + 1) u :=
  conj_succ (tagCurry H) d u

/-! ## Multipliers -/

/-- A multiplier of the first tag, read on the slices. -/
theorem isMultiple_tagCurry_of_ae {c : Phys → ℝ} {u v : Column 6 H}
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = c (tagX z) • u z) :
    IsMultiple c (tagCurry H u) (tagCurry H v) := by
  filter_upwards [tagCurry_ae_eq_slice u, tagCurry_ae_eq_slice v, ae_slices_of_ae eq] with x a b e
  rw [← Complex.coe_smul (c x) (tagCurry H u x)]
  refine Lp.ext ?_
  filter_upwards [a, b, e, Lp.coeFn_smul ((c x : ℝ) : ℂ) (tagCurry H u x)] with y a b e f
  rw [f, Pi.smul_apply, Complex.coe_smul, a, b, e, tagX_jointTagCoords_symm]

theorem ae_of_isMultiple_tagCurry {c : Phys → ℝ} (meas : Measurable c) {u v : Column 6 H}
    (h : IsMultiple c (tagCurry H u) (tagCurry H v)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = c (tagX z) • u z := by
  refine ae_eq_of_ae_slices (Lp.aestronglyMeasurable v)
    ((meas.comp tagX.continuous.measurable).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u))
        ?_
  filter_upwards [tagCurry_ae_eq_slice u, tagCurry_ae_eq_slice v, h] with x a b e
  filter_upwards [a, b, Lp.coeFn_smul ((c x : ℝ) : ℂ) (tagCurry H u x)] with y a b f
  rw [← b, e, ← Complex.coe_smul (c x) (tagCurry H u x), f, Pi.smul_apply, Complex.coe_smul, a,
    tagX_jointTagCoords_symm]

/-- Radial multipliers in the first tag. -/
theorem twoTagTail_radial (d : ℕ) {η : ℝ → ℝ} (meas : Measurable η) {u v : Column 6 H}
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = η ‖tagX z‖ • u z) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail d v z = η ‖tagX z‖ • twoTagTail d u z := by
  exact ae_of_isMultiple_tagCurry (c := fun x => η ‖x‖) (meas.comp measurable_norm)
    (conj_radial (tagCurry H) d meas (isMultiple_tagCurry_of_ae (c := fun x => η ‖x‖) eq))

private theorem apply_measurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B : α → F →L[ℝ] H} {f : α → F} (hB : AEStronglyMeasurable B μ)
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (fun a => B a (f a)) μ :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := H)).continuous.comp_aestronglyMeasurable
    (hB.prodMk hf)

/-- Multiplication by a bounded operator field on the columns of one tag. -/
private theorem exists_columnField {A : Phys → F →L[ℝ] H} {C : ℝ}
    (meas : AEStronglyMeasurable A (volume : Measure Phys)) (bound : ∀ y, ‖A y‖ ≤ C) :
    ∃ M : Column 3 F →L[ℝ] Column 3 H,
      ∀ f : Column 3 F, ⇑(M f) =ᵐ[volume] fun y => A y (f y) := by
  have C0 : 0 ≤ C := (norm_nonneg _).trans (bound 0)
  have mem (f : Column 3 F) : MemLp (fun y => A y (f y)) 2 volume := by
    refine (Lp.memLp f).of_le_mul (c := C) (apply_measurable meas (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun y => ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (bound y) (norm_nonneg _))
  let Mₗ : Column 3 F →ₗ[ℝ] Column 3 H :=
    { toFun := fun f => (mem f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, map_add, Pi.add_apply]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, map_smul, Pi.smul_apply] }
  have M_bound (f : Column 3 F) : ‖Mₗ f‖ ≤ C * ‖f‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(mem f).coeFn_toLp] with y hy
    change ‖((mem f).toLp _ : Column 3 H) y‖ ≤ _
    rw [hy]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (bound y) (norm_nonneg _))
  exact ⟨Mₗ.mkContinuous C M_bound, fun f => (mem f).coeFn_toLp⟩

private theorem tagCurry_field {A : Phys → F →L[ℝ] H} (M : Column 3 F →L[ℝ] Column 3 H)
    (M_ae : ∀ f : Column 3 F, ⇑(M f) =ᵐ[volume] fun y => A y (f y))
    {u : Column 6 F} {v : Column 6 H}
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = A (tagY z) (u z)) :
    tagCurry H v = M.compLp (tagCurry F u) := by
  refine Lp.ext ?_
  filter_upwards [tagCurry_ae_eq_slice u, tagCurry_ae_eq_slice v, ae_slices_of_ae eq,
    M.coeFn_compLp (tagCurry F u)] with x a b e f
  rw [f]
  refine Lp.ext ?_
  filter_upwards [a, b, e, M_ae (tagCurry F u x)] with y a b e g
  rw [b, e, g, a, tagY_jointTagCoords_symm]

private theorem ae_of_field {A : Phys → F →L[ℝ] H}
    (meas : AEStronglyMeasurable A (volume : Measure Phys))
    (M : Column 3 F →L[ℝ] Column 3 H)
    (M_ae : ∀ f : Column 3 F, ⇑(M f) =ᵐ[volume] fun y => A y (f y))
    {u : Column 6 F} {v : Column 6 H}
    (values : ∀ᵐ x ∂(volume : Measure Phys), tagCurry H v x = M (tagCurry F u x)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = A (tagY z) (u z) := by
  have second : AEStronglyMeasurable (fun z : Euclid 6 => A (tagY z)) volume :=
    meas.comp_quasiMeasurePreserving
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Phys))
        (ν := (volume : Measure Phys))).comp
          (show MeasurePreserving (⇑jointTagCoords) (volume : Measure (Euclid 6))
              ((volume : Measure Phys).prod (volume : Measure Phys)) from
            jointTagCoords_preserving).quasiMeasurePreserving)
  refine ae_eq_of_ae_slices (Lp.aestronglyMeasurable _)
    (apply_measurable second (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [tagCurry_ae_eq_slice u, tagCurry_ae_eq_slice v, values] with x a b e
  filter_upwards [a, b, M_ae (tagCurry F u x)] with y a b g
  rw [← b, e, g, a, tagY_jointTagCoords_symm]

private theorem values_of_compLp {G K : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (M : G →L[ℝ] K)
    {a : Lp G 2 (volume : Measure Phys)} {b : Lp K 2 (volume : Measure Phys)}
    (h : b = M.compLp a) : ∀ᵐ x ∂(volume : Measure Phys), b x = M (a x) := by
  subst h
  exact M.coeFn_compLp a

/-- Operators that depend on the second tag only. -/
theorem twoTagTail_field (d : ℕ) {A : Phys → F →L[ℝ] H} {C : ℝ}
    (meas : AEStronglyMeasurable A (volume : Measure Phys)) (bound : ∀ y, ‖A y‖ ≤ C)
    {u : Column 6 F} {v : Column 6 H}
    (eq : ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = A (tagY z) (u z)) :
    ∀ᵐ z ∂(volume : Measure (Euclid 6)), twoTagTail d v z = A (tagY z) (twoTagTail d u z) := by
  obtain ⟨M, M_ae⟩ := exists_columnField meas bound
  exact ae_of_field meas M M_ae (values_of_compLp M
    (conj_compLp (tagCurry H) (tagCurry F) d M (tagCurry_field M M_ae eq)))

/-- A coordinate of the first tag raises the angular degree by at most one. -/
theorem twoTagTail_coordinate (d : ℕ) (i : Fin 3) {u v w : Column 6 H}
    (hv : ∀ᵐ z ∂(volume : Measure (Euclid 6)), v z = tagX z i • u z)
    (hw : ∀ᵐ z ∂(volume : Measure (Euclid 6)), w z = tagX z i • twoTagTail d u z) :
    twoTagTail (d + 1) v = twoTagTail (d + 1) w := by
  exact conj_coordinate (tagCurry H) d i (isMultiple_tagCurry_of_ae (c := fun x => x i) hv)
    (isMultiple_tagCurry_of_ae (c := fun x => x i) hw)

/-! ## Derivatives in the second tag -/

theorem twoTagTail_difference (d : ℕ) (k : Fin 3) (h : ℝ) (u : Column 6 H) :
    twoTagTail d (coordinateDifference (letterY k) h u) =
      coordinateDifference (letterY k) h (twoTagTail d u) := by
  have second (w : Column 6 H) : tagCurry H (coordinateDifference (letterY k) h w) =
      (coordinateDifference k h).compLp (tagCurry H w) :=
    (exists_tagCurry H).choose_spec.2.2 k h w
  exact (tagCurry H).injective ((conj_compLp (tagCurry H) (tagCurry H) d
    (coordinateDifference k h) (second u)).trans (second (twoTagTail d u)).symm)

theorem HasCoordinateDerivative.twoTagTail (d : ℕ) {k : Fin 3} {u g : Column 6 H}
    (h : HasCoordinateDerivative (letterY k) u g) :
    HasCoordinateDerivative (letterY k) (LiftRegularity.twoTagTail d u)
      (LiftRegularity.twoTagTail d g) := by
  refine (((LiftRegularity.twoTagTail (H := H) d).continuous.tendsto g).comp h).congr fun t => ?_
  exact twoTagTail_difference d k t u

/-! ## Derivatives in the first tag, read through the columns -/

theorem tagCurry_coordinateDifference_letterX (i : Fin 3) (t : ℝ) (w : Column 6 H) :
    tagCurry H (coordinateDifference (letterX i) t w) =
      coordinateDifference i t (tagCurry H w) :=
  (exists_tagCurry H).choose_spec.2.1 i t w

end ThermalCrystals.Ground.LiftRegularity
