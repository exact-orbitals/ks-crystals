import ThermalCrystals.Probes

/-!
# Weak sequential compactness in `L^r` of the unit cell

Part of node R1.3: for `1 < r < ∞` and conjugate exponent `s = r / (r - 1)`,
every bounded sequence `f : ℕ → Cell → ℝ` in `L^r(μcell)` has a subsequence `f ∘ φ`
converging weakly against every `h ∈ L^s(μcell)` to some `g ∈ L^r(μcell)` satisfying
the same `L^r` norm bound.

## Strategy

1. Each `f j` defines a bounded linear functional `Λ j` on the separable Banach space
   `L^s(μcell)` with operator norm at most `K' = max K 0`.
2. Sequential Banach–Alaoglu (`WeakDual.isSeqCompact_closedBall`) yields a subsequence
   `φ` and a weak-\* limit `Λlim : StrongDual ℝ (Lp ℝ (ENNReal.ofReal s) μcell)` of norm
   at most `K'`.
3. `A ↦ Λlim (indicator A)` is a signed measure absolutely continuous with respect to `μcell`.
   By Radon–Nikodym (`SignedMeasure.withDensityᵥ_rnDeriv_eq`), its derivative `g` is
   integrable and represents `Λlim` on indicators, simple functions, and bounded measurable
   functions.
4. Testing `Λlim` against bounded truncations `sgn(g) * min(|g|, n)^(r - 1)` gives a uniform
   bound `‖min(|g|, n)‖_{L^r} ≤ K'`. Monotone convergence shows `g ∈ L^r(μcell)` with
   `eLpNorm g (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal K`.
5. Continuity of pairing with `g` and density of simple functions (`Lp.induction`)
   extend `Λlim h = ∫ g * h ∂μcell` to all `h ∈ L^s(μcell)`.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal Function

noncomputable section

namespace ThermalCrystals

section WeakCompactHelpers

private lemma conjExponent_holder {r : ℝ} (hr : 1 < r) :
    r.HolderConjugate (r / (r - 1)) := by
  refine Real.holderConjugate_iff.mpr ⟨hr, ?_⟩
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr).ne'
  field_simp
  ring

private lemma ennreal_holderConjugate_ofReal {r s : ℝ} (hrs : r.HolderConjugate s) :
    ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal s) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos hrs.pos, ← ENNReal.ofReal_inv_of_pos hrs.symm.pos,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hrs.nonneg) (inv_nonneg.mpr hrs.symm.nonneg),
    hrs.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]

private lemma eLpNorm_ofReal_eq_integral_rpow {q : ℝ} (hq : 0 < q) {u : Cell → ℝ}
    (hu : MemLp u (ENNReal.ofReal q) μcell) :
    (eLpNorm u (ENNReal.ofReal q) μcell).toReal = (∫ θ, ‖u θ‖ ^ q ∂μcell) ^ (1 / q) := by
  have hqp : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hqt : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqp hqt hu.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.toReal_rpow]
  congr 1
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ => by positivity)
    (hu.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun θ => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

private lemma integral_mul_le_eLpNorm_mul_lpNorm {r s : ℝ} (hrs : r.HolderConjugate s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {u : Cell → ℝ} (hu : MemLp u (ENNReal.ofReal r) μcell)
    (H : Lp ℝ (ENNReal.ofReal s) μcell) :
    |∫ θ, u θ * H θ ∂μcell| ≤ (eLpNorm u (ENNReal.ofReal r) μcell).toReal * ‖H‖ := by
  have h_le : |∫ θ, u θ * H θ ∂μcell| ≤ ∫ θ, ‖u θ‖ * ‖H θ‖ ∂μcell := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm (fun θ => u θ * H θ)).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    dsimp only
    rw [norm_mul]
  have h_holder := integral_mul_norm_le_Lp_mul_Lq hrs hu (Lp.memLp H)
  have h_u : (eLpNorm u (ENNReal.ofReal r) μcell).toReal = (∫ θ, ‖u θ‖ ^ r ∂μcell) ^ (1 / r) :=
    eLpNorm_ofReal_eq_integral_rpow hrs.pos hu
  have h_H : ‖H‖ = (∫ θ, ‖H θ‖ ^ s ∂μcell) ^ (1 / s) := by
    rw [Lp.norm_def]
    exact eLpNorm_ofReal_eq_integral_rpow hrs.symm.pos (Lp.memLp H)
  rw [h_u, h_H]
  exact h_le.trans h_holder

private def pairingFunctional {r s : ℝ} (hrs : r.HolderConjugate s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {u : Cell → ℝ} (hu : MemLp u (ENNReal.ofReal r) μcell) :
    StrongDual ℝ (Lp ℝ (ENNReal.ofReal s) μcell) :=
  LinearMap.mkContinuous
    { toFun := fun H => ∫ θ, u θ * H θ ∂μcell
      map_add' := fun H₁ H₂ => by
        have := ennreal_holderConjugate_ofReal hrs
        have h1 : Integrable (fun θ => u θ * H₁ θ) μcell :=
          memLp_one_iff_integrable.mp (hu.smul (Lp.memLp H₁))
        have h2 : Integrable (fun θ => u θ * H₂ θ) μcell :=
          memLp_one_iff_integrable.mp (hu.smul (Lp.memLp H₂))
        calc
          ∫ θ, u θ * (H₁ + H₂ : Lp ℝ (ENNReal.ofReal s) μcell) θ ∂μcell
              = ∫ θ, (u θ * H₁ θ + u θ * H₂ θ) ∂μcell := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add H₁ H₂] with θ hθ
            simp only [hθ, Pi.add_apply, mul_add]
          _ = ∫ θ, u θ * H₁ θ ∂μcell + ∫ θ, u θ * H₂ θ ∂μcell := integral_add h1 h2
      map_smul' := fun c H => by
        calc
          ∫ θ, u θ * (c • H : Lp ℝ (ENNReal.ofReal s) μcell) θ ∂μcell
              = ∫ θ, c * (u θ * H θ) ∂μcell := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c H] with θ hθ
            simp only [hθ, Pi.smul_apply, smul_eq_mul]
            ring
          _ = c * ∫ θ, u θ * H θ ∂μcell := integral_const_mul c _ }
    (eLpNorm u (ENNReal.ofReal r) μcell).toReal
    (integral_mul_le_eLpNorm_mul_lpNorm hrs hu)

private lemma pairingFunctional_apply_toLp {r s : ℝ} (hrs : r.HolderConjugate s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {u : Cell → ℝ} (hu : MemLp u (ENNReal.ofReal r) μcell)
    {h : Cell → ℝ} (hh : MemLp h (ENNReal.ofReal s) μcell) :
    pairingFunctional hrs hu (hh.toLp h) = ∫ θ, u θ * h θ ∂μcell := by
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with θ hθ
  simp [hθ]

private lemma norm_pairingFunctional_le {r s : ℝ} (hrs : r.HolderConjugate s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {u : Cell → ℝ} (hu : MemLp u (ENNReal.ofReal r) μcell)
    {K' : ℝ} (hK' : 0 ≤ K') (hubd : eLpNorm u (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal K') :
    ‖pairingFunctional hrs hu‖ ≤ K' := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK' fun H => ?_
  have h1 : (eLpNorm u (ENNReal.ofReal r) μcell).toReal ≤ K' :=
    ENNReal.toReal_le_of_le_ofReal hK' hubd
  exact (integral_mul_le_eLpNorm_mul_lpNorm hrs hu H).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg H))

private lemma sum_indicatorConstLp_eq {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)]
    {A : ℕ → Set Cell} (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A))
    (G : Finset ℕ) :
    (∑ i ∈ G, indicatorConstLp (ENNReal.ofReal s) (hA i) (measure_ne_top μcell _) (1 : ℝ)) =
      indicatorConstLp (ENNReal.ofReal s) (Finset.measurableSet_biUnion G fun i _ => hA i)
        (measure_ne_top μcell _) (1 : ℝ) := by
  induction G using Finset.induction_on with
  | empty => simp [indicatorConstLp_empty]
  | @insert a G' ha ih =>
    rw [Finset.sum_insert ha, ih]
    have hdisj_a : Disjoint (A a) (⋃ i ∈ G', A i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hdisj (ne_of_mem_of_not_mem hi ha).symm
    rw [← indicatorConstLp_disjoint_union (hA a)
      (Finset.measurableSet_biUnion G' fun i _ => hA i)
      (measure_ne_top μcell _) (measure_ne_top μcell _) hdisj_a]
    refine (indicatorConstLp_inj
      ((hA a).union (Finset.measurableSet_biUnion G' fun i _ => hA i)) (measure_ne_top μcell _)
      (Finset.measurableSet_biUnion (insert a G') fun i _ => hA i) (measure_ne_top μcell _)
      one_ne_zero).mpr ?_
    rw [show A a ∪ ⋃ b ∈ G', A b = ⋃ b ∈ insert a G', A b by ext θ; simp]

private lemma indicatorConstLp_iUnion_tendsto {s : ℝ} (hs : 1 ≤ s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    {A : ℕ → Set Cell} (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) :
    Tendsto
      (fun n => ∑ i ∈ Finset.range n,
        indicatorConstLp (ENNReal.ofReal s) (hA i) (measure_ne_top μcell _) (1 : ℝ))
      atTop
      (𝓝 (indicatorConstLp (ENNReal.ofReal s) (MeasurableSet.iUnion hA) (measure_ne_top μcell _) (1 : ℝ))) := by
  set sp := ENNReal.ofReal s
  have hsp0 : sp ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (lt_of_lt_of_le zero_lt_one hs)
  have hspt : sp ≠ ⊤ := ENNReal.ofReal_ne_top
  let U := ⋃ i, A i
  have hU : MeasurableSet U := MeasurableSet.iUnion hA
  have hS_eq : ∀ n,
      (∑ i ∈ Finset.range n, indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)) =
        indicatorConstLp sp (Finset.measurableSet_biUnion (Finset.range n) fun i _ => hA i)
          (measure_ne_top μcell _) (1 : ℝ) :=
    fun n => sum_indicatorConstLp_eq hA hdisj (Finset.range n)
  have hdiff_eq : ∀ n,
      indicatorConstLp sp hU (measure_ne_top μcell _) (1 : ℝ) -
        indicatorConstLp sp (Finset.measurableSet_biUnion (Finset.range n) fun i _ => hA i)
          (measure_ne_top μcell _) (1 : ℝ) =
      indicatorConstLp sp (hU.diff (Finset.measurableSet_biUnion (Finset.range n) fun i _ => hA i))
        (measure_ne_top μcell _) (1 : ℝ) := by
    intro n
    have hB : MeasurableSet (⋃ i ∈ Finset.range n, A i) :=
      Finset.measurableSet_biUnion (Finset.range n) fun i _ => hA i
    have h1 : ⇑(indicatorConstLp sp hU (measure_ne_top μcell _) (1 : ℝ)) =ᵐ[μcell]
        U.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have h2 : ⇑(indicatorConstLp sp hB (measure_ne_top μcell _) (1 : ℝ)) =ᵐ[μcell]
        (⋃ i ∈ Finset.range n, A i).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    have h3 : ⇑(indicatorConstLp sp (hU.diff hB) (measure_ne_top μcell _) (1 : ℝ)) =ᵐ[μcell]
        (U \ ⋃ i ∈ Finset.range n, A i).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub
        (indicatorConstLp sp hU (measure_ne_top μcell _) (1 : ℝ))
        (indicatorConstLp sp hB (measure_ne_top μcell _) (1 : ℝ)), h1, h2, h3] with θ hθ hθ1 hθ2 hθ3
    rw [hθ, Pi.sub_apply, hθ1, hθ2, hθ3]
    by_cases hθU : θ ∈ U
    · by_cases hθn : θ ∈ ⋃ i ∈ Finset.range n, A i
      · have h_nmem : θ ∉ U \ ⋃ i ∈ Finset.range n, A i := fun h => h.2 hθn
        rw [Set.indicator_of_mem hθU, Set.indicator_of_mem hθn,
          Set.indicator_of_notMem h_nmem, sub_self]
      · have h_mem : θ ∈ U \ ⋃ i ∈ Finset.range n, A i := ⟨hθU, hθn⟩
        rw [Set.indicator_of_mem hθU, Set.indicator_of_notMem hθn,
          Set.indicator_of_mem h_mem, sub_zero]
    · have hθn : θ ∉ ⋃ i ∈ Finset.range n, A i := fun h => hθU (by
        rcases Set.mem_iUnion₂.mp h with ⟨i, _, hi⟩
        exact Set.mem_iUnion_of_mem i hi)
      have h_nmem : θ ∉ U \ ⋃ i ∈ Finset.range n, A i := fun h => hθU h.1
      rw [Set.indicator_of_notMem hθU, Set.indicator_of_notMem hθn,
          Set.indicator_of_notMem h_nmem, sub_zero]
  have h_meas_tendsto :
      Tendsto (fun n => μcell.real (U \ ⋃ i ∈ Finset.range n, A i)) atTop (𝓝 0) := by
    have h_inter : (⋂ n, U \ ⋃ i ∈ Finset.range n, A i) = ∅ := by
      ext θ
      simp only [mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, mem_empty_iff_false,
        iff_false, not_forall, not_and, not_not, U]
      by_cases h : ∃ i, θ ∈ A i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i + 1, fun _ => ⟨i, Nat.lt_succ_self i, hi⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    have h_anti : Antitone (fun n => U \ ⋃ i ∈ Finset.range n, A i) := by
      intro m n hmn
      refine Set.sdiff_subset_sdiff_right ?_
      exact Set.iUnion₂_mono' fun i hi => ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn), Subset.rfl⟩
    have h_enn : Tendsto (fun n => μcell (U \ ⋃ i ∈ Finset.range n, A i)) atTop (𝓝 (μcell (⋂ n, U \ ⋃ i ∈ Finset.range n, A i))) :=
      tendsto_measure_iInter_atTop (fun n => (hU.diff (Finset.measurableSet_biUnion (Finset.range n) fun i _ => hA i)).nullMeasurableSet)
        h_anti ⟨0, measure_ne_top μcell _⟩
    rw [h_inter, measure_empty] at h_enn
    change Tendsto (fun n => (μcell (U \ ⋃ i ∈ Finset.range n, A i)).toReal) atTop (𝓝 0)
    simpa only [Function.comp_def, ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_enn
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h_norm_tendsto :
      Tendsto (fun n => ‖(∑ i ∈ Finset.range n,
          indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)) -
        indicatorConstLp sp hU (measure_ne_top μcell _) (1 : ℝ)‖) atTop (𝓝 0) := by
    have h_eq : (fun n => ‖(∑ i ∈ Finset.range n,
          indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)) -
        indicatorConstLp sp hU (measure_ne_top μcell _) (1 : ℝ)‖) =
        fun n => (μcell.real (U \ ⋃ i ∈ Finset.range n, A i)) ^ (1 / s) := by
      ext n
      rw [norm_sub_rev, hS_eq, hdiff_eq, norm_indicatorConstLp hsp0 hspt, norm_one, one_mul,
        ENNReal.toReal_ofReal (zero_le_one.trans hs)]
    rw [h_eq]
    have hs_pos : 0 < 1 / s := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hs)
    exact h_meas_tendsto.rpow_const_nhds_zero hs_pos
  exact h_norm_tendsto

open Classical in
private def signedMeasureOfDual {s : ℝ} (hs : 1 ≤ s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    (L : StrongDual ℝ (Lp ℝ (ENNReal.ofReal s) μcell)) : SignedMeasure Cell where
  measureOf' A :=
    if hA : MeasurableSet A then
      L (indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ))
    else 0
  empty' := by simp [indicatorConstLp_empty]
  not_measurable' A hA := by simp [hA]
  m_iUnion' A hA hdisj := by
    set sp := ENNReal.ofReal s
    have h_abs_bd : ∀ F : Finset ℕ,
        ∑ i ∈ F, |L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))| ≤
          2 * ‖L‖ := by
      intro F
      let Fp := F.filter fun i => 0 ≤ L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))
      let Fm := F.filter fun i => ¬ 0 ≤ L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))
      have h_split : ∑ i ∈ F, |L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))| =
          (∑ i ∈ Fp, L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))) +
            (∑ i ∈ Fm, (-L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)))) := by
        rw [← Finset.sum_filter_add_sum_filter_not F
          (fun i => 0 ≤ L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)))]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hlt : L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)) < 0 :=
            not_le.mp (Finset.mem_filter.mp hi).2
          simpa using abs_of_neg hlt
      have h_sum_set : ∀ G : Finset ℕ,
          ‖∑ i ∈ G, indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)‖ ≤ 1 := by
        intro G
        rw [sum_indicatorConstLp_eq hA hdisj G]
        refine norm_indicatorConstLp_le.trans ?_
        rw [norm_one, one_mul, ENNReal.toReal_ofReal (zero_le_one.trans hs)]
        refine Real.rpow_le_one measureReal_nonneg ?_ (one_div_nonneg.mpr (zero_le_one.trans hs))
        simpa [measureReal_def] using
          ENNReal.toReal_mono (measure_ne_top μcell univ) (measure_mono (subset_univ _))
      have hFp_le : (∑ i ∈ Fp, L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))) ≤ ‖L‖ := by
        rw [← map_sum]
        exact (le_abs_self _).trans ((L.le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg L) (h_sum_set Fp)))
      have hFm_le : (∑ i ∈ Fm, (-L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)))) ≤ ‖L‖ := by
        rw [Finset.sum_neg_distrib, ← map_sum]
        exact (neg_le_abs _).trans ((L.le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg L) (h_sum_set Fm)))
      linarith
    have h_summable_abs :
        Summable fun i => |L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))| :=
      summable_of_sum_le (fun _ => abs_nonneg _) h_abs_bd
    have h_summable :
        Summable fun i => L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)) :=
      Summable.of_abs h_summable_abs
    have h_tendsto_partial :
        Tendsto (fun n => ∑ i ∈ Finset.range n,
            L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)))
          atTop
          (𝓝 (L (indicatorConstLp sp (MeasurableSet.iUnion hA) (measure_ne_top μcell _) (1 : ℝ)))) := by
      have := L.continuous.continuousAt.tendsto.comp (indicatorConstLp_iUnion_tendsto hs hA hdisj)
      simpa only [Function.comp_def, map_sum] using this
    have h_tsum :
        (∑' i, L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ))) =
          L (indicatorConstLp sp (MeasurableSet.iUnion hA) (measure_ne_top μcell _) (1 : ℝ)) :=
      tendsto_nhds_unique h_summable.hasSum.tendsto_sum_nat h_tendsto_partial
    have h_dite1 : (fun i => if h : MeasurableSet (A i) then
        L (indicatorConstLp sp h (measure_ne_top μcell _) (1 : ℝ)) else 0) =
        fun i => L (indicatorConstLp sp (hA i) (measure_ne_top μcell _) (1 : ℝ)) :=
      funext fun i => by split_ifs with h; rfl; exact absurd (hA i) h
    have h_dite2 : (if h : MeasurableSet (⋃ i, A i) then
        L (indicatorConstLp sp h (measure_ne_top μcell _) (1 : ℝ)) else 0) =
        L (indicatorConstLp sp (MeasurableSet.iUnion hA) (measure_ne_top μcell _) (1 : ℝ)) := by
      split_ifs with h
      · rfl
      · exact absurd (MeasurableSet.iUnion hA) h
    change HasSum (fun i => if h : MeasurableSet (A i) then
        L (indicatorConstLp sp h (measure_ne_top μcell _) (1 : ℝ)) else 0)
      (if h : MeasurableSet (⋃ i, A i) then
        L (indicatorConstLp sp h (measure_ne_top μcell _) (1 : ℝ)) else 0)
    rw [h_dite1, h_dite2, ← h_tsum]
    exact h_summable.hasSum

private lemma signedMeasureOfDual_absolutelyContinuous {s : ℝ} (hs : 1 ≤ s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    (L : StrongDual ℝ (Lp ℝ (ENNReal.ofReal s) μcell)) :
    signedMeasureOfDual hs L ≪ᵥ μcell.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hμA => ?_
  have hμA0 : μcell A = 0 := by
    simpa [Measure.toENNRealVectorMeasure_apply_measurable hA] using hμA
  have h_ind0 : indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ) = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine norm_indicatorConstLp_le.trans ?_
    have hs_pos : 0 < ((ENNReal.ofReal s).toReal)⁻¹ := by
      rw [ENNReal.toReal_ofReal (zero_le_one.trans hs)]
      exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hs)
    simp [measureReal_def, hμA0, one_div, Real.zero_rpow hs_pos.ne']
  simp [signedMeasureOfDual, hA, h_ind0]

private lemma signedMeasureOfDual_simpleFunc_eq {s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal s)]
    (L : StrongDual ℝ (Lp ℝ (ENNReal.ofReal s) μcell))
    (g : Cell → ℝ) (hg_int : Integrable g μcell)
    (hg_rep : ∀ ⦃A : Set Cell⦄ (hA : MeasurableSet A),
      ∫ θ in A, g θ ∂μcell = L (indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ)))
    (ϕ : SimpleFunc Cell ℝ) (hϕ : MemLp ϕ (ENNReal.ofReal s) μcell) :
    L (hϕ.toLp ϕ) = ∫ θ, g θ * ϕ θ ∂μcell := by
  induction ϕ using SimpleFunc.induction with
  | @const c A hA =>
    let ψ := SimpleFunc.piecewise A hA (SimpleFunc.const Cell c) (SimpleFunc.const Cell 0)
    change L (hϕ.toLp ψ) = ∫ θ, g θ * ψ θ ∂μcell
    have h_ind_eq : hϕ.toLp ψ =
        c • indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ) := by
      apply Lp.ext
      have h_smul : ⇑(c • indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ)) =ᵐ[μcell]
          fun θ => c * indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ) θ :=
        Lp.coeFn_smul c (indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ))
      have h_ind_coe : ⇑(indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μcell _) (1 : ℝ)) =ᵐ[μcell]
          A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
      filter_upwards [hϕ.coeFn_toLp, h_smul, h_ind_coe] with θ hθ1 hθ2 hθ3
      rw [hθ1, hθ2, hθ3]
      by_cases hθA : θ ∈ A <;> simp [hθA]
    rw [h_ind_eq, map_smul, smul_eq_mul, ← hg_rep hA]
    have h_int_eq : ∫ θ, g θ * ψ θ ∂μcell = c * ∫ θ in A, g θ ∂μcell := by
      rw [← integral_indicator hA, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      by_cases hθ : θ ∈ A <;> simp [ψ, hθ, mul_comm]
    exact h_int_eq.symm
  | @add ϕ₁ ϕ₂ hdisj ih₁ ih₂ =>
    have h_split := (memLp_add_of_disjoint hdisj ϕ₁.aestronglyMeasurable).mp hϕ
    have h_mem1 : MemLp ϕ₁ (ENNReal.ofReal s) μcell := h_split.1
    have h_mem2 : MemLp ϕ₂ (ENNReal.ofReal s) μcell := h_split.2
    have h_add_toLp : hϕ.toLp ⇑(ϕ₁ + ϕ₂) = h_mem1.toLp ϕ₁ + h_mem2.toLp ϕ₂ := by
      apply Lp.ext
      filter_upwards [hϕ.coeFn_toLp, Lp.coeFn_add (h_mem1.toLp ϕ₁) (h_mem2.toLp ϕ₂),
        h_mem1.coeFn_toLp, h_mem2.coeFn_toLp] with θ h0 h1 h2 h3
      rw [h0, h1]
      simp only [FunLike.coe_add, Pi.add_apply, h2, h3]
    have hgϕ1 : Integrable (fun θ => g θ * ϕ₁ θ) μcell := by
      obtain ⟨C, hC⟩ := ϕ₁.exists_forall_norm_le
      refine Integrable.mono' (hg_int.norm.const_mul C) ?_ (Eventually.of_forall fun θ => ?_)
      · exact hg_int.aestronglyMeasurable.mul ϕ₁.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC θ) (abs_nonneg (g θ))
    have hgϕ2 : Integrable (fun θ => g θ * ϕ₂ θ) μcell := by
      obtain ⟨C, hC⟩ := ϕ₂.exists_forall_norm_le
      refine Integrable.mono' (hg_int.norm.const_mul C) ?_ (Eventually.of_forall fun θ => ?_)
      · exact hg_int.aestronglyMeasurable.mul ϕ₂.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC θ) (abs_nonneg (g θ))
    rw [h_add_toLp, map_add, ih₁ h_mem1, ih₂ h_mem2, ← integral_add hgϕ1 hgϕ2]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only [FunLike.coe_add, Pi.add_apply, mul_add]

end WeakCompactHelpers

/-- **`weak_subseq`** (part of node R1.3): for `1 < r < ∞` and conjugate exponent `s = r / (r - 1)`,
every sequence `f : ℕ → Cell → ℝ` bounded in `L^r(μcell)` by `ENNReal.ofReal K` has a strictly
monotone subsequence `f ∘ φ` converging weakly against every `h ∈ L^s(μcell)` to a function
`g ∈ L^r(μcell)` with `eLpNorm g (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal K`. -/
theorem weak_subseq {r K : ℝ} (hr : 1 < r) {f : ℕ → Cell → ℝ}
    (hf_mem : ∀ j, MemLp (f j) (ENNReal.ofReal r) μcell)
    (hf_bd : ∀ j, eLpNorm (f j) (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal K) :
    ∃ (φ : ℕ → ℕ) (g : Cell → ℝ),
      StrictMono φ ∧
      MemLp g (ENNReal.ofReal r) μcell ∧
      eLpNorm g (ENNReal.ofReal r) μcell ≤ ENNReal.ofReal K ∧
      ∀ h : Cell → ℝ, MemLp h (ENNReal.ofReal (r / (r - 1))) μcell →
        Tendsto (fun j => ∫ θ, f (φ j) θ * h θ ∂μcell) atTop (𝓝 (∫ θ, g θ * h θ ∂μcell)) := by
  let s := r / (r - 1)
  have hrs : r.HolderConjugate s := conjExponent_holder hr
  have hs1 : 1 < s := (Real.holderConjugate_iff.mp hrs.symm).1
  set rp := ENNReal.ofReal r
  set sp := ENNReal.ofReal s
  have : Fact (1 ≤ rp) := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  have : Fact (1 ≤ sp) := ⟨ENNReal.one_le_ofReal.mpr hs1.le⟩
  have hsp_ne_top : sp ≠ ⊤ := ENNReal.ofReal_ne_top
  let K' : ℝ := max K 0
  have hK'_nonneg : 0 ≤ K' := le_max_right K 0
  have hK'_eq : ENNReal.ofReal K' = ENNReal.ofReal K := by
    by_cases hK : 0 ≤ K
    · simp [K', hK]
    · have hK'0 : K' = 0 := max_eq_right (le_of_not_ge hK)
      simp [hK'0, ENNReal.ofReal_of_nonpos (le_of_not_ge hK)]
  have hf_bd' : ∀ j, eLpNorm (f j) rp μcell ≤ ENNReal.ofReal K' := fun j =>
    (hf_bd j).trans_eq hK'_eq.symm
  -- Separability of `Lp ℝ sp μcell` via `ContinuousMap.toLp_denseRange`
  have : TopologicalSpace.SeparableSpace (Lp ℝ sp μcell) :=
    (ContinuousMap.toLp_denseRange ℝ μcell ℝ hsp_ne_top).separableSpace
      (ContinuousMap.toLp sp μcell ℝ).continuous
  -- Sequence of bounded functionals in the closed ball of radius `K'` in `WeakDual ℝ (Lp ℝ sp μcell)`
  let Λ : ℕ → WeakDual ℝ (Lp ℝ sp μcell) := fun j =>
    WeakDual.toStrongDual.symm (pairingFunctional hrs (hf_mem j))
  have hΛ_mem : ∀ j, Λ j ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (Lp ℝ sp μcell)) K' := by
    intro j
    change dist (pairingFunctional hrs (hf_mem j)) 0 ≤ K'
    rw [dist_zero_right]
    exact norm_pairingFunctional_le hrs (hf_mem j) hK'_nonneg (hf_bd' j)
  obtain ⟨Λlim, hΛlim_mem, φ, hφ_mono, hφ_lim⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ sp μcell) 0 K' hΛ_mem
  let L : StrongDual ℝ (Lp ℝ sp μcell) := WeakDual.toStrongDual Λlim
  have hL_norm : ‖L‖ ≤ K' := by simpa [Metric.mem_closedBall, dist_zero_right] using hΛlim_mem
  -- Signed measure induced by `L` and its Radon-Nikodym derivative `g`
  let m : SignedMeasure Cell := signedMeasureOfDual hs1.le L
  have hm_ac : m ≪ᵥ μcell.toENNRealVectorMeasure := signedMeasureOfDual_absolutelyContinuous hs1.le L
  let g : Cell → ℝ := m.rnDeriv μcell
  have hg_meas : Measurable g := SignedMeasure.measurable_rnDeriv m μcell
  have hg_int : Integrable g μcell := SignedMeasure.integrable_rnDeriv m μcell
  have hg_rep : ∀ ⦃A : Set Cell⦄ (hA : MeasurableSet A),
      ∫ θ in A, g θ ∂μcell = L (indicatorConstLp sp hA (measure_ne_top μcell _) (1 : ℝ)) := by
    intro A hA
    have h_wd := SignedMeasure.withDensityᵥ_rnDeriv_eq m μcell hm_ac
    have h_eval := congrArg (fun ν : SignedMeasure Cell => ν A) h_wd
    rw [withDensityᵥ_apply hg_int hA] at h_eval
    exact h_eval.trans (by simp [m, signedMeasureOfDual, hA, sp])
  -- Truncated test functions `u n θ = sign(g θ) * min(|g θ|, n)^(r - 1)` show `g ∈ L^r` with `‖g‖_r ≤ K'`
  have hu_bound : ∀ n : ℕ, ∫ θ, (min |g θ| (n : ℝ)) ^ r ∂μcell ≤ K' ^ r := by
    intro n
    let sgn : Cell → ℝ := fun θ => if 0 ≤ g θ then 1 else -1
    let u : Cell → ℝ := fun θ => sgn θ * (min |g θ| (n : ℝ)) ^ (r - 1)
    have hsgn_meas : Measurable sgn := measurable_const.ite (measurableSet_le measurable_const hg_meas) measurable_const
    have hmin_meas : Measurable (fun θ => min |g θ| (n : ℝ)) :=
      hg_meas.abs.min measurable_const
    have hu_meas : Measurable u := hsgn_meas.mul (hmin_meas.pow_const (r - 1))
    have hu_bdd : ∀ θ, |u θ| ≤ (n : ℝ) ^ (r - 1) := by
      intro θ
      have hsgn_abs : |sgn θ| = 1 := by by_cases hθ : 0 ≤ g θ <;> simp [sgn, hθ]
      have hmin_nn : 0 ≤ min |g θ| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
      have hmin_le : min |g θ| (n : ℝ) ≤ (n : ℝ) := min_le_right _ _
      calc
        |u θ| = |sgn θ| * |(min |g θ| (n : ℝ)) ^ (r - 1)| := abs_mul _ _
        _ = (min |g θ| (n : ℝ)) ^ (r - 1) := by
          rw [hsgn_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hmin_nn _)]
        _ ≤ (n : ℝ) ^ (r - 1) :=
          Real.rpow_le_rpow hmin_nn hmin_le (sub_nonneg.mpr hr.le)
    have hu_mem : MemLp u sp μcell :=
      MemLp.of_bound hu_meas.aestronglyMeasurable ((n : ℝ) ^ (r - 1)) (Eventually.of_forall hu_bdd)
    have h_simple_id : L (hu_mem.toLp u) = ∫ θ, g θ * u θ ∂μcell := by
      let ϕ : ℕ → SimpleFunc Cell ℝ := fun k =>
        SimpleFunc.approxOn u hu_meas (range u ∪ {0}) 0 (by simp) k
      have h_lhs : Tendsto (fun k => L ((SimpleFunc.memLp_approxOn_range hu_meas hu_mem k).toLp (ϕ k)))
          atTop (𝓝 (L (hu_mem.toLp u))) :=
        L.continuous.continuousAt.tendsto.comp
          (SimpleFunc.tendsto_approxOn_range_Lp hsp_ne_top hu_meas hu_mem)
      have h_rhs : Tendsto (fun k => ∫ θ, g θ * ϕ k θ ∂μcell)
          atTop (𝓝 (∫ θ, g θ * u θ ∂μcell)) := by
        refine tendsto_integral_of_dominated_convergence
          (fun θ => (2 * (n : ℝ) ^ (r - 1)) * |g θ|) ?_ (hg_int.norm.const_mul _) ?_ ?_
        · intro k
          exact hg_int.aestronglyMeasurable.mul (ϕ k).aestronglyMeasurable
        · intro k
          refine Eventually.of_forall fun θ => ?_
          have hϕ_bd : ‖(ϕ k) θ‖ ≤ ‖u θ‖ + ‖u θ‖ :=
            SimpleFunc.norm_approxOn_zero_le hu_meas (by simp : (0 : ℝ) ∈ range u ∪ {0}) θ k
          have h_bd2 : |(ϕ k) θ| ≤ 2 * (n : ℝ) ^ (r - 1) := by
            rw [Real.norm_eq_abs, Real.norm_eq_abs] at hϕ_bd
            linarith [hϕ_bd, hu_bdd θ]
          calc
            ‖g θ * ϕ k θ‖ = |ϕ k θ| * |g θ| := by rw [Real.norm_eq_abs, abs_mul, mul_comm]
            _ ≤ (2 * (n : ℝ) ^ (r - 1)) * |g θ| :=
              mul_le_mul_of_nonneg_right h_bd2 (abs_nonneg _)
        · refine Eventually.of_forall fun θ => ?_
          refine tendsto_const_nhds.mul
            (SimpleFunc.tendsto_approxOn hu_meas (by simp : (0 : ℝ) ∈ range u ∪ {0}) ?_)
          exact subset_closure (by simp)
      have h_step : ∀ k, L ((SimpleFunc.memLp_approxOn_range hu_meas hu_mem k).toLp (ϕ k)) =
          ∫ θ, g θ * ϕ k θ ∂μcell := fun k =>
        signedMeasureOfDual_simpleFunc_eq L g hg_int hg_rep (ϕ k)
          (SimpleFunc.memLp_approxOn_range hu_meas hu_mem k)
      exact tendsto_nhds_unique (by simpa only [h_step] using h_lhs) h_rhs
    have h_gu : ∀ θ, (min |g θ| (n : ℝ)) ^ r ≤ g θ * u θ := by
      intro θ
      have h_gsgn : |g θ| = g θ * sgn θ := by
        by_cases hθ : 0 ≤ g θ
        · simp [sgn, hθ, abs_of_nonneg hθ]
        · simp [sgn, hθ, abs_of_neg (lt_of_not_ge hθ)]
      have hmin_nn : 0 ≤ min |g θ| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
      calc
        (min |g θ| (n : ℝ)) ^ r
            = (min |g θ| (n : ℝ)) ^ (1 + (r - 1)) := by ring_nf
        _ = min |g θ| (n : ℝ) * (min |g θ| (n : ℝ)) ^ (r - 1) := by
          rw [Real.rpow_add_of_nonneg hmin_nn zero_le_one (sub_nonneg.mpr hr.le), Real.rpow_one]
        _ ≤ |g θ| * (min |g θ| (n : ℝ)) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hmin_nn _)
        _ = (g θ * sgn θ) * (min |g θ| (n : ℝ)) ^ (r - 1) := by rw [h_gsgn]
        _ = g θ * u θ := by simp only [u, mul_assoc]
    have hgu_int : Integrable (fun θ => g θ * u θ) μcell := by
      refine Integrable.mono' (hg_int.norm.const_mul ((n : ℝ) ^ (r - 1)))
        (hg_int.aestronglyMeasurable.mul hu_meas.aestronglyMeasurable)
        (Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu_bdd θ) (abs_nonneg (g θ))
    have hmin_int : Integrable (fun θ => (min |g θ| (n : ℝ)) ^ r) μcell := by
      refine (memLp_top_of_bound (hmin_meas.pow_const r).aestronglyMeasurable ((n : ℝ) ^ r)
        (Eventually.of_forall fun θ => ?_)).integrable le_top
      have hmin_nn : 0 ≤ min |g θ| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hmin_nn r)]
      exact Real.rpow_le_rpow hmin_nn (min_le_right _ _) (zero_le_one.trans hr.le)
    let I : ℝ := ∫ θ, (min |g θ| (n : ℝ)) ^ r ∂μcell
    have hI_nn : 0 ≤ I :=
      integral_nonneg fun θ => Real.rpow_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n)) r
    have hrs_mul : (r - 1) * s = r := by
      have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
      simp only [s]
      field_simp
    have h_norm_u : ‖hu_mem.toLp u‖ = I ^ (1 / s) := by
      rw [Lp.norm_def, eLpNorm_congr_ae hu_mem.coeFn_toLp,
        eLpNorm_ofReal_eq_integral_rpow hrs.symm.pos hu_mem]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      dsimp only
      have hsgn_abs : |sgn θ| = 1 := by by_cases hθ : 0 ≤ g θ <;> simp [sgn, hθ]
      have hmin_nn : 0 ≤ min |g θ| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
      rw [Real.norm_eq_abs, abs_mul, hsgn_abs, one_mul,
        abs_of_nonneg (Real.rpow_nonneg hmin_nn _), ← Real.rpow_mul hmin_nn, hrs_mul]
    have hI_le : I ≤ K' * I ^ (1 / s) := by
      calc
        I ≤ ∫ θ, g θ * u θ ∂μcell := integral_mono hmin_int hgu_int h_gu
        _ = L (hu_mem.toLp u) := h_simple_id.symm
        _ ≤ |L (hu_mem.toLp u)| := le_abs_self _
        _ ≤ ‖L‖ * ‖hu_mem.toLp u‖ := L.le_opNorm _
        _ ≤ K' * ‖hu_mem.toLp u‖ := mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)
        _ = K' * I ^ (1 / s) := by rw [h_norm_u]
    rcases hI_nn.eq_or_lt with hI0 | hI_pos
    · change I ≤ K' ^ r
      rw [← hI0]
      exact Real.rpow_nonneg hK'_nonneg r
    · have h_pow_mul : I ^ (1 / r) * I ^ (1 / s) = I := by
        rw [← Real.rpow_add hI_pos]
        simp only [one_div]
        rw [hrs.inv_add_inv_eq_one, Real.rpow_one]
      have h_pow_pos : 0 < I ^ (1 / s) := Real.rpow_pos_of_pos hI_pos _
      have h_le_root : I ^ (1 / r) ≤ K' := by
        refine le_of_mul_le_mul_right ?_ h_pow_pos
        rw [h_pow_mul]
        exact hI_le
      have h_pow_r : (I ^ (1 / r)) ^ r = I := by
        rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hrs.pos.ne', Real.rpow_one]
      calc
        I = (I ^ (1 / r)) ^ r := h_pow_r.symm
        _ ≤ K' ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) h_le_root hrs.pos.le
  -- Pass to the limit via monotone convergence to deduce `g ∈ L^r` and `eLpNorm g rp μcell ≤ ENNReal.ofReal K`
  let F : ℕ → Cell → ℝ≥0∞ := fun n θ => ENNReal.ofReal ((min |g θ| (n : ℝ)) ^ r)
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    ((hg_meas.abs.min measurable_const).pow_const r).ennreal_ofReal
  have hF_mono : Monotone F := by
    intro m n hmn θ
    refine ENNReal.ofReal_le_ofReal ?_
    have hm_nn : 0 ≤ min |g θ| (m : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg m)
    exact Real.rpow_le_rpow hm_nn (min_le_min_left _ (Nat.cast_le.mpr hmn)) hrs.pos.le
  have hF_lim : ∀ θ, Tendsto (fun n => F n θ) atTop (𝓝 (‖g θ‖ₑ ^ r)) := by
    intro θ
    obtain ⟨N, hN⟩ := exists_nat_ge |g θ|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have h_eq : min |g θ| (n : ℝ) = |g θ| := min_eq_left (hN.trans (Nat.cast_le.mpr hn))
    simp only [F, h_eq]
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hrs.pos.le]
  have h_lint_tendsto :
      Tendsto (fun n => ∫⁻ θ, F n θ ∂μcell) atTop (𝓝 (∫⁻ θ, ‖g θ‖ₑ ^ r ∂μcell)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hF_meas n).aemeasurable)
      (Eventually.of_forall fun θ m n hmn => hF_mono hmn θ)
      (Eventually.of_forall hF_lim)
  have h_lint_bd : ∀ n, ∫⁻ θ, F n θ ∂μcell ≤ ENNReal.ofReal (K' ^ r) := by
    intro n
    have hmin_meas : Measurable (fun θ => min |g θ| (n : ℝ)) := hg_meas.abs.min measurable_const
    have hmin_int : Integrable (fun θ => (min |g θ| (n : ℝ)) ^ r) μcell := by
      refine (memLp_top_of_bound (hmin_meas.pow_const r).aestronglyMeasurable ((n : ℝ) ^ r)
        (Eventually.of_forall fun θ => ?_)).integrable le_top
      have hmin_nn : 0 ≤ min |g θ| (n : ℝ) := le_min (abs_nonneg _) (Nat.cast_nonneg n)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hmin_nn r)]
      exact Real.rpow_le_rpow hmin_nn (min_le_right _ _) hrs.pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_int
      (Eventually.of_forall fun θ => Real.rpow_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg n)) r)]
    exact ENNReal.ofReal_le_ofReal (hu_bound n)
  have h_lint_g_le : ∫⁻ θ, ‖g θ‖ₑ ^ r ∂μcell ≤ ENNReal.ofReal (K' ^ r) :=
    le_of_tendsto h_lint_tendsto (Eventually.of_forall h_lint_bd)
  have hrp0 : rp ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hrs.pos
  have hrpt : rp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hg_eLpNorm_le : eLpNorm g rp μcell ≤ ENNReal.ofReal K := by
    rw [← hK'_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hrp0 hrpt hg_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hrs.pos.le]
    calc
      (∫⁻ θ, ‖g θ‖ₑ ^ r ∂μcell) ^ (1 / r)
          ≤ (ENNReal.ofReal (K' ^ r)) ^ (1 / r) :=
        ENNReal.rpow_le_rpow h_lint_g_le (one_div_nonneg.mpr hrs.pos.le)
      _ = ENNReal.ofReal ((K' ^ r) ^ (1 / r)) :=
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK'_nonneg r) (one_div_nonneg.mpr hrs.pos.le)
      _ = ENNReal.ofReal K' := by
        rw [← Real.rpow_mul hK'_nonneg, mul_one_div_cancel hrs.pos.ne', Real.rpow_one]
  have hg_mem : MemLp g rp μcell := hg_eLpNorm_le.trans_lt ENNReal.ofReal_lt_top
  -- Identify `L = pairingFunctional hrs hg_mem` on all of `Lp ℝ sp μcell`
  have hL_eq : ∀ H : Lp ℝ sp μcell, L H = pairingFunctional hrs hg_mem H := by
    refine Lp.induction hsp_ne_top (fun H => L H = pairingFunctional hrs hg_mem H) ?_ ?_ ?_
    · intro c A hA hμA
      rw [Lp.simpleFunc.coe_indicatorConst]
      have h_ind_smul : indicatorConstLp sp hA hμA.ne c =
          c • indicatorConstLp sp hA hμA.ne (1 : ℝ) := by
        have h1 : ⇑(indicatorConstLp sp hA hμA.ne c) =ᵐ[μcell] A.indicator (fun _ => c) :=
          indicatorConstLp_coeFn
        have h2 : ⇑(c • indicatorConstLp sp hA hμA.ne (1 : ℝ)) =ᵐ[μcell]
            fun θ => c * indicatorConstLp sp hA hμA.ne (1 : ℝ) θ :=
          Lp.coeFn_smul c (indicatorConstLp sp hA hμA.ne (1 : ℝ))
        have h3 : ⇑(indicatorConstLp sp hA hμA.ne (1 : ℝ)) =ᵐ[μcell]
            A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
        apply Lp.ext
        filter_upwards [h1, h2, h3] with θ hθ1 hθ2 hθ3
        rw [hθ1, hθ2, hθ3]
        by_cases hθA : θ ∈ A <;> simp [hθA]
      rw [h_ind_smul, map_smul, map_smul]
      congr 1
      have h_rhs : pairingFunctional hrs hg_mem (indicatorConstLp sp hA hμA.ne (1 : ℝ)) =
          ∫ θ in A, g θ ∂μcell := by
        change ∫ θ, g θ * (indicatorConstLp sp hA hμA.ne (1 : ℝ) : Cell → ℝ) θ ∂μcell =
          ∫ θ in A, g θ ∂μcell
        have h_coe : ⇑(indicatorConstLp sp hA hμA.ne (1 : ℝ)) =ᵐ[μcell]
            A.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
        rw [← integral_indicator hA]
        refine integral_congr_ae ?_
        filter_upwards [h_coe] with θ hθ
        rw [hθ]
        by_cases hθA : θ ∈ A <;> simp [hθA]
      rw [h_rhs, hg_rep hA]
    · intro f₁ f₂ hf₁ hf₂ _ ih₁ ih₂
      rw [map_add, map_add, ih₁, ih₂]
    · exact isClosed_eq L.continuous (pairingFunctional hrs hg_mem).continuous
  refine ⟨φ, g, hφ_mono, hg_mem, hg_eLpNorm_le, ?_⟩
  intro h hh
  have h_eval : Tendsto (fun j => Λ (φ j) (hh.toLp h)) atTop (𝓝 (Λlim (hh.toLp h))) :=
    (WeakDual.eval_continuous (hh.toLp h)).continuousAt.tendsto.comp hφ_lim
  have h_lhs : (fun j => Λ (φ j) (hh.toLp h)) = fun j => ∫ θ, f (φ j) θ * h θ ∂μcell := by
    ext j
    exact pairingFunctional_apply_toLp hrs (hf_mem (φ j)) hh
  have h_rhs : Λlim (hh.toLp h) = ∫ θ, g θ * h θ ∂μcell := by
    change L (hh.toLp h) = ∫ θ, g θ * h θ ∂μcell
    rw [hL_eq, pairingFunctional_apply_toLp hrs hg_mem hh]
  simpa only [h_lhs, h_rhs] using h_eval

end ThermalCrystals

