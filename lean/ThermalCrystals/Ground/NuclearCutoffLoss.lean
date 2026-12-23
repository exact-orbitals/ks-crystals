module

public import ThermalCrystals.Ground.NuclearCutoffDefs
public import ThermalCrystals.Ground.OneHoleSelectedSpectatorRegularity
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.Ground.MultiplierGroundTagPoles
public import ThermalCrystals.L2Norm

/-!
# The part removed by the auxiliary hole

The two-hole mask of width `ρ` changes a selected column only where a spectator lies near the second
center. Hardy's inequality and the count-weighted gradient bound make this part `O(ρ)` in `L²`
(`nuclearCutoff_loss_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff BigOperators

namespace ThermalCrystals.Ground

open Interacting

local notation "Modes" => Fin 3 → ℤ

/-! ## Distances on the torus and in the chart -/

/-- Continuous linear map `θ ↦ fromCoord S θ` from reduced coordinates to `Phys`. -/
def fromCoordCLM (S : Lattice) : (Fin 3 → ℝ) →L[ℝ] Phys :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (Matrix.toLin' S.A).toContinuousLinearMap

theorem fromCoordCLM_apply (S : Lattice) (u : Fin 3 → ℝ) :
    fromCoordCLM S u = fromCoord S u := rfl

theorem fromCoordCLM_supercell_norm (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) :
    ‖fromCoordCLM (Λ.supercell l hl)‖ = (l : ℝ) * ‖fromCoordCLM Λ‖ := by
  have hsmul : fromCoordCLM (Λ.supercell l hl) = (l : ℝ) • fromCoordCLM Λ := by
    ext u i
    simp [fromCoordCLM_apply, fromCoord, Lattice.supercell, Matrix.smul_mulVec]
  rw [hsmul, norm_smul, Real.norm_natCast]

/-- On any lattice `S`, the chart displacement from `c` is bounded by `‖fromCoordCLM S‖` times
the torus distance from `reducePosition S c`. -/
theorem norm_chartPoint_sub_le_dist (S : Lattice) (c : Phys) (θ : Cell) :
    ‖Transport.chartPoint S c θ - c‖ ≤ ‖fromCoordCLM S‖ * dist (reducePosition S c) θ := by
  let u : Fin 3 → ℝ := toCoord S (Transport.chartPoint S c θ - c)
  have hu_eq : fromCoordCLM S u = Transport.chartPoint S c θ - c := by
    rw [fromCoordCLM_apply]
    exact fromCoord_toCoord S _
  have hu_norm : ‖u‖ ≤ dist (reducePosition S c) θ := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun d => ?_
    have hmem := (Transport.mem_chartRegion_iff S c (Transport.chartPoint S c θ)).mp
      (Transport.chartPoint_mem_chartRegion S c θ) d
    have hhalf : |u d| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hmem.1], hmem.2⟩
    have hcoe : (u d : UnitAddCircle) = θ d - reducePosition S c d := by
      have hsub : u = toCoord S (Transport.chartPoint S c θ) - toCoord S c := by
        unfold u toCoord
        exact Matrix.mulVec_sub _ _ _
      have hcp := Transport.reducePosition_chartPoint S c θ
      change (u d : UnitAddCircle) = θ d - (toCoord S c d : UnitAddCircle)
      rw [← hcp]
      change (u d : UnitAddCircle) =
        (toCoord S (Transport.chartPoint S c θ) d : UnitAddCircle) -
          (toCoord S c d : UnitAddCircle)
      rw [hsub, Pi.sub_apply, AddCircle.coe_sub]
    have hle_circle : |u d| ≤ ‖(u d : UnitAddCircle)‖ := by
      rw [UnitAddCircle.norm_eq]
      by_cases hk : round (u d) = 0
      · simp [hk]
      · have hk1 : (1 : ℝ) ≤ |(round (u d) : ℝ)| := by
          exact_mod_cast Int.one_le_abs hk
        have htri : |(round (u d) : ℝ)| ≤ |u d - (round (u d) : ℝ)| + |u d| := by
          have h1 := abs_add_le ((round (u d) : ℝ) - u d) (u d)
          rw [sub_add_cancel, abs_sub_comm] at h1
          exact h1
        linarith
    rw [Real.norm_eq_abs]
    calc
      |u d| ≤ ‖(u d : UnitAddCircle)‖ := hle_circle
      _ = dist (reducePosition S c d) (θ d) := by
        rw [hcoe, dist_comm, dist_eq_norm]
      _ ≤ dist (reducePosition S c) θ := dist_le_pi_dist _ _ d
  rw [← hu_eq]
  exact (fromCoordCLM S).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _))

/-- A constant of the lattice `Λ`. In the supercell of side `l`, the box of half-side `4 ρ / l` in
reduced coordinates lies in the ball of radius `nuclearBoxConst Λ * ρ`. -/
def nuclearBoxConst (Λ : Lattice) : ℝ :=
  4 * ‖fromCoordCLM Λ‖ + 1

theorem nuclearBoxConst_pos (Λ : Lattice) : 0 < nuclearBoxConst Λ := by
  unfold nuclearBoxConst
  positivity

/-- On `S = Λ.supercell l hl`, any torus point within distance `4 * (ρ / l)` of `reducePosition S c`
lies in `torusBall S c r` whenever `0 < ρ` and `nuclearBoxConst Λ * ρ ≤ r`. -/
theorem mem_radialCoreBall_of_dist_lt_supercell (Λ : Lattice) {l : ℕ} (hl : 1 ≤ l)
    (c : Phys) {ρ r : ℝ} (hρ : 0 < ρ) (hr : nuclearBoxConst Λ * ρ ≤ r) {θ : Cell}
    (hdist : dist (reducePosition (Λ.supercell l hl) c) θ < 4 * (ρ / (l : ℝ))) :
    θ ∈ torusBall (Λ.supercell l hl) c r := by
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hchart_le : ‖Transport.chartPoint S c θ - c‖ ≤ r := by
    calc
      ‖Transport.chartPoint S c θ - c‖
        ≤ ‖fromCoordCLM S‖ * dist (reducePosition S c) θ :=
          norm_chartPoint_sub_le_dist S c θ
      _ ≤ ((l : ℝ) * ‖fromCoordCLM Λ‖) * (4 * (ρ / (l : ℝ))) := by
          rw [fromCoordCLM_supercell_norm]
          exact mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ = 4 * ‖fromCoordCLM Λ‖ * ρ := by
          field_simp [hl0.ne']
      _ ≤ nuclearBoxConst Λ * ρ := by
          unfold nuclearBoxConst
          nlinarith
      _ ≤ r := hr
  exact ⟨Transport.chartPoint S c θ,
    mem_closedBall_iff_norm.mpr hchart_le,
    Transport.reducePosition_chartPoint S c θ⟩

/-! ## The part removed is small in `L²` -/

private theorem one_sub_prod_le_sum_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hk0 : 0 ≤ a k := h0 k (Finset.mem_insert_self k s)
    have hk1 : a k ≤ 1 := h1 k (Finset.mem_insert_self k s)
    have hP0 : 0 ≤ ∏ i ∈ s, a i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, a i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    nlinarith

private theorem one_sub_nuclearCutoff_sq_le_sum_indicator (S : Lattice)
    (m : ℕ) (R : Phys) {δ r_in : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ : Cell, dist (reducePosition S R) θ < 4 * δ → θ ∈ torusBall S R r_in)
    (p : TwoColumnIndex m) :
    (1 - nuclearCutoff (reducePosition S R) δ m p) ^ 2 ≤
      ∑ i : Fin m,
        (torusBall S R r_in).indicator
          (fun _ => (1 : ℝ)) (p.2.2.2 i).1 := by
  have h0 := nuclearCutoff_nonneg (reducePosition S R) δ m p
  have h1 := nuclearCutoff_le_one (reducePosition S R) δ m p
  have hsq : (1 - nuclearCutoff (reducePosition S R) δ m p) ^ 2 ≤
      1 - nuclearCutoff (reducePosition S R) δ m p := by
    nlinarith
  refine hsq.trans ((one_sub_prod_le_sum_one_sub Finset.univ
    (fun i : Fin m => holeFactor (reducePosition S R) δ (p.2.2.2 i).1)
    (fun i _ => (holeFactor_mem _ _ _).1)
    (fun i _ => (holeFactor_mem _ _ _).2)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hmem : (p.2.2.2 i).1 ∈ torusBall S R r_in
  · rw [Set.indicator_of_mem hmem]
    linarith [(holeFactor_mem (reducePosition S R) δ (p.2.2.2 i).1).1]
  · rw [Set.indicator_of_notMem hmem]
    have hdist : 4 * δ ≤ dist (reducePosition S R) (p.2.2.2 i).1 := by
      by_contra hlt
      exact hmem (hbox _ (not_le.mp hlt))
    rw [holeFactor_eq_one hδ hdist, sub_self]

theorem lintegral_eNorm_sq_holdOneMoreFun (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (v : ColumnSpace S n) :
    ∫⁻ qp, ‖Function.uncurry (holdOneMoreFun S hn v) qp‖ₑ ^ 2
        ∂((cellMeasure S).prod (twoTagColumnMeasure S m)) =
      (n : ℝ≥0∞) * ‖v‖ₑ ^ 2 := by
  have hmeas : StronglyMeasurable (Function.uncurry (holdOneMoreFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_holdOneMore hn))
  rw [MeasureTheory.lintegral_prod _ (hmeas.measurable.eNorm.pow_const 2).aemeasurable]
  dsimp only [Function.uncurry]
  have hsq : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hpoint : ∀ θ : Cell,
      (∫⁻ p, ‖holdOneMoreFun S hn v θ p‖ₑ ^ 2 ∂twoTagColumnMeasure S m) =
        (n : ℝ≥0∞) * ∫⁻ p, ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2 ∂twoTagColumnMeasure S m := by
    intro θ
    calc
      (∫⁻ p, ‖holdOneMoreFun S hn v θ p‖ₑ ^ 2 ∂twoTagColumnMeasure S m) =
          ∫⁻ p, (n : ℝ≥0∞) * ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2 ∂twoTagColumnMeasure S m := by
        refine lintegral_congr fun p => ?_
        rw [holdOneMoreFun, eNorm_mul, mul_pow, hsq]
      _ = (n : ℝ≥0∞) * ∫⁻ p, ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2 ∂twoTagColumnMeasure S m :=
        lintegral_const_mul _
          (((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).comp
            ((measurable_holdOneMore hn).comp measurable_prodMk_left))
  have hm_inner : Measurable fun θ : Cell =>
      ∫⁻ p, ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2 ∂twoTagColumnMeasure S m :=
    Measurable.lintegral_prod_right'
      (f := fun qp : Cell × TwoColumnIndex m => ‖v (holdOneMore hn qp)‖ₑ ^ 2)
      (((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).comp
        (measurable_holdOneMore hn))
  have hv_sq : ∫⁻ q, ‖v q‖ₑ ^ 2 ∂columnMeasure S n = ‖v‖ₑ ^ 2 := by
    have hfin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
    have h := norm_sq_toLp (Lp.memLp v)
    rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable v)] at h
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal hfin.ne]
  rw [lintegral_congr hpoint, lintegral_const_mul _ hm_inner,
    lintegral_holdOneMore S hn ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2),
    hv_sq]

/-- `holdOneMoreL2 S hn v` is square-integrable on `cellMeasure S`. -/
theorem memLp_holdOneMoreL2 (S : Lattice) {n m : ℕ} (hn : n = m + 1) (v : ColumnSpace S n) :
    MemLp (holdOneMoreL2 S hn v) 2 (cellMeasure S) := by
  have hmeas : StronglyMeasurable (Function.uncurry (holdOneMoreFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_holdOneMore hn))
  refine memLp_curryL2 hmeas ?_
  rw [lintegral_eNorm_sq_holdOneMoreFun S hn v]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
    (ENNReal.pow_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))

private theorem eNorm_sq_Lp_col' (S : Lattice) (m : ℕ) (g : ColumnSpace' S m) :
    ‖g‖ₑ ^ 2 = ∫⁻ c, ‖g c‖ₑ ^ 2 ∂twoTagColumnMeasure S m := by
  have hfin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have h := norm_sq_toLp (Lp.memLp g)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable g)] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal hfin.ne]

/-- `n |v|²` on the configurations with electron `j_a` in `B_a` and electron `j_b` in `B_b`. -/
private def pairSwapTerm (S : Lattice) {n : ℕ} (B_a B_b : Set Cell)
    (j_a j_b : Fin n) (v : ColumnSpace S n) (q : ColumnIndex n) : ℝ≥0∞ :=
  B_a.indicator (fun _ => (1 : ℝ≥0∞)) (q.2.2 j_a).1 *
    B_b.indicator (fun _ => (1 : ℝ≥0∞)) (q.2.2 j_b).1 *
    ((n : ℝ≥0∞) * ‖v q‖ₑ ^ 2)

private theorem measurable_pairSwapTerm (S : Lattice) {n : ℕ} {B_a B_b : Set Cell}
    (hB_a : MeasurableSet B_a) (hB_b : MeasurableSet B_b)
    (j_a j_b : Fin n) (v : ColumnSpace S n) :
    Measurable (pairSwapTerm S B_a B_b j_a j_b v) := by
  have hpos : ∀ j : Fin n, Measurable (fun q : ColumnIndex n => (q.2.2 j).1) :=
    fun j => measurable_fst.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hfv : Measurable (fun q : ColumnIndex n => (n : ℝ≥0∞) * ‖v q‖ₑ ^ 2) :=
    ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).const_mul _
  exact (((measurable_const.indicator hB_a).comp (hpos j_a)).mul
    ((measurable_const.indicator hB_b).comp (hpos j_b))).mul hfv

private theorem lintegral_pairSwapTerm_swap (S : Lattice) {n : ℕ} {B_a B_b : Set Cell}
    (hB_a : MeasurableSet B_a) (hB_b : MeasurableSet B_b)
    (j_a j_b : Fin n) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖) :
    ∫⁻ q, pairSwapTerm S B_a B_b j_a j_b v q ∂columnMeasure S n =
      ∫⁻ q, pairSwapTerm S B_b B_a j_a j_b v q ∂columnMeasure S n := by
  let π := Equiv.swap j_a j_b
  rw [← (measurePreserving_spectatorPermIndex S π).lintegral_comp
    (measurable_pairSwapTerm S hB_a hB_b j_a j_b v)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsym π] with q hq
  dsimp only [Function.comp_apply, pairSwapTerm, spectatorPermIndex]
  have hfv_eq : ‖v (q.1, q.2.1, q.2.2 ∘ π)‖ₑ = ‖v q‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal hq
  have h1 : π j_a = j_b := Equiv.swap_apply_left j_a j_b
  have h2 : π j_b = j_a := Equiv.swap_apply_right j_a j_b
  rw [hfv_eq, h1, h2, mul_comm (B_a.indicator _ _) (B_b.indicator _ _)]

/-- If `θ ∈ B_a`, then the sum of `pairSwapTerm` over the other electrons, with the first electron
at `θ`, is `n |v|²` times the number of other electrons in `B_b`. -/
private theorem sum_pairSwapTerm (S : Lattice) {n m : ℕ} (hn : n = m + 1) {B_a : Set Cell}
    (B_b : Set Cell) (v : ColumnSpace S n) {θ : Cell} (hθ : θ ∈ B_a) (p : TwoColumnIndex m) :
    ∑ i : Fin m, pairSwapTerm S B_a B_b (tagIndex hn) (Fin.cast hn.symm i.succ) v
        (holdOneMore hn (θ, p)) =
      (∑ i : Fin m, B_b.indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) *
        ((n : ℝ≥0∞) * ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj₀ : ((holdOneMore hn (θ, p)).2.2 (tagIndex hn)).1 = θ := by
    change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (tagIndex hn)).1 = θ
    rw [tagJoin_tagIndex]
  have hji : ((holdOneMore hn (θ, p)).2.2 (Fin.cast hn.symm i.succ)).1 =
      (p.2.2.2 i).1 := by
    change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (Fin.cast hn.symm i.succ)).1 = (p.2.2.2 i).1
    rw [tagJoin_apply]
    simp
  dsimp only [pairSwapTerm]
  rw [hj₀, hji, Set.indicator_of_mem hθ, one_mul]

private theorem nuclearCutoff_loss_pointwise_le_count (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) {δ r_in : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ : Cell, dist (reducePosition S R) θ < 4 * δ → θ ∈ torusBall S R r_in)
    (v : ColumnSpace S n) (θ : Cell) :
    ‖(nuclearChartCutoff S hr₀ R θ : ℂ) •
        (holdOneMoreL2 S hn v θ -
          nuclearCutoffMask S m (reducePosition S R) δ
            (holdOneMoreL2 S hn v θ))‖ₑ ^ 2 ≤
      ∫⁻ p, ∑ i : Fin m,
        pairSwapTerm S (torusBall S R (2 * r₀)) (torusBall S R r_in)
          (tagIndex hn) (Fin.cast hn.symm i.succ) v (holdOneMore hn (θ, p))
        ∂twoTagColumnMeasure S m := by
  by_cases hθ_out : θ ∈ torusBall S R (2 * r₀)
  · by_cases hm : MemLp (holdOneMoreFun S hn v θ) 2 (twoTagColumnMeasure S m)
    · rw [eNorm_smul, mul_pow, eNorm_sq_Lp_col']
      have hcut_le : ‖(nuclearChartCutoff S hr₀ R θ : ℂ)‖ₑ ^ 2 ≤ 1 := by
        rw [enorm_ofReal_sq]
        refine ENNReal.ofReal_le_one.mpr ?_
        have h0 := nuclearChartCutoff_nonneg S hr₀ R θ
        have h1 := nuclearChartCutoff_le_one S hr₀ R θ
        nlinarith
      have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
        rw [enorm_ofReal_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (mul_le_mul' hcut_le le_rfl).trans ((one_mul _).le.trans (lintegral_mono_ae ?_))
      let Vθ := holdOneMoreL2 S hn v θ
      filter_upwards [Lp.coeFn_sub Vθ (nuclearCutoffMask S m (reducePosition S R) δ Vθ),
        nuclearCutoffMask_coe S m (reducePosition S R) δ Vθ,
        coeFn_curryL2 hm] with p hsub haux hsel
      have hsel' : Vθ p = holdOneMoreFun S hn v θ p := hsel
      have hval : (Vθ - nuclearCutoffMask S m (reducePosition S R) δ Vθ) p =
          ((1 - nuclearCutoff (reducePosition S R) δ m p : ℝ) : ℂ) *
            holdOneMoreFun S hn v θ p := by
        rw [hsub, Pi.sub_apply, haux, hsel']
        push_cast
        ring
      rw [hval, eNorm_mul, mul_pow, enorm_ofReal_sq, holdOneMoreFun, eNorm_mul, mul_pow, hsq_n]
      have hind_sum : ENNReal.ofReal ((1 - nuclearCutoff (reducePosition S R) δ m p) ^ 2) ≤
          ∑ i : Fin m,
            (torusBall S R r_in).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1 := by
        calc
          ENNReal.ofReal ((1 - nuclearCutoff (reducePosition S R) δ m p) ^ 2)
            ≤ ENNReal.ofReal
                (∑ i : Fin m,
                  (torusBall S R r_in).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) :=
              ENNReal.ofReal_le_ofReal
                (one_sub_nuclearCutoff_sq_le_sum_indicator S m R hδ hbox p)
          _ = ∑ i : Fin m,
                ENNReal.ofReal
                  ((torusBall S R r_in).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) :=
              ENNReal.ofReal_sum_of_nonneg fun i _ =>
                Set.indicator_nonneg (fun _ _ => zero_le_one) _
          _ = ∑ i : Fin m,
                (torusBall S R r_in).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hpi : (p.2.2.2 i).1 ∈ torusBall S R r_in
              · rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi, ENNReal.ofReal_one]
              · rw [Set.indicator_of_notMem hpi, Set.indicator_of_notMem hpi, ENNReal.ofReal_zero]
      calc
        ENNReal.ofReal ((1 - nuclearCutoff (reducePosition S R) δ m p) ^ 2) *
            ((n : ℝ≥0∞) * ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2)
          ≤ (∑ i : Fin m,
              (torusBall S R r_in).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) *
              ((n : ℝ≥0∞) * ‖v (holdOneMore hn (θ, p))‖ₑ ^ 2) :=
            mul_le_mul' hind_sum le_rfl
        _ = ∑ i : Fin m,
              pairSwapTerm S (torusBall S R (2 * r₀)) (torusBall S R r_in)
                (tagIndex hn) (Fin.cast hn.symm i.succ) v (holdOneMore hn (θ, p)) :=
            (sum_pairSwapTerm S hn _ v hθ_out p).symm
    · have h0 : holdOneMoreL2 S hn v θ = 0 := curryL2_of_not_memLp hm
      rw [h0, map_zero, sub_zero, smul_zero, eNorm_zero, zero_pow two_ne_zero]
      exact zero_le
  · rw [nuclearChartCutoff_eq_zero_of_notMem S hr₀ R hθ_out, Complex.ofReal_zero, zero_smul,
      eNorm_zero, zero_pow two_ne_zero]
    exact zero_le

private theorem restCount_ae_le_two_ball (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (r₀ r_in : ℝ) (R : Phys) (v : ColumnSpace S n) :
    ∀ᵐ θ ∂cellMeasure S,
      (∫⁻ p, ∑ i : Fin m,
        pairSwapTerm S (torusBall S R r_in) (torusBall S R (2 * r₀))
          (tagIndex hn) (Fin.cast hn.symm i.succ) v (holdOneMore hn (θ, p))
        ∂twoTagColumnMeasure S m) ≤
        (torusBall S R r_in).indicator
          (fun y => ‖nuclearRestCountMul S m R (2 * r₀) (holdOneMoreL2 S hn v y)‖ₑ ^ 2) θ := by
  have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [enorm_ofReal_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  filter_upwards [ae_memLp_holdOneMoreFun S hn v] with θ hm
  by_cases hθ_in : θ ∈ torusBall S R r_in
  · rw [Set.indicator_of_mem hθ_in, eNorm_sq_Lp_col']
    refine lintegral_mono_ae ?_
    filter_upwards [nuclearRestCountMul_coe S m R (2 * r₀) (holdOneMoreL2 S hn v θ),
      coeFn_curryL2 hm] with p hmul hsel
    have hsel' : (holdOneMoreL2 S hn v θ) p = holdOneMoreFun S hn v θ p := hsel
    rw [hmul, hsel', eNorm_mul, mul_pow, enorm_ofReal_sq, holdOneMoreFun, eNorm_mul, mul_pow,
      hsq_n]
    have hsym_sq : (nuclearRestCountSymbol S m R (2 * r₀) p) ^ 2 =
        1 + ∑ i : Fin m,
          (torusBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1 := by
      unfold nuclearRestCountSymbol
      exact Real.sq_sqrt (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have hsum_le : (∑ i : Fin m,
        (torusBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) ≤
        ENNReal.ofReal ((nuclearRestCountSymbol S m R (2 * r₀) p) ^ 2) := by
      rw [hsym_sq, ENNReal.ofReal_add zero_le_one
        (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
        ENNReal.ofReal_sum_of_nonneg fun i _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _]
      have heq : (∑ i : Fin m,
          (torusBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) =
          ∑ i : Fin m,
            ENNReal.ofReal
              ((torusBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hpi : (p.2.2.2 i).1 ∈ torusBall S R (2 * r₀)
        · rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem hpi, Set.indicator_of_notMem hpi, ENNReal.ofReal_zero]
      rw [heq]
      exact le_add_self
    rw [sum_pairSwapTerm S hn _ v hθ_in p]
    exact mul_le_mul' hsum_le le_rfl
  · rw [Set.indicator_of_notMem hθ_in]
    have hzero : ∀ p : TwoColumnIndex m,
        (∑ i : Fin m,
          pairSwapTerm S (torusBall S R r_in) (torusBall S R (2 * r₀))
            (tagIndex hn) (Fin.cast hn.symm i.succ) v (holdOneMore hn (θ, p))) = 0 := by
      intro p
      refine Finset.sum_eq_zero fun i _ => ?_
      have hj₀ : ((holdOneMore hn (θ, p)).2.2 (tagIndex hn)).1 = θ := by
        change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (tagIndex hn)).1 = θ
        rw [tagJoin_tagIndex]
      dsimp only [pairSwapTerm]
      rw [hj₀, Set.indicator_of_notMem hθ_in, zero_mul, zero_mul]
    simp_rw [hzero]
    rw [lintegral_zero]

private theorem lintegral_sum_holdOneMore (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (F : Fin m → ColumnIndex n → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ θ, ∫⁻ p, ∑ i : Fin m, F i (holdOneMore hn (θ, p))
        ∂twoTagColumnMeasure S m ∂cellMeasure S) =
      ∑ i : Fin m, ∫⁻ q, F i q ∂columnMeasure S n := by
  have hsum : Measurable (fun q : ColumnIndex n => ∑ i : Fin m, F i q) :=
    Finset.univ.measurable_sum fun i _ => hF i
  exact (lintegral_holdOneMore S hn hsum).trans (lintegral_finsetSum _ fun i _ => hF i)

/-- If `|v|` is symmetric in the spectators, then the part of the selected column removed by the
mask at `R` is bounded in `L²` by the selected column on the ball of radius `r_in` about `R`,
weighted with the number of spectators near `R`: the selected electron and the one that the mask
sees are exchanged. -/
private theorem lintegral_nuclearCutoff_loss_le_restCount_ball (S : Lattice)
    {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) {δ r_in : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ : Cell, dist (reducePosition S R) θ < 4 * δ → θ ∈ torusBall S R r_in)
    (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖) :
    ∫⁻ θ, ‖(nuclearChartCutoff S hr₀ R θ : ℂ) •
        (holdOneMoreL2 S hn v θ -
          nuclearCutoffMask S m (reducePosition S R) δ
            (holdOneMoreL2 S hn v θ))‖ₑ ^ 2 ∂cellMeasure S ≤
      ∫⁻ θ in torusBall S R r_in,
        ‖nuclearRestCountMul S m R (2 * r₀) (holdOneMoreL2 S hn v θ)‖ₑ ^ 2 ∂cellMeasure S := by
  have hB_out : MeasurableSet (torusBall S R (2 * r₀)) :=
    measurableSet_radialCoreBall S R (2 * r₀)
  have hB_in : MeasurableSet (torusBall S R r_in) :=
    measurableSet_radialCoreBall S R r_in
  have h1 : (∫⁻ θ, ‖(nuclearChartCutoff S hr₀ R θ : ℂ) •
        (holdOneMoreL2 S hn v θ -
          nuclearCutoffMask S m (reducePosition S R) δ (holdOneMoreL2 S hn v θ))‖ₑ ^ 2
        ∂cellMeasure S) ≤
      ∑ i : Fin m, ∫⁻ q,
        pairSwapTerm S (torusBall S R (2 * r₀)) (torusBall S R r_in)
          (tagIndex hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n :=
    (lintegral_mono (nuclearCutoff_loss_pointwise_le_count S hn hr₀ R hδ hbox v)).trans_eq
      (lintegral_sum_holdOneMore S hn _ fun _ =>
        measurable_pairSwapTerm S hB_out hB_in _ _ v)
  have h2 : (∑ i : Fin m, ∫⁻ q,
        pairSwapTerm S (torusBall S R (2 * r₀)) (torusBall S R r_in)
          (tagIndex hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n) =
      ∑ i : Fin m, ∫⁻ q,
        pairSwapTerm S (torusBall S R r_in) (torusBall S R (2 * r₀))
          (tagIndex hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n :=
    Finset.sum_congr rfl fun _ _ => lintegral_pairSwapTerm_swap S hB_out hB_in _ _ v hsym
  have h3 : (∑ i : Fin m, ∫⁻ q,
        pairSwapTerm S (torusBall S R r_in) (torusBall S R (2 * r₀))
          (tagIndex hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n) ≤
      ∫⁻ θ in torusBall S R r_in,
        ‖nuclearRestCountMul S m R (2 * r₀) (holdOneMoreL2 S hn v θ)‖ₑ ^ 2 ∂cellMeasure S :=
    ((lintegral_sum_holdOneMore S hn _ fun _ =>
      measurable_pairSwapTerm S hB_in hB_out _ _ v).symm.trans_le
        (lintegral_mono_ae (restCount_ae_le_two_ball S hn r₀ r_in R v))).trans_eq
      (lintegral_indicator hB_in _)
  exact (h1.trans_eq h2).trans h3

private theorem memLp_smul_of_tsupport_closedBall {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {R : Phys} {r : ℝ} {ψ : Phys → ℝ} {F : Phys → H}
    (hcont : Continuous ψ) (hcs : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ closedBall R r)
    (hF : MemLp F 2 (volume.restrict (closedBall R r))) :
    MemLp (fun x => ψ x • F x) 2 (volume : Measure Phys) := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcont
  have hF_ind : MemLp ((closedBall R r).indicator (fun x => M * ‖F x‖)) 2 (volume : Measure Phys) :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).mpr
      (hF.norm.const_mul M)
  have hasm : AEStronglyMeasurable (fun x => ψ x • F x) (volume : Measure Phys) := by
    refine ((aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
      (hcont.aestronglyMeasurable.smul hF.aestronglyMeasurable)).congr ?_
    filter_upwards with x
    by_cases hx : x ∈ closedBall R r
    · rw [Set.indicator_of_mem hx]
      rfl
    · have hx' : x ∉ tsupport ψ := fun h => hx (hsupp h)
      rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx', zero_smul]
  refine hF_ind.mono' hasm ?_
  filter_upwards with x
  by_cases hx : x ∈ closedBall R r
  · rw [Set.indicator_of_mem hx, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  · have hx' : x ∉ tsupport ψ := fun h => hx (hsupp h)
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx', zero_smul, norm_zero]

/-- **Hardy's inequality on a small ball.** If `f` and its first derivatives are square-integrable
near the ball of radius `2 r₀` about `R`, then the integral of `‖f‖²` over the ball of radius
`r ≤ 3 r₀ / 2` is at most `C r²` times the sum of their squared norms on the large ball. The
constant `C` depends on `r₀` only. -/
private theorem cutoff_jet_hardy_ball_bound {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ C_bump : ℝ, 0 ≤ C_bump ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (R : Phys) {O : Set Phys}, IsOpen O → closedBall R (2 * r₀) ⊆ O →
        ∀ {J : List (Fin 3) → Phys → H}, IsHilbertSobolevJetOn O 1 J →
        ∀ {r : ℝ}, 0 ≤ r → r ≤ 3 * r₀ / 2 →
        (∫ x in closedBall R r, ‖J [] x‖ ^ 2) ≤
          C_bump *
            (∑ k ∈ Finset.range 2, ∑ w : Fin k → Fin 3,
              ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) * r ^ 2 := by
  let b := nuclearChartBump hr₀
  have hb_smooth : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨D₀, hD₀⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb_smooth.continuous_fderiv (by simp))
  let D_bump := max D₀ 0
  have hD_bump0 : 0 ≤ D_bump := le_max_right D₀ 0
  refine ⟨4 * (6 * D_bump ^ 2 + 2), by positivity, ?_⟩
  intro H _ _ _ _ R O _hO hBO J hJ r _hr0 hr
  let η : Phys → ℝ := fun x => b (x - R)
  have hη_smooth : ContDiff ℝ ∞ η := hb_smooth.comp (contDiff_id.sub contDiff_const)
  have hη_supp_raw : Function.support η ⊆ closedBall R (2 * r₀) := by
    intro x hx
    by_contra hnot
    rw [mem_closedBall, dist_eq_norm, not_le] at hnot
    exact hx (b.zero_of_le_dist (by rw [dist_zero_right]; exact hnot.le))
  have hη_supp : tsupport η ⊆ closedBall R (2 * r₀) :=
    closure_minimal hη_supp_raw isClosed_closedBall
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall R (2 * r₀)) hη_supp_raw
  let dη : Fin 3 → Phys → ℝ := fun a x => fderiv ℝ η x (EuclideanSpace.single a (1 : ℝ))
  have hdη_cont : ∀ a : Fin 3, Continuous (dη a) := fun a =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ))).continuous.comp
      (hη_smooth.continuous_fderiv (by simp))
  have hdη_cs : ∀ a : Fin 3, HasCompactSupport (dη a) :=
    fun a => hη_cs.fderiv_apply ℝ (EuclideanSpace.single a (1 : ℝ))
  have hdη_supp : ∀ a : Fin 3, tsupport (dη a) ⊆ closedBall R (2 * r₀) :=
    fun a => (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single a (1 : ℝ))).trans hη_supp
  have hdη_le : ∀ (a : Fin 3) (x : Phys), ‖dη a x‖ ≤ D_bump := by
    intro a x
    have hfderiv_eq : fderiv ℝ η x = fderiv ℝ b (x - R) := by
      have h1 : HasFDerivAt (fun y : Phys => y - R) (ContinuousLinearMap.id ℝ Phys) x :=
        (hasFDerivAt_id x).sub_const R
      have h2 : HasFDerivAt b (fderiv ℝ b (x - R)) (x - R) :=
        (hb_smooth.differentiable (by simp) (x - R)).hasFDerivAt
      exact (h2.comp x h1).fderiv
    dsimp only [dη]
    rw [hfderiv_eq]
    calc
      ‖fderiv ℝ b (x - R) (EuclideanSpace.single a (1 : ℝ))‖
        ≤ ‖fderiv ℝ b (x - R)‖ * ‖(EuclideanSpace.single a (1 : ℝ) : Phys)‖ :=
          (fderiv ℝ b (x - R)).le_opNorm _
      _ ≤ D_bump * 1 := by
          have hnorm1 : ‖(EuclideanSpace.single a (1 : ℝ) : Phys)‖ = 1 := by
            simp [EuclideanSpace.single, PiLp.norm_single]
          rw [hnorm1]
          exact mul_le_mul_of_nonneg_right ((hD₀ (x - R)).trans (le_max_left _ _)) zero_le_one
      _ = D_bump := mul_one _
  have hJ0_ball : MemLp (J []) 2 (volume.restrict (closedBall R (2 * r₀))) :=
    (hJ.memLp [] (by simp)).mono_measure (Measure.restrict_mono hBO le_rfl)
  have hJa_ball : ∀ a : Fin 3, MemLp (J [a]) 2 (volume.restrict (closedBall R (2 * r₀))) :=
    fun a => (hJ.memLp [a] (by simp)).mono_measure (Measure.restrict_mono hBO le_rfl)
  let f : Phys → H := fun x => η x • J [] x
  let g : Fin 3 → Phys → H := fun a x => dη a x • J [] x + η x • J [a] x
  have hf_mem : MemLp f 2 (volume : Measure Phys) :=
    memLp_smul_of_tsupport_closedBall hη_smooth.continuous hη_cs hη_supp hJ0_ball
  have hg_mem : ∀ a : Fin 3, MemLp (g a) 2 (volume : Measure Phys) := fun a =>
    (memLp_smul_of_tsupport_closedBall (hdη_cont a) (hdη_cs a) (hdη_supp a) hJ0_ball).add
      (memLp_smul_of_tsupport_closedBall hη_smooth.continuous hη_cs hη_supp (hJa_ball a))
  have hw : HasHilbertWeakGradient f g := by
    intro φ hφ hcs u
    let ψ : Phys → ℝ := fun x => φ x * η x
    have hψ : ContDiff ℝ ∞ ψ := hφ.mul hη_smooth
    have hψ_cs : HasCompactSupport ψ := hcs.mul_right
    have hψ_supp : tsupport ψ ⊆ O :=
      (tsupport_mul_subset_right (f := φ) (g := η)).trans (hη_supp.trans hBO)
    have hweak := hJ.weak [] (by simp) ψ hψ hψ_cs hψ_supp u
    have hu_sum : u = ∑ a : Fin 3, u a • EuclideanSpace.single a (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    have hprod : ∀ x : Phys,
        fderiv ℝ ψ x u • J [] x =
          fderiv ℝ φ x u • f x + φ x • ∑ a : Fin 3, u a • (dη a x • J [] x) := by
      intro x
      have hfd : fderiv ℝ ψ x = φ x • fderiv ℝ η x + η x • fderiv ℝ φ x :=
        (((hφ.differentiable (by simp) x).hasFDerivAt.mul
          (hη_smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
      have hdir : fderiv ℝ η x u = ∑ a : Fin 3, u a * dη a x := by
        conv_lhs => rw [hu_sum]
        simp [dη, map_sum, map_smul]
      rw [hfd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        add_comm, add_smul, mul_comm (η x), ← smul_smul, hdir, mul_comm (φ x), ← smul_smul]
      congr 1
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    have hint1 : Integrable (fun x => fderiv ℝ φ x u • f x) volume :=
      (hf_mem.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp (hφ.continuous_fderiv (by simp)))
        (hcs.fderiv_apply ℝ u)
    have hsum_dη_mem : MemLp (fun x => ∑ a : Fin 3, u a • (dη a x • J [] x)) 2 volume :=
      memLp_finsetSum Finset.univ fun a _ =>
        (memLp_smul_of_tsupport_closedBall (hdη_cont a) (hdη_cs a) (hdη_supp a)
          hJ0_ball).const_smul (u a)
    have hint2 : Integrable (fun x => φ x • ∑ a : Fin 3, u a • (dη a x • J [] x)) volume :=
      (hsum_dη_mem.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hφ.continuous hcs
    have hsum_ηJa_mem : MemLp (fun x => ∑ a : Fin 3, u a • (η x • J [a] x)) 2 volume :=
      memLp_finsetSum Finset.univ fun a _ =>
        (memLp_smul_of_tsupport_closedBall hη_smooth.continuous hη_cs hη_supp
          (hJa_ball a)).const_smul (u a)
    have hint3 : Integrable (fun x => φ x • ∑ a : Fin 3, u a • (η x • J [a] x)) volume :=
      (hsum_ηJa_mem.locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
        hφ.continuous hcs
    simp_rw [hprod] at hweak
    rw [integral_add hint1 hint2] at hweak
    have hrhs_eq : (fun x => ψ x • ∑ a : Fin 3, u a • J [a] x) =
        fun x => φ x • ∑ a : Fin 3, u a • (η x • J [a] x) := by
      funext x
      dsimp only [ψ]
      rw [mul_smul, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_comm (η x)]
    rw [hrhs_eq] at hweak
    have hcomb : (∫ x, φ x • ∑ a : Fin 3, u a • g a x) =
        (∫ x, φ x • ∑ a : Fin 3, u a • (dη a x • J [] x)) +
          ∫ x, φ x • ∑ a : Fin 3, u a • (η x • J [a] x) := by
      rw [← integral_add hint2 hint3]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [g]
      simp_rw [smul_add, Finset.sum_add_distrib, smul_add]
    rw [hcomb]
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc, eq_neg_iff_add_eq_zero.mp hweak])
  have hhardy_int := hardy_hilbert_integrable R hf_mem hg_mem hw
  have hhardy := hardy_hilbert_integral R hf_mem hg_mem hw
  have hJ0_int_r : IntegrableOn (fun x => ‖J [] x‖ ^ 2) (closedBall R r) volume :=
    (hJ0_ball.mono_measure
      (Measure.restrict_mono (closedBall_subset_closedBall (by linarith))
        le_rfl)).integrable_norm_pow (by norm_num)
  have hne_R : ∀ᵐ x ∂(volume : Measure Phys), x ≠ R :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton R)
  have hball_le_hardy : (∫ x in closedBall R r, ‖J [] x‖ ^ 2) ≤
      r ^ 2 * ∫ x, ‖f x‖ ^ 2 / ‖x - R‖ ^ 2 := by
    rw [← integral_const_mul]
    calc
      (∫ x in closedBall R r, ‖J [] x‖ ^ 2)
        ≤ ∫ x in closedBall R r, r ^ 2 * (‖f x‖ ^ 2 / ‖x - R‖ ^ 2) := by
          refine setIntegral_mono_ae_restrict hJ0_int_r (hhardy_int.const_mul (r ^ 2)).integrableOn
            ?_
          change ∀ᵐ x ∂volume.restrict (closedBall R r),
            ‖J [] x‖ ^ 2 ≤ r ^ 2 * (‖f x‖ ^ 2 / ‖x - R‖ ^ 2)
          rw [ae_restrict_iff' measurableSet_closedBall]
          filter_upwards [hne_R] with x hx_ne hx_mem
          have hdist : ‖x - R‖ ≤ r := mem_closedBall_iff_norm.mp hx_mem
          have hpos : 0 < ‖x - R‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hx_ne)
          have hη1 : η x = 1 :=
            b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (hdist.trans hr))
          dsimp only [f]
          rw [hη1, one_smul, ← mul_div_assoc, le_div_iff₀ hpos, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist 2) (sq_nonneg _)
      _ ≤ ∫ x, r ^ 2 * (‖f x‖ ^ 2 / ‖x - R‖ ^ 2) :=
          setIntegral_le_integral (hhardy_int.const_mul (r ^ 2))
            (ae_of_all _ fun x => by positivity)
  have hgrad_le : (∫ x, ∑ a : Fin 3, ‖g a x‖ ^ 2) ≤
      (6 * D_bump ^ 2 + 2) *
        (∑ k ∈ Finset.range 2, ∑ w : Fin k → Fin 3,
          ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) := by
    have hgi : ∀ a : Fin 3, Integrable (fun x => ‖g a x‖ ^ 2) volume :=
      fun a => (hg_mem a).integrable_norm_pow (by norm_num)
    have hJ0_int : IntegrableOn (fun y => ‖J [] y‖ ^ 2) (closedBall R (2 * r₀)) volume :=
      hJ0_ball.integrable_norm_pow (by norm_num)
    have hJa_int : ∀ a : Fin 3,
        IntegrableOn (fun y => ‖J [a] y‖ ^ 2) (closedBall R (2 * r₀)) volume :=
      fun a => (hJa_ball a).integrable_norm_pow (by norm_num)
    have hga_le : ∀ a : Fin 3,
        (∫ x, ‖g a x‖ ^ 2) ≤
          2 * D_bump ^ 2 * (∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2) +
            2 * ∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2 := by
      intro a
      have hout : ∀ x ∉ closedBall R (2 * r₀), ‖g a x‖ ^ 2 = 0 := by
        intro x hx
        have h1 : x ∉ tsupport (dη a) := fun h => hx (hdη_supp a h)
        have h2 : x ∉ tsupport η := fun h => hx (hη_supp h)
        dsimp only [g]
        rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
          zero_smul, zero_smul, add_zero, norm_zero, sq]
        ring
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
      have hrhs_eq : 2 * D_bump ^ 2 * (∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2) +
          2 * (∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2) =
          ∫ y in closedBall R (2 * r₀),
            (2 * D_bump ^ 2 * ‖J [] y‖ ^ 2 + 2 * ‖J [a] y‖ ^ 2) := by
        rw [integral_add (hJ0_int.const_mul _) ((hJa_int a).const_mul _),
          integral_const_mul, integral_const_mul]
      rw [hrhs_eq]
      refine setIntegral_mono_on (hgi a).integrableOn
        ((hJ0_int.const_mul _).add ((hJa_int a).const_mul _)) measurableSet_closedBall fun x _ => ?_
      have htri : ‖g a x‖ ≤ D_bump * ‖J [] x‖ + ‖J [a] x‖ := by
        dsimp only [g]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hdη_le a x) (norm_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (D_bump * ‖J [] x‖ - ‖J [a] x‖)]
    rw [integral_finsetSum Finset.univ fun a _ => hgi a]
    have hsum3 : (∑ a : Fin 3, ∫ x, ‖g a x‖ ^ 2) ≤
        6 * D_bump ^ 2 * (∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2) +
          2 * ∑ a : Fin 3, ∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2 := by
      calc
        (∑ a : Fin 3, ∫ x, ‖g a x‖ ^ 2)
          ≤ ∑ a : Fin 3, (2 * D_bump ^ 2 * (∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2) +
              2 * ∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2) :=
            Finset.sum_le_sum fun a _ => hga_le a
        _ = 6 * D_bump ^ 2 * (∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2) +
              2 * ∑ a : Fin 3, ∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            ring
    refine hsum3.trans ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (∑ w : Fin 0 → Fin 3, ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) =
        ∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2 := by
      simp
    have h1 : (∑ w : Fin 1 → Fin 3, ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) =
        ∑ a : Fin 3, ∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2 := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun w => ?_
      simp [List.ofFn_succ]
    have h0_nn : 0 ≤ ∫ y in closedBall R (2 * r₀), ‖J [] y‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h1_nn : 0 ≤ ∑ a : Fin 3, ∫ y in closedBall R (2 * r₀), ‖J [a] y‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
    rw [h0, h1]
    nlinarith [sq_nonneg D_bump]
  calc
    (∫ x in closedBall R r, ‖J [] x‖ ^ 2)
      ≤ r ^ 2 * ∫ x, ‖f x‖ ^ 2 / ‖x - R‖ ^ 2 := hball_le_hardy
    _ ≤ r ^ 2 * (4 * ∫ x, ∑ a : Fin 3, ‖g a x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hhardy (sq_nonneg r)
    _ ≤ r ^ 2 * (4 * ((6 * D_bump ^ 2 + 2) *
          (∑ k ∈ Finset.range 2, ∑ w : Fin k → Fin 3,
            ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_le (by norm_num)) (sq_nonneg r)
    _ = 4 * (6 * D_bump ^ 2 + 2) *
          (∑ k ∈ Finset.range 2, ∑ w : Fin k → Fin 3,
            ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) * r ^ 2 := by
        ring

/-- **The part removed by the mask is small in `L²`.** If the selected electron satisfies the
count-weighted bound on first derivatives near `R` with constant `K`, then the squared `L²` norm of
the part of the selected column removed by the mask of width `ρ` is at most `C K ρ²`. -/
theorem nuclearCutoff_loss_le (Λ : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₀ C_hardy : ℝ, 0 < ρ₀ ∧ 0 ≤ C_hardy ∧
      ∀ {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1) (R : Phys) {K : ℝ}
        (v : ColumnSpace (Λ.supercell l hl) n),
        Transport.ChartFits (Λ.supercell l hl) (2 * r₀) →
        (∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) n,
          ‖v (spectatorPermIndex π p)‖ = ‖v p‖) →
        OneHoleNuclearSliceJetBound (Λ.supercell l hl) hn 1 R r₀ K v →
        ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
          ∫ θ, ‖(nuclearChartCutoff (Λ.supercell l hl) hr₀ R θ : ℂ) •
            (holdOneMoreL2 (Λ.supercell l hl) hn v θ -
              nuclearCutoffMask (Λ.supercell l hl) m
                (reducePosition (Λ.supercell l hl) R) (ρ / (l : ℝ))
                (holdOneMoreL2 (Λ.supercell l hl) hn v θ))‖ ^ 2
            ∂cellMeasure (Λ.supercell l hl) ≤
            C_hardy * K * ρ ^ 2 := by
  obtain ⟨C_bump, hC_bump0, hhardy_ball⟩ := cutoff_jet_hardy_ball_bound hr₀
  have hbox_pos := nuclearBoxConst_pos Λ
  let ρ₀ : ℝ := 3 * r₀ / (2 * nuclearBoxConst Λ)
  let C_hardy : ℝ := C_bump * (nuclearBoxConst Λ) ^ 2
  refine ⟨ρ₀, C_hardy, by positivity, by positivity, ?_⟩
  intro l hl n m hn R K v hfit hsym hjet ρ hρ
  let S := Λ.supercell l hl
  have hρ0 : 0 < ρ := hρ.1
  have hρ_le : ρ ≤ ρ₀ := hρ.2
  have hr_ρ_le : nuclearBoxConst Λ * ρ ≤ 3 * r₀ / 2 := by
    have h1 : nuclearBoxConst Λ * ρ ≤ nuclearBoxConst Λ * ρ₀ :=
      mul_le_mul_of_nonneg_left hρ_le hbox_pos.le
    have h2 : nuclearBoxConst Λ * ρ₀ = 3 * r₀ / 2 := by
      dsimp only [ρ₀]
      field_simp [hbox_pos.ne']
    linarith
  obtain ⟨O, J, hO, hBO, hJ, hJ0, hE⟩ := hjet
  let f_lost : Cell → ColumnSpace' S m := fun θ =>
    (nuclearChartCutoff S hr₀ R θ : ℂ) •
      (holdOneMoreL2 S hn v θ -
        nuclearCutoffMask S m (reducePosition S R) (ρ / (l : ℝ)) (holdOneMoreL2 S hn v θ))
  have hf_lost_mem : MemLp f_lost 2 (cellMeasure S) := by
    have hsel_mem := memLp_holdOneMoreL2 S hn v
    let Lop := ContinuousLinearMap.id ℂ (ColumnSpace' S m) -
      nuclearCutoffMask S m (reducePosition S R) (ρ / (l : ℝ))
    have hLop_mem : MemLp (fun θ => Lop (holdOneMoreL2 S hn v θ)) 2 (cellMeasure S) :=
      Lop.comp_memLp' hsel_mem
    refine hLop_mem.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_nuclearChartCutoff S hr₀ R)).aestronglyMeasurable).smul
        hLop_mem.aestronglyMeasurable) ?_
    filter_upwards with θ
    dsimp only [f_lost, Lop]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, sub_apply,
      ContinuousLinearMap.id_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_nuclearChartCutoff_le_one S hr₀ R θ)
  have hf_lost_int : Integrable (fun θ => ‖f_lost θ‖ ^ 2) (cellMeasure S) :=
    hf_lost_mem.integrable_norm_pow (by norm_num)
  have hchart := measurePreserving_hardyChartPosition S (Transport.centredChart S R)
  have hfit_r₀ : Transport.ChartFits S r₀ := Transport.chartFits_mono hfit (by linarith)
  have hpull : (∫⁻ θ in torusBall S R (nuclearBoxConst Λ * ρ),
      ‖nuclearRestCountMul S m R (2 * r₀) (holdOneMoreL2 S hn v θ)‖ₑ ^ 2 ∂cellMeasure S) =
      ∫⁻ x in closedBall R (nuclearBoxConst Λ * ρ), ‖J [] x‖ₑ ^ 2 ∂(volume : Measure Phys) := by
    have hB_in : MeasurableSet (torusBall S R (nuclearBoxConst Λ * ρ)) :=
      measurableSet_radialCoreBall S R _
    rw [← lintegral_indicator hB_in]
    let g_phys : Phys → ℝ≥0∞ :=
      (closedBall R (nuclearBoxConst Λ * ρ)).indicator (fun x => ‖J [] x‖ₑ ^ 2)
    have hg_ae : AEMeasurable g_phys
        ((volume : Measure Phys).restrict (hardyChartRegion S (Transport.centredChart S R))) := by
      have hJm : AEStronglyMeasurable (J []) (volume.restrict (closedBall R (nuclearBoxConst Λ * ρ))) :=
        ((hJ.memLp [] (by simp)).mono_measure
          (Measure.restrict_mono
            ((closedBall_subset_closedBall (by linarith)).trans hBO)
            le_rfl)).aestronglyMeasurable
      exact (((aemeasurable_indicator_iff measurableSet_closedBall).mpr
        (hJm.eNorm.pow_const 2)).restrict)
    have hpt : ∀ θ : Cell,
        (torusBall S R (nuclearBoxConst Λ * ρ)).indicator
          (fun y => ‖nuclearRestCountMul S m R (2 * r₀) (holdOneMoreL2 S hn v y)‖ₑ ^ 2) θ =
          g_phys (Transport.chartPoint S R θ) := by
      intro θ
      have hiff : θ ∈ torusBall S R (nuclearBoxConst Λ * ρ) ↔
          Transport.chartPoint S R θ ∈ closedBall R (nuclearBoxConst Λ * ρ) := by
        rw [Transport.mem_radialCoreBall_iff_chartPoint hfit (by linarith) R θ,
          mem_closedBall_iff_norm]
      by_cases hθ : θ ∈ torusBall S R (nuclearBoxConst Λ * ρ)
      · have hx := hiff.mp hθ
        have hx2 : Transport.chartPoint S R θ ∈ closedBall R (2 * r₀) :=
          closedBall_subset_closedBall (by linarith) hx
        dsimp only [g_phys]
        rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hx, hJ0 _ hx2,
          Transport.reducePosition_chartPoint]
      · have hx : Transport.chartPoint S R θ ∉ closedBall R (nuclearBoxConst Λ * ρ) :=
          fun h => hθ (hiff.mpr h)
        dsimp only [g_phys]
        rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hx]
    simp_rw [hpt]
    change (∫⁻ θ, g_phys (chartLift S (Transport.centredChart S R) θ) ∂cellMeasure S) = _
    rw [← lintegral_map' (by rwa [hchart.map_eq]) hchart.aemeasurable, hchart.map_eq,
      lintegral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall]
    have hinter : closedBall R (nuclearBoxConst Λ * ρ) ∩
        hardyChartRegion S (Transport.centredChart S R) =
        closedBall R (nuclearBoxConst Λ * ρ) :=
      inter_eq_left.mpr ((closedBall_subset_closedBall (by linarith)).trans
        (Transport.closedBall_subset_chartRegion hfit_r₀ R))
    rw [hinter]
  have hJ0_int_in : IntegrableOn (fun x => ‖J [] x‖ ^ 2)
      (closedBall R (nuclearBoxConst Λ * ρ)) volume :=
    ((hJ.memLp [] (by simp)).mono_measure
      (Measure.restrict_mono ((closedBall_subset_closedBall (by linarith)).trans hBO)
        le_rfl)).integrable_norm_pow (by norm_num)
  have hlin_le : ENNReal.ofReal (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S) ≤
      ENNReal.ofReal (∫ x in closedBall R (nuclearBoxConst Λ * ρ), ‖J [] x‖ ^ 2) := by
    have hlhs_eq : ENNReal.ofReal (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S) =
        ∫⁻ θ, ‖f_lost θ‖ₑ ^ 2 ∂cellMeasure S := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_lost_int (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun θ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hrhs_eq : ENNReal.ofReal (∫ x in closedBall R (nuclearBoxConst Λ * ρ), ‖J [] x‖ ^ 2) =
        ∫⁻ x in closedBall R (nuclearBoxConst Λ * ρ), ‖J [] x‖ₑ ^ 2 ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hJ0_int_in (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hlhs_eq, hrhs_eq, ← hpull]
    have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    exact lintegral_nuclearCutoff_loss_le_restCount_ball S hn hr₀ R (div_pos hρ0 hl0)
      (fun _ hdist => mem_radialCoreBall_of_dist_lt_supercell Λ hl R hρ0 le_rfl hdist) v hsym
  have hreal_le : (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S) ≤
      ∫ x in closedBall R (nuclearBoxConst Λ * ρ), ‖J [] x‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hlin_le
  calc
    (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S)
      ≤ ∫ x in closedBall R (nuclearBoxConst Λ * ρ), ‖J [] x‖ ^ 2 := hreal_le
    _ ≤ C_bump *
          (∑ k ∈ Finset.range 2, ∑ w : Fin k → Fin 3,
            ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) *
          (nuclearBoxConst Λ * ρ) ^ 2 :=
        hhardy_ball R hO hBO hJ (by positivity) hr_ρ_le
    _ ≤ C_bump * K * (nuclearBoxConst Λ * ρ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE hC_bump0) (sq_nonneg _)
    _ = C_hardy * K * ρ ^ 2 := by
        dsimp only [C_hardy]
        ring

/-! ## Fourier coefficients of the localized selection -/

theorem memLp_nuclearChartCutoff_holdOneMoreL2_μcell (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (v : ColumnSpace S n) :
    MemLp (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ) 2 μcell := by
  have hsel := memLp_holdOneMoreL2 S hn v
  have hcut_cell : MemLp
      (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ) 2
      (cellMeasure S) := by
    refine hsel.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_nuclearChartCutoff S hr₀ R)).aestronglyMeasurable).smul
        hsel.aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_nuclearChartCutoff_le_one S hr₀ R θ)
  have hvol_ne : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  have hasm_μ : AEStronglyMeasurable
      (fun θ => (nuclearChartCutoff S hr₀ R θ : ℂ) • holdOneMoreL2 S hn v θ) μcell :=
    hcut_cell.aestronglyMeasurable.mono_ac
      (Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal S.vol⁻¹) (by
        rw [cellMeasure, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr (vol_pos S).le),
          inv_mul_cancel₀ (vol_pos S).ne', ENNReal.ofReal_one, one_smul]))
  rw [memLp_two_iff_lintegral hasm_μ]
  have hfin := (memLp_two_iff_lintegral hcut_cell.aestronglyMeasurable).mp hcut_cell
  rw [cellMeasure, lintegral_smul_measure] at hfin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, smul_eq_mul, ENNReal.mul_top hvol_ne] at hfin
  exact lt_irrefl _ hfin

theorem mFourierCoeff_comp_clm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) {f : Cell → H₁} (hf : Integrable f μcell) (k : Modes) :
    UnitAddTorus.mFourierCoeff (fun θ => T (f θ)) k = T (UnitAddTorus.mFourierCoeff f k) := by
  have hfk : Integrable (fun θ => UnitAddTorus.mFourier (-k) θ • f θ) μcell := by
    refine hf.mono (((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable).smul
      hf.aestronglyMeasurable) (ae_of_all _ fun θ => ?_)
    rw [norm_smul, norm_mFourier_apply, one_mul]
  change (∫ θ, UnitAddTorus.mFourier (-k) θ • T (f θ) ∂μcell) =
    T (∫ θ, UnitAddTorus.mFourier (-k) θ • f θ ∂μcell)
  simp_rw [← T.map_smul]
  exact T.integral_comp_comm hfk

end ThermalCrystals.Ground
