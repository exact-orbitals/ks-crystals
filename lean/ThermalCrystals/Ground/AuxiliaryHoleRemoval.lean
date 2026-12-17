import ThermalCrystals.Ground.AuxiliaryHoleRemovalStatements
import ThermalCrystals.Ground.OneHoleGlueAdapter

/-!
# Auxiliary-hole removal with hole-tail modulus: proofs

Proofs of the removal statements declared in
`AuxiliaryHoleRemovalStatements.lean`.

-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal ContDiff BigOperators

namespace ThermalCrystals.Ground

open PhysicalBoundary

local notation "Modes" => Fin 3 → ℤ

/-! ## 1. Supercell torus-to-chart geometry and `ColumnSpace'` separability -/

/-- Separability of `ColumnSpace' S m`, enabling `ColumnHardy.hardy_hilbert_integral`. -/
instance columnSpace'_separableSpace (S : Lattice) (m : ℕ) :
    TopologicalSpace.SeparableSpace (ColumnSpace' S m) := by
  have : MeasurableSpace.CountablyGenerated (ColumnIndex' m) := inferInstance
  have : SFinite (columnMeasure' S m) := inferInstance
  have : IsSeparable (columnMeasure' S m) := inferInstance
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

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
the torus distance from `Transport.cellPoint S c`. -/
theorem norm_chartPoint_sub_le_dist (S : Lattice) (c : Phys) (θ : Cell) :
    ‖Transport.chartPoint S c θ - c‖ ≤ ‖fromCoordCLM S‖ * dist (Transport.cellPoint S c) θ := by
  let u : Fin 3 → ℝ := toCoord S (Transport.chartPoint S c θ - c)
  have hu_eq : fromCoordCLM S u = Transport.chartPoint S c θ - c := by
    rw [fromCoordCLM_apply]
    exact fromCoord_toCoord S _
  have hu_norm : ‖u‖ ≤ dist (Transport.cellPoint S c) θ := by
    refine (pi_norm_le_iff_of_nonneg dist_nonneg).mpr fun d => ?_
    have hmem := (Transport.mem_chartRegion_iff S c (Transport.chartPoint S c θ)).mp
      (Transport.chartPoint_mem_chartRegion S c θ) d
    have hhalf : |u d| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [hmem.1], hmem.2⟩
    have hcoe : (u d : UnitAddCircle) = θ d - Transport.cellPoint S c d := by
      have hsub : u = toCoord S (Transport.chartPoint S c θ) - toCoord S c := by
        unfold u toCoord
        exact Matrix.mulVec_sub _ _ _
      have hcp := Transport.cellPoint_chartPoint S c θ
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
      _ = dist (Transport.cellPoint S c d) (θ d) := by
        rw [hcoe, dist_comm, dist_eq_norm]
      _ ≤ dist (Transport.cellPoint S c) θ := dist_le_pi_dist _ _ d
  rw [← hu_eq]
  exact (fromCoordCLM S).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _))

/-- Strictly positive lattice constant `4 * ‖fromCoordCLM Λ‖ + 1` converting a supercell torus
`4 * (ρ / l)`-box into a physical `radialCoreBall` of radius `s3aBoxConst Λ * ρ`. -/
def s3aBoxConst (Λ : Lattice) : ℝ :=
  4 * ‖fromCoordCLM Λ‖ + 1

theorem s3aBoxConst_pos (Λ : Lattice) : 0 < s3aBoxConst Λ := by
  unfold s3aBoxConst
  positivity

/-- On `S = Λ.supercell l hl`, any torus point within distance `4 * (ρ / l)` of `cellPoint S c`
lies in `radialCoreBall S c r` whenever `0 < ρ` and `s3aBoxConst Λ * ρ ≤ r`. -/
theorem mem_radialCoreBall_of_dist_lt_supercell (Λ : Lattice) {l : ℕ} (hl : 1 ≤ l)
    (c : Phys) {ρ r : ℝ} (hρ : 0 < ρ) (hr : s3aBoxConst Λ * ρ ≤ r) {θ : Cell}
    (hdist : dist (Transport.cellPoint (Λ.supercell l hl) c) θ < 4 * (ρ / (l : ℝ))) :
    θ ∈ radialCoreBall (Λ.supercell l hl) c r := by
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hchart_le : ‖Transport.chartPoint S c θ - c‖ ≤ r := by
    calc
      ‖Transport.chartPoint S c θ - c‖
        ≤ ‖fromCoordCLM S‖ * dist (Transport.cellPoint S c) θ :=
          norm_chartPoint_sub_le_dist S c θ
      _ ≤ ((l : ℝ) * ‖fromCoordCLM Λ‖) * (4 * (ρ / (l : ℝ))) := by
          rw [fromCoordCLM_supercell_norm]
          exact mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ = 4 * ‖fromCoordCLM Λ‖ * ρ := by
          field_simp [hl0.ne']
      _ ≤ s3aBoxConst Λ * ρ := by
          unfold s3aBoxConst
          nlinarith
      _ ≤ r := hr
  exact ⟨Transport.chartPoint S c θ,
    mem_closedBall_iff_norm.mpr hchart_le,
    Transport.cellPoint_chartPoint S c θ⟩

/-! ## 2. Lost `L²` Hardy bound (`auxHole_lost_l2_hardy_bound_of_order_one`) -/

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

private theorem one_sub_auxHoleSmooth_sq_le_sum_indicator (S : Lattice)
    (m : ℕ) (R : Phys) {δ r_in : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ : Cell, dist (Transport.cellPoint S R) θ < 4 * δ → θ ∈ radialCoreBall S R r_in)
    (p : ColumnIndex' m) :
    (1 - auxHoleSmooth (Transport.cellPoint S R) δ m p) ^ 2 ≤
      ∑ i : Fin m,
        (radialCoreBall S R r_in).indicator
          (fun _ => (1 : ℝ)) (p.2.2.2 i).1 := by
  have h0 := auxHoleSmooth_nonneg (Transport.cellPoint S R) δ m p
  have h1 := auxHoleSmooth_le_one (Transport.cellPoint S R) δ m p
  have hsq : (1 - auxHoleSmooth (Transport.cellPoint S R) δ m p) ^ 2 ≤
      1 - auxHoleSmooth (Transport.cellPoint S R) δ m p := by
    nlinarith
  refine hsq.trans ((one_sub_prod_le_sum_one_sub Finset.univ
    (fun i : Fin m => holeFactor (Transport.cellPoint S R) δ (p.2.2.2 i).1)
    (fun i _ => (holeFactor_mem _ _ _).1)
    (fun i _ => (holeFactor_mem _ _ _).2)).trans ?_)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hmem : (p.2.2.2 i).1 ∈ radialCoreBall S R r_in
  · rw [Set.indicator_of_mem hmem]
    linarith [(holeFactor_mem (Transport.cellPoint S R) δ (p.2.2.2 i).1).1]
  · rw [Set.indicator_of_notMem hmem]
    have hdist : 4 * δ ≤ dist (Transport.cellPoint S R) (p.2.2.2 i).1 := by
      by_contra hlt
      exact hmem (hbox _ (not_le.mp hlt))
    rw [holeFactor_eq_one hδ hdist, sub_self]

theorem lintegral_eNorm_sq_singleSelectionFun (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (v : ColumnSpace S n) :
    ∫⁻ qp, ‖Function.uncurry (singleSelectionFun S hn v) qp‖ₑ ^ 2
        ∂((cellMeasure S).prod (columnMeasure' S m)) =
      (n : ℝ≥0∞) * ‖v‖ₑ ^ 2 := by
  have hmeas : StronglyMeasurable (Function.uncurry (singleSelectionFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_singleSelectionMap hn))
  rw [MeasureTheory.lintegral_prod _ (hmeas.measurable.eNorm.pow_const 2).aemeasurable]
  dsimp only [Function.uncurry]
  have hsq : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  have hpoint : ∀ θ : Cell,
      (∫⁻ p, ‖singleSelectionFun S hn v θ p‖ₑ ^ 2 ∂columnMeasure' S m) =
        (n : ℝ≥0∞) * ∫⁻ p, ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m := by
    intro θ
    calc
      (∫⁻ p, ‖singleSelectionFun S hn v θ p‖ₑ ^ 2 ∂columnMeasure' S m) =
          ∫⁻ p, (n : ℝ≥0∞) * ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m := by
        refine lintegral_congr fun p => ?_
        rw [singleSelectionFun, eNorm_mul, mul_pow, hsq]
      _ = (n : ℝ≥0∞) * ∫⁻ p, ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m :=
        lintegral_const_mul _
          (((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).comp
            ((measurable_singleSelectionMap hn).comp measurable_prodMk_left))
  have hm_inner : Measurable fun θ : Cell =>
      ∫⁻ p, ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2 ∂columnMeasure' S m :=
    Measurable.lintegral_prod_right'
      (f := fun qp : Cell × ColumnIndex' m => ‖v (singleSelectionMap hn qp)‖ₑ ^ 2)
      (((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).comp
        (measurable_singleSelectionMap hn))
  have hv_sq : ∫⁻ q, ‖v q‖ₑ ^ 2 ∂columnMeasure S n = ‖v‖ₑ ^ 2 := by
    have hfin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
    have h := norm_sq_toLp (Lp.memLp v)
    rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable v)] at h
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal hfin.ne]
  rw [lintegral_congr hpoint, lintegral_const_mul _ hm_inner,
    lintegral_singleSelectionMap S hn ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2),
    hv_sq]

/-- `singleSelection S hn v` is square-integrable on `cellMeasure S`. -/
theorem memLp_singleSelection (S : Lattice) {n m : ℕ} (hn : n = m + 1) (v : ColumnSpace S n) :
    MemLp (singleSelection S hn v) 2 (cellMeasure S) := by
  have hmeas : StronglyMeasurable (Function.uncurry (singleSelectionFun S hn v)) :=
    stronglyMeasurable_const.mul
      ((Lp.stronglyMeasurable v).comp_measurable (measurable_singleSelectionMap hn))
  refine memLp_curryL2 hmeas ?_
  rw [lintegral_eNorm_sq_singleSelectionFun S hn v]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n)
    (ENNReal.pow_lt_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_lt_top))

private theorem eNorm_sq_Lp_col' (S : Lattice) (m : ℕ) (g : ColumnSpace' S m) :
    ‖g‖ₑ ^ 2 = ∫⁻ c, ‖g c‖ₑ ^ 2 ∂columnMeasure' S m := by
  have hfin := (memLp_two_iff_lintegral (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have h := norm_sq_toLp (Lp.memLp g)
  rw [Lp.toLp_coeFn, integral_norm_sq_eq_lintegral (Lp.aestronglyMeasurable g)] at h
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h, ENNReal.ofReal_toReal hfin.ne]

private theorem eNorm_real_sq (w : ℝ) : ‖(w : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (w ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private def auxSwapTerm (S : Lattice) {n : ℕ} (B_a B_b : Set Cell)
    (j_a j_b : Fin n) (v : ColumnSpace S n) (q : ColumnIndex n) : ℝ≥0∞ :=
  B_a.indicator (fun _ => (1 : ℝ≥0∞)) (q.2.2 j_a).1 *
    B_b.indicator (fun _ => (1 : ℝ≥0∞)) (q.2.2 j_b).1 *
    ((n : ℝ≥0∞) * ‖v q‖ₑ ^ 2)

private theorem measurable_auxSwapTerm (S : Lattice) {n : ℕ} {B_a B_b : Set Cell}
    (hB_a : MeasurableSet B_a) (hB_b : MeasurableSet B_b)
    (j_a j_b : Fin n) (v : ColumnSpace S n) :
    Measurable (auxSwapTerm S B_a B_b j_a j_b v) := by
  have hpos : ∀ j : Fin n, Measurable (fun q : ColumnIndex n => (q.2.2 j).1) :=
    fun j => measurable_fst.comp ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hfv : Measurable (fun q : ColumnIndex n => (n : ℝ≥0∞) * ‖v q‖ₑ ^ 2) :=
    ((Lp.stronglyMeasurable v).measurable.eNorm.pow_const 2).const_mul _
  exact (((measurable_const.indicator hB_a).comp (hpos j_a)).mul
    ((measurable_const.indicator hB_b).comp (hpos j_b))).mul hfv

private theorem lintegral_auxSwapTerm_swap (S : Lattice) {n : ℕ} {B_a B_b : Set Cell}
    (hB_a : MeasurableSet B_a) (hB_b : MeasurableSet B_b)
    (j_a j_b : Fin n) (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖) :
    ∫⁻ q, auxSwapTerm S B_a B_b j_a j_b v q ∂columnMeasure S n =
      ∫⁻ q, auxSwapTerm S B_b B_a j_a j_b v q ∂columnMeasure S n := by
  let π := Equiv.swap j_a j_b
  rw [← (measurePreserving_spectatorPermIndex S π).lintegral_comp
    (measurable_auxSwapTerm S hB_a hB_b j_a j_b v)]
  refine lintegral_congr_ae ?_
  filter_upwards [hsym π] with q hq
  dsimp only [Function.comp_apply, auxSwapTerm, spectatorPermIndex]
  have hfv_eq : ‖v (q.1, q.2.1, q.2.2 ∘ π)‖ₑ = ‖v q‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal hq
  have h1 : π j_a = j_b := Equiv.swap_apply_left j_a j_b
  have h2 : π j_b = j_a := Equiv.swap_apply_right j_a j_b
  rw [hfv_eq, h1, h2, mul_comm (B_a.indicator _ _) (B_b.indicator _ _)]

private theorem auxHole_lost_pointwise_le_G1 (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) {δ r_in : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ : Cell, dist (Transport.cellPoint S R) θ < 4 * δ → θ ∈ radialCoreBall S R r_in)
    (v : ColumnSpace S n) (θ : Cell) :
    ‖(s3aNuclearCutoff S hr₀ R θ : ℂ) •
        (singleSelection S hn v θ -
          auxHoleMask S m (Transport.cellPoint S R) δ
            (singleSelection S hn v θ))‖ₑ ^ 2 ≤
      ∫⁻ p, ∑ i : Fin m,
        auxSwapTerm S (radialCoreBall S R (2 * r₀)) (radialCoreBall S R r_in)
          (tagSlot hn) (Fin.cast hn.symm i.succ) v (singleSelectionMap hn (θ, p))
        ∂columnMeasure' S m := by
  by_cases hθ_out : θ ∈ radialCoreBall S R (2 * r₀)
  · by_cases hm : MemLp (singleSelectionFun S hn v θ) 2 (columnMeasure' S m)
    · rw [eNorm_smul, mul_pow, eNorm_sq_Lp_col']
      have hcut_le : ‖(s3aNuclearCutoff S hr₀ R θ : ℂ)‖ₑ ^ 2 ≤ 1 := by
        rw [eNorm_real_sq]
        refine ENNReal.ofReal_le_one.mpr ?_
        have h0 := s3aNuclearCutoff_nonneg S hr₀ R θ
        have h1 := s3aNuclearCutoff_le_one S hr₀ R θ
        nlinarith
      have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
        rw [eNorm_real_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      refine (mul_le_mul' hcut_le le_rfl).trans ((one_mul _).le.trans (lintegral_mono_ae ?_))
      let Vθ := singleSelection S hn v θ
      filter_upwards [Lp.coeFn_sub Vθ (auxHoleMask S m (Transport.cellPoint S R) δ Vθ),
        auxHoleMask_coe S m (Transport.cellPoint S R) δ Vθ,
        coeFn_curryL2 hm] with p hsub haux hsel
      have hsel' : Vθ p = singleSelectionFun S hn v θ p := hsel
      have hval : (Vθ - auxHoleMask S m (Transport.cellPoint S R) δ Vθ) p =
          ((1 - auxHoleSmooth (Transport.cellPoint S R) δ m p : ℝ) : ℂ) *
            singleSelectionFun S hn v θ p := by
        rw [hsub, Pi.sub_apply, haux, hsel']
        push_cast
        ring
      rw [hval, eNorm_mul, mul_pow, eNorm_real_sq, singleSelectionFun, eNorm_mul, mul_pow, hsq_n]
      have hind_sum : ENNReal.ofReal ((1 - auxHoleSmooth (Transport.cellPoint S R) δ m p) ^ 2) ≤
          ∑ i : Fin m,
            (radialCoreBall S R r_in).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1 := by
        calc
          ENNReal.ofReal ((1 - auxHoleSmooth (Transport.cellPoint S R) δ m p) ^ 2)
            ≤ ENNReal.ofReal
                (∑ i : Fin m,
                  (radialCoreBall S R r_in).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) :=
              ENNReal.ofReal_le_ofReal
                (one_sub_auxHoleSmooth_sq_le_sum_indicator S m R hδ hbox p)
          _ = ∑ i : Fin m,
                ENNReal.ofReal
                  ((radialCoreBall S R r_in).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) :=
              ENNReal.ofReal_sum_of_nonneg fun i _ =>
                Set.indicator_nonneg (fun _ _ => zero_le_one) _
          _ = ∑ i : Fin m,
                (radialCoreBall S R r_in).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hpi : (p.2.2.2 i).1 ∈ radialCoreBall S R r_in
              · rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi, ENNReal.ofReal_one]
              · rw [Set.indicator_of_notMem hpi, Set.indicator_of_notMem hpi, ENNReal.ofReal_zero]
      calc
        ENNReal.ofReal ((1 - auxHoleSmooth (Transport.cellPoint S R) δ m p) ^ 2) *
            ((n : ℝ≥0∞) * ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2)
          ≤ (∑ i : Fin m,
              (radialCoreBall S R r_in).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) *
              ((n : ℝ≥0∞) * ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2) :=
            mul_le_mul' hind_sum le_rfl
        _ = ∑ i : Fin m,
              auxSwapTerm S (radialCoreBall S R (2 * r₀)) (radialCoreBall S R r_in)
                (tagSlot hn) (Fin.cast hn.symm i.succ) v (singleSelectionMap hn (θ, p)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hj₀ : ((singleSelectionMap hn (θ, p)).2.2 (tagSlot hn)).1 = θ := by
              change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (tagSlot hn)).1 = θ
              rw [tagJoin_tagSlot]
            have hji : ((singleSelectionMap hn (θ, p)).2.2 (Fin.cast hn.symm i.succ)).1 =
                (p.2.2.2 i).1 := by
              change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (Fin.cast hn.symm i.succ)).1 =
                (p.2.2.2 i).1
              rw [tagJoin_apply]
              simp
            dsimp only [auxSwapTerm]
            rw [hj₀, hji, Set.indicator_of_mem hθ_out, one_mul]
    · have h0 : singleSelection S hn v θ = 0 := curryL2_of_not_memLp hm
      rw [h0, map_zero, sub_zero, smul_zero, eNorm_zero, zero_pow two_ne_zero]
      exact zero_le
  · rw [s3aNuclearCutoff_eq_zero_of_notMem S hr₀ R hθ_out, Complex.ofReal_zero, zero_smul,
      eNorm_zero, zero_pow two_ne_zero]
    exact zero_le

private theorem restCount_G2_ae_le (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (r₀ r_in : ℝ) (R : Phys) (v : ColumnSpace S n) :
    ∀ᵐ θ ∂cellMeasure S,
      (∫⁻ p, ∑ i : Fin m,
        auxSwapTerm S (radialCoreBall S R r_in) (radialCoreBall S R (2 * r₀))
          (tagSlot hn) (Fin.cast hn.symm i.succ) v (singleSelectionMap hn (θ, p))
        ∂columnMeasure' S m) ≤
        (radialCoreBall S R r_in).indicator
          (fun y => ‖nuclearRestCountMul S m R (2 * r₀) (singleSelection S hn v y)‖ₑ ^ 2) θ := by
  have hsq_n : ‖((Real.sqrt n : ℝ) : ℂ)‖ₑ ^ 2 = (n : ℝ≥0∞) := by
    rw [eNorm_real_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  filter_upwards [ae_memLp_singleSelectionFun S hn v] with θ hm
  by_cases hθ_in : θ ∈ radialCoreBall S R r_in
  · rw [Set.indicator_of_mem hθ_in, eNorm_sq_Lp_col']
    refine lintegral_mono_ae ?_
    filter_upwards [nuclearRestCountMul_coe S m R (2 * r₀) (singleSelection S hn v θ),
      coeFn_curryL2 hm] with p hmul hsel
    have hsel' : (singleSelection S hn v θ) p = singleSelectionFun S hn v θ p := hsel
    rw [hmul, hsel', eNorm_mul, mul_pow, eNorm_real_sq, singleSelectionFun, eNorm_mul, mul_pow,
      hsq_n]
    have hsym_sq : (nuclearRestCountSymbol S m R (2 * r₀) p) ^ 2 =
        1 + ∑ i : Fin m,
          (radialCoreBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1 := by
      unfold nuclearRestCountSymbol
      exact Real.sq_sqrt (add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    have hsum_le : (∑ i : Fin m,
        (radialCoreBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) ≤
        ENNReal.ofReal ((nuclearRestCountSymbol S m R (2 * r₀) p) ^ 2) := by
      rw [hsym_sq, ENNReal.ofReal_add zero_le_one
        (Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _),
        ENNReal.ofReal_sum_of_nonneg fun i _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) _]
      have heq : (∑ i : Fin m,
          (radialCoreBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) =
          ∑ i : Fin m,
            ENNReal.ofReal
              ((radialCoreBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ)) (p.2.2.2 i).1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hpi : (p.2.2.2 i).1 ∈ radialCoreBall S R (2 * r₀)
        · rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi, ENNReal.ofReal_one]
        · rw [Set.indicator_of_notMem hpi, Set.indicator_of_notMem hpi, ENNReal.ofReal_zero]
      rw [heq]
      exact le_add_self
    have hG₂_eq : (∑ i : Fin m,
        auxSwapTerm S (radialCoreBall S R r_in) (radialCoreBall S R (2 * r₀))
          (tagSlot hn) (Fin.cast hn.symm i.succ) v (singleSelectionMap hn (θ, p))) =
        (∑ i : Fin m,
          (radialCoreBall S R (2 * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) (p.2.2.2 i).1) *
          ((n : ℝ≥0∞) * ‖v (singleSelectionMap hn (θ, p))‖ₑ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hj₀ : ((singleSelectionMap hn (θ, p)).2.2 (tagSlot hn)).1 = θ := by
        change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (tagSlot hn)).1 = θ
        rw [tagJoin_tagSlot]
      have hji : ((singleSelectionMap hn (θ, p)).2.2 (Fin.cast hn.symm i.succ)).1 =
          (p.2.2.2 i).1 := by
        change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (Fin.cast hn.symm i.succ)).1 =
          (p.2.2.2 i).1
        rw [tagJoin_apply]
        simp
      dsimp only [auxSwapTerm]
      rw [hj₀, hji, Set.indicator_of_mem hθ_in, one_mul]
    rw [hG₂_eq]
    exact mul_le_mul' hsum_le le_rfl
  · rw [Set.indicator_of_notMem hθ_in]
    have hzero : ∀ p : ColumnIndex' m,
        (∑ i : Fin m,
          auxSwapTerm S (radialCoreBall S R r_in) (radialCoreBall S R (2 * r₀))
            (tagSlot hn) (Fin.cast hn.symm i.succ) v (singleSelectionMap hn (θ, p))) = 0 := by
      intro p
      refine Finset.sum_eq_zero fun i _ => ?_
      have hj₀ : ((singleSelectionMap hn (θ, p)).2.2 (tagSlot hn)).1 = θ := by
        change (tagJoin hn ((θ, p.2.2.1), p.2.2.2) (tagSlot hn)).1 = θ
        rw [tagJoin_tagSlot]
      dsimp only [auxSwapTerm]
      rw [hj₀, Set.indicator_of_notMem hθ_in, zero_mul, zero_mul]
    simp_rw [hzero]
    rw [lintegral_zero]

private theorem lintegral_sum_singleSelectionMap (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    (F : Fin m → ColumnIndex n → ℝ≥0∞) (hF : ∀ i, Measurable (F i)) :
    (∫⁻ θ, ∫⁻ p, ∑ i : Fin m, F i (singleSelectionMap hn (θ, p))
        ∂columnMeasure' S m ∂cellMeasure S) =
      ∑ i : Fin m, ∫⁻ q, F i q ∂columnMeasure S n := by
  have hsum : Measurable (fun q : ColumnIndex n => ∑ i : Fin m, F i q) :=
    Finset.univ.measurable_sum fun i _ => hF i
  exact (lintegral_singleSelectionMap S hn hsum).trans (lintegral_finsetSum _ fun i _ => hF i)

/-- **Spectator-swap count absorption:** under spectator norm-symmetry of `v`,
the `L²(cellMeasure S)` loss of `auxHoleMask` on `s3aNuclearCutoff • singleSelection S hn v` is
bounded by the `L²` mass of `nuclearRestCountMul S m R (2 * r₀) (singleSelection S hn v θ)` on
`radialCoreBall S R r_in`. -/
private theorem lintegral_auxHole_lost_le_restCount_ball (S : Lattice)
    {n m : ℕ} (hn : n = m + 1) {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) {δ r_in : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ : Cell, dist (Transport.cellPoint S R) θ < 4 * δ → θ ∈ radialCoreBall S R r_in)
    (v : ColumnSpace S n)
    (hsym : ∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure S n,
      ‖v (spectatorPermIndex π p)‖ = ‖v p‖) :
    ∫⁻ θ, ‖(s3aNuclearCutoff S hr₀ R θ : ℂ) •
        (singleSelection S hn v θ -
          auxHoleMask S m (Transport.cellPoint S R) δ
            (singleSelection S hn v θ))‖ₑ ^ 2 ∂cellMeasure S ≤
      ∫⁻ θ in radialCoreBall S R r_in,
        ‖nuclearRestCountMul S m R (2 * r₀) (singleSelection S hn v θ)‖ₑ ^ 2 ∂cellMeasure S := by
  have hB_out : MeasurableSet (radialCoreBall S R (2 * r₀)) :=
    measurableSet_radialCoreBall S R (2 * r₀)
  have hB_in : MeasurableSet (radialCoreBall S R r_in) :=
    measurableSet_radialCoreBall S R r_in
  have h1 : (∫⁻ θ, ‖(s3aNuclearCutoff S hr₀ R θ : ℂ) •
        (singleSelection S hn v θ -
          auxHoleMask S m (Transport.cellPoint S R) δ (singleSelection S hn v θ))‖ₑ ^ 2
        ∂cellMeasure S) ≤
      ∑ i : Fin m, ∫⁻ q,
        auxSwapTerm S (radialCoreBall S R (2 * r₀)) (radialCoreBall S R r_in)
          (tagSlot hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n :=
    (lintegral_mono (auxHole_lost_pointwise_le_G1 S hn hr₀ R hδ hbox v)).trans_eq
      (lintegral_sum_singleSelectionMap S hn _ fun _ =>
        measurable_auxSwapTerm S hB_out hB_in _ _ v)
  have h2 : (∑ i : Fin m, ∫⁻ q,
        auxSwapTerm S (radialCoreBall S R (2 * r₀)) (radialCoreBall S R r_in)
          (tagSlot hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n) =
      ∑ i : Fin m, ∫⁻ q,
        auxSwapTerm S (radialCoreBall S R r_in) (radialCoreBall S R (2 * r₀))
          (tagSlot hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n :=
    Finset.sum_congr rfl fun _ _ => lintegral_auxSwapTerm_swap S hB_out hB_in _ _ v hsym
  have h3 : (∑ i : Fin m, ∫⁻ q,
        auxSwapTerm S (radialCoreBall S R r_in) (radialCoreBall S R (2 * r₀))
          (tagSlot hn) (Fin.cast hn.symm i.succ) v q ∂columnMeasure S n) ≤
      ∫⁻ θ in radialCoreBall S R r_in,
        ‖nuclearRestCountMul S m R (2 * r₀) (singleSelection S hn v θ)‖ₑ ^ 2 ∂cellMeasure S :=
    ((lintegral_sum_singleSelectionMap S hn _ fun _ =>
      measurable_auxSwapTerm S hB_in hB_out _ _ v).symm.trans_le
        (lintegral_mono_ae (restCount_G2_ae_le S hn r₀ r_in R v))).trans_eq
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

/-- **Cutoff Hilbert Hardy ball bound (`t = 1`):** for any order-`1` local Sobolev jet `J` on
`O ⊇ closedBall R (2 * r₀)` and any `0 ≤ r ≤ 3 * r₀ / 2`, `∫_{closedBall R r} ‖J [] x‖² ≤
C_bump * E_jet * r²`, with `C_bump ≥ 0` chosen from `r₀` alone. -/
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
  let b := s3aChartBump hr₀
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

/-- **Order-`1` count-weighted Hardy `L²` bound:** requires only `t = 1` of
`OneHoleNuclearSliceJetBound`. -/
theorem auxHole_lost_l2_hardy_bound_of_order_one (Λ : Lattice) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ₀ C_hardy : ℝ, 0 < ρ₀ ∧ 0 ≤ C_hardy ∧
      ∀ {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1) (R : Phys) {K : ℝ}
        (v : ColumnSpace (Λ.supercell l hl) n),
        Transport.ChartFits (Λ.supercell l hl) (2 * r₀) →
        (∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) n,
          ‖v (spectatorPermIndex π p)‖ = ‖v p‖) →
        OneHoleNuclearSliceJetBound (Λ.supercell l hl) hn 1 R r₀ K v →
        ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
          ∫ θ, ‖(s3aNuclearCutoff (Λ.supercell l hl) hr₀ R θ : ℂ) •
            (singleSelection (Λ.supercell l hl) hn v θ -
              auxHoleMask (Λ.supercell l hl) m
                (Transport.cellPoint (Λ.supercell l hl) R) (ρ / (l : ℝ))
                (singleSelection (Λ.supercell l hl) hn v θ))‖ ^ 2
            ∂cellMeasure (Λ.supercell l hl) ≤
            C_hardy * K * ρ ^ 2 := by
  obtain ⟨C_bump, hC_bump0, hhardy_ball⟩ := cutoff_jet_hardy_ball_bound hr₀
  have hbox_pos := s3aBoxConst_pos Λ
  let ρ₀ : ℝ := 3 * r₀ / (2 * s3aBoxConst Λ)
  let C_hardy : ℝ := C_bump * (s3aBoxConst Λ) ^ 2
  refine ⟨ρ₀, C_hardy, by positivity, by positivity, ?_⟩
  intro l hl n m hn R K v hfit hsym hjet ρ hρ
  let S := Λ.supercell l hl
  have hρ0 : 0 < ρ := hρ.1
  have hρ_le : ρ ≤ ρ₀ := hρ.2
  have hr_ρ_le : s3aBoxConst Λ * ρ ≤ 3 * r₀ / 2 := by
    have h1 : s3aBoxConst Λ * ρ ≤ s3aBoxConst Λ * ρ₀ :=
      mul_le_mul_of_nonneg_left hρ_le hbox_pos.le
    have h2 : s3aBoxConst Λ * ρ₀ = 3 * r₀ / 2 := by
      dsimp only [ρ₀]
      field_simp [hbox_pos.ne']
    linarith
  obtain ⟨O, J, hO, hBO, hJ, hJ0, hE⟩ := hjet
  let f_lost : Cell → ColumnSpace' S m := fun θ =>
    (s3aNuclearCutoff S hr₀ R θ : ℂ) •
      (singleSelection S hn v θ -
        auxHoleMask S m (Transport.cellPoint S R) (ρ / (l : ℝ)) (singleSelection S hn v θ))
  have hf_lost_mem : MemLp f_lost 2 (cellMeasure S) := by
    have hsel_mem := memLp_singleSelection S hn v
    let Lop := ContinuousLinearMap.id ℂ (ColumnSpace' S m) -
      auxHoleMask S m (Transport.cellPoint S R) (ρ / (l : ℝ))
    have hLop_mem : MemLp (fun θ => Lop (singleSelection S hn v θ)) 2 (cellMeasure S) :=
      Lop.comp_memLp' hsel_mem
    refine hLop_mem.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_s3aNuclearCutoff S hr₀ R)).aestronglyMeasurable).smul
        hLop_mem.aestronglyMeasurable) ?_
    filter_upwards with θ
    dsimp only [f_lost, Lop]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, sub_apply,
      ContinuousLinearMap.id_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_s3aNuclearCutoff_le_one S hr₀ R θ)
  have hf_lost_int : Integrable (fun θ => ‖f_lost θ‖ ^ 2) (cellMeasure S) :=
    hf_lost_mem.integrable_norm_pow (by norm_num)
  have hchart := measurePreserving_hardyChartPosition S (Transport.centredChart S R)
  have hfit_r₀ : Transport.ChartFits S r₀ := Transport.chartFits_mono hfit (by linarith)
  have hpull : (∫⁻ θ in radialCoreBall S R (s3aBoxConst Λ * ρ),
      ‖nuclearRestCountMul S m R (2 * r₀) (singleSelection S hn v θ)‖ₑ ^ 2 ∂cellMeasure S) =
      ∫⁻ x in closedBall R (s3aBoxConst Λ * ρ), ‖J [] x‖ₑ ^ 2 ∂(volume : Measure Phys) := by
    have hB_in : MeasurableSet (radialCoreBall S R (s3aBoxConst Λ * ρ)) :=
      measurableSet_radialCoreBall S R _
    rw [← lintegral_indicator hB_in]
    let g_phys : Phys → ℝ≥0∞ :=
      (closedBall R (s3aBoxConst Λ * ρ)).indicator (fun x => ‖J [] x‖ₑ ^ 2)
    have hg_ae : AEMeasurable g_phys
        ((volume : Measure Phys).restrict (hardyChartRegion S (Transport.centredChart S R))) := by
      have hJm : AEStronglyMeasurable (J []) (volume.restrict (closedBall R (s3aBoxConst Λ * ρ))) :=
        ((hJ.memLp [] (by simp)).mono_measure
          (Measure.restrict_mono
            ((closedBall_subset_closedBall (by linarith)).trans hBO)
            le_rfl)).aestronglyMeasurable
      exact (((aemeasurable_indicator_iff measurableSet_closedBall).mpr
        (hJm.eNorm.pow_const 2)).restrict)
    have hpt : ∀ θ : Cell,
        (radialCoreBall S R (s3aBoxConst Λ * ρ)).indicator
          (fun y => ‖nuclearRestCountMul S m R (2 * r₀) (singleSelection S hn v y)‖ₑ ^ 2) θ =
          g_phys (Transport.chartPoint S R θ) := by
      intro θ
      have hiff : θ ∈ radialCoreBall S R (s3aBoxConst Λ * ρ) ↔
          Transport.chartPoint S R θ ∈ closedBall R (s3aBoxConst Λ * ρ) := by
        rw [Transport.mem_radialCoreBall_iff_chartPoint hfit (by linarith) R θ,
          mem_closedBall_iff_norm]
      by_cases hθ : θ ∈ radialCoreBall S R (s3aBoxConst Λ * ρ)
      · have hx := hiff.mp hθ
        have hx2 : Transport.chartPoint S R θ ∈ closedBall R (2 * r₀) :=
          closedBall_subset_closedBall (by linarith) hx
        dsimp only [g_phys]
        rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hx, hJ0 _ hx2,
          Transport.cellPoint_chartPoint]
      · have hx : Transport.chartPoint S R θ ∉ closedBall R (s3aBoxConst Λ * ρ) :=
          fun h => hθ (hiff.mpr h)
        dsimp only [g_phys]
        rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hx]
    simp_rw [hpt]
    change (∫⁻ θ, g_phys (hardyChartPosition S (Transport.centredChart S R) θ) ∂cellMeasure S) = _
    rw [← lintegral_map' (by rwa [hchart.map_eq]) hchart.aemeasurable, hchart.map_eq,
      lintegral_indicator measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall]
    have hinter : closedBall R (s3aBoxConst Λ * ρ) ∩
        hardyChartRegion S (Transport.centredChart S R) =
        closedBall R (s3aBoxConst Λ * ρ) :=
      inter_eq_left.mpr ((closedBall_subset_closedBall (by linarith)).trans
        (Transport.closedBall_subset_chartRegion hfit_r₀ R))
    rw [hinter]
  have hJ0_int_in : IntegrableOn (fun x => ‖J [] x‖ ^ 2)
      (closedBall R (s3aBoxConst Λ * ρ)) volume :=
    ((hJ.memLp [] (by simp)).mono_measure
      (Measure.restrict_mono ((closedBall_subset_closedBall (by linarith)).trans hBO)
        le_rfl)).integrable_norm_pow (by norm_num)
  have hlin_le : ENNReal.ofReal (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S) ≤
      ENNReal.ofReal (∫ x in closedBall R (s3aBoxConst Λ * ρ), ‖J [] x‖ ^ 2) := by
    have hlhs_eq : ENNReal.ofReal (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S) =
        ∫⁻ θ, ‖f_lost θ‖ₑ ^ 2 ∂cellMeasure S := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_lost_int (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun θ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hrhs_eq : ENNReal.ofReal (∫ x in closedBall R (s3aBoxConst Λ * ρ), ‖J [] x‖ ^ 2) =
        ∫⁻ x in closedBall R (s3aBoxConst Λ * ρ), ‖J [] x‖ₑ ^ 2 ∂volume := by
      rw [ofReal_integral_eq_lintegral_ofReal hJ0_int_in (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [hlhs_eq, hrhs_eq, ← hpull]
    have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    exact lintegral_auxHole_lost_le_restCount_ball S hn hr₀ R (div_pos hρ0 hl0)
      (fun _ hdist => mem_radialCoreBall_of_dist_lt_supercell Λ hl R hρ0 le_rfl hdist) v hsym
  have hreal_le : (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S) ≤
      ∫ x in closedBall R (s3aBoxConst Λ * ρ), ‖J [] x‖ ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hlin_le
  calc
    (∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S)
      ≤ ∫ x in closedBall R (s3aBoxConst Λ * ρ), ‖J [] x‖ ^ 2 := hreal_le
    _ ≤ C_bump *
          (∑ k ∈ Finset.range 2, ∑ w : Fin k → Fin 3,
            ∫ y in closedBall R (2 * r₀), ‖J (List.ofFn w) y‖ ^ 2) *
          (s3aBoxConst Λ * ρ) ^ 2 :=
        hhardy_ball R hO hBO hJ (by positivity) hr_ρ_le
    _ ≤ C_bump * K * (s3aBoxConst Λ * ρ) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE hC_bump0) (sq_nonneg _)
    _ = C_hardy * K * ρ ^ 2 := by
        dsimp only [C_hardy]
        ring

/-! ## 3. Hole-tail modulus (`oneHole_removal_holeTailModulus_uniform_of_fractionalSplit`) -/

theorem memLp_s3aCutoff_singleSelection_μcell (S : Lattice) {n m : ℕ} (hn : n = m + 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (R : Phys) (v : ColumnSpace S n) :
    MemLp (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) 2 μcell := by
  have hsel := memLp_singleSelection S hn v
  have hcut_cell : MemLp
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) 2
      (cellMeasure S) := by
    refine hsel.norm.mono'
      (((Complex.continuous_ofReal.measurable.comp
        (measurable_s3aNuclearCutoff S hr₀ R)).aestronglyMeasurable).smul
        hsel.aestronglyMeasurable) ?_
    filter_upwards with θ
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_s3aNuclearCutoff_le_one S hr₀ R θ)
  have hvol_ne : ENNReal.ofReal S.vol ≠ 0 := by simpa using vol_pos S
  have hasm_μ : AEStronglyMeasurable
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ) μcell :=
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

private theorem tsum_sq_le_tsum_mul_tsum {α : Type*} {a u v : α → ℝ}
    (ha : Summable a) (hu : Summable u) (hv : Summable v)
    (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k) (hsq : ∀ k, (a k) ^ 2 ≤ u k * v k) :
    (∑' k, a k) ^ 2 ≤ (∑' k, u k) * (∑' k, v k) := by
  refine le_of_tendsto_of_tendsto' (ha.hasSum.pow 2) (Tendsto.mul hu.hasSum hv.hasSum) ?_
  intro s
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun k _ => hu0 k) (fun k _ => hv0 k) (fun k _ => hsq k)

private theorem tendsto_inv_one_add_rpow_pos {α : ℝ} (hα : 0 < α) :
    Tendsto (fun M_freq : ℕ => (1 + (M_freq : ℝ)) ^ (-α)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun M_freq : ℕ => (1 + (M_freq : ℝ))⁻¹) atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine h1.congr fun M_freq => ?_
    rw [one_div, add_comm]
  have hrpow : ContinuousAt (fun x : ℝ => x ^ α) 0 :=
    Real.continuousAt_rpow_const 0 α (Or.inr hα.le)
  have hcomp : Tendsto (fun M_freq : ℕ => ((1 + (M_freq : ℝ))⁻¹) ^ α) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
    rw [← h0]
    exact hrpow.tendsto.comp hinv
  refine hcomp.congr fun M_freq => ?_
  have hpos : 0 < 1 + (M_freq : ℝ) := by positivity
  rw [Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

/-- Uniform contact upper bound `κ(R) ≤ C_sup ^ 2 * max K 0` from
`OneHoleNuclearFractionalSplitBound` at any order `t₁ > 3 / 2`. -/
theorem oneHolePromotedContact_sup_le_of_fractionalSplit (Λ : Lattice) {t₁ : ℝ}
    (ht₁ : 3 / 2 < t₁) :
    ∃ C_sup : ℝ, 0 ≤ C_sup ∧
      ∀ {r₀ : ℝ} (hr₀ : 0 < r₀) {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1)
        (R : Phys) {K : ℝ} (v : ColumnSpace (Λ.supercell l hl) n),
        OneHoleNuclearFractionalSplitBound (Λ.supercell l hl) hn hr₀ t₁ R K v →
        oneHolePromotedContact (Λ.supercell l hl) hn hr₀ R v ≤ C_sup ^ 2 * max K 0 := by
  obtain ⟨C_sup, hC_sup0, hsup⟩ := spectatorPointValue_physical_sup Λ ht₁
  refine ⟨C_sup, hC_sup0, ?_⟩
  intro r₀ hr₀ l hl n m hn R K v hfrac
  let S := Λ.supercell l hl
  obtain ⟨⟨hsum, hsob⟩, _⟩ := hfrac
  have hK0 : 0 ≤ K := (physicalSpectatorSobolevNormSq_nonneg S t₁ _).trans hsob
  have hval_le : ‖spectatorPointValue
      (UnitAddTorus.mFourierCoeff
        (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ))
      (Transport.cellPoint S R)‖ ≤ C_sup * Real.sqrt (max K 0) := by
    refine (hsup hl _ hsum R).trans ?_
    rw [max_eq_left hK0]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsob) hC_sup0
  unfold oneHolePromotedContact spectatorPointTrace
  exact (pow_le_pow_left₀ (norm_nonneg _) hval_le 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (le_max_right K 0)])

/-- **Fractional-split supercell-uniform auxiliary-hole removal:**
holds for ANY fractional physical Fourier order `t₁ > 3 / 2` (e.g. `t₁ = 7 / 4`) paired with the
order-`1` count-weighted local jet (`OneHoleNuclearFractionalSplitBound`). -/
theorem oneHole_removal_holeTailModulus_uniform_of_fractionalSplit (Λ : Lattice) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {t₁ : ℝ} (ht₁ : 3 / 2 < t₁) {K : ℝ} (hK : 0 ≤ K) :
    ∃ (ρ₀ : ℝ) (C_low t_tail : ℕ → ℝ),
      0 < ρ₀ ∧
      (∀ M_freq, 0 ≤ C_low M_freq) ∧
      (∀ M_freq, 0 ≤ t_tail M_freq) ∧
      Tendsto t_tail atTop (𝓝 0) ∧
      Tendsto (holeTailModulus C_low t_tail) (𝓝[>] 0) (𝓝 0) ∧
      ∀ {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1) (R : Phys)
        (v : ColumnSpace (Λ.supercell l hl) n),
        Transport.ChartFits (Λ.supercell l hl) (2 * r₀) →
        (∀ π : Equiv.Perm (Fin n), ∀ᵐ p ∂columnMeasure (Λ.supercell l hl) n,
          ‖v (spectatorPermIndex π p)‖ = ‖v p‖) →
        OneHoleNuclearFractionalSplitBound (Λ.supercell l hl) hn hr₀ t₁ R K v →
        ∀ ρ ∈ Ioc (0 : ℝ) ρ₀,
          oneHolePromotedContact (Λ.supercell l hl) hn hr₀ R v ≤
            auxHoleRetainedTrace (Λ.supercell l hl) hn hr₀ R ρ l v +
              holeTailModulus C_low t_tail ρ := by
  obtain ⟨ρ₀, C_hardy, hρ₀, hC_hardy0, hhardy_lost⟩ :=
    auxHole_lost_l2_hardy_bound_of_order_one Λ hr₀
  obtain ⟨C_sup', hC_sup'0, hsup_gen⟩ := spectatorPointValue_physical_sup Λ ht₁
  let p_mid : ℝ := (t₁ + 3 / 2) / 2
  have hp_mid : 3 / 2 < p_mid := by dsimp only [p_mid]; linarith
  let α : ℝ := (t₁ - 3 / 2) / 4
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let M_sup : ℝ := C_sup' * Real.sqrt K
  have hM_sup0 : 0 ≤ M_sup := mul_nonneg hC_sup'0 (Real.sqrt_nonneg _)
  let C_low : ℕ → ℝ := fun M_freq =>
    2 * M_sup * ((1 + (M_freq : ℝ)) *
      Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K)))
  let t_tail : ℕ → ℝ := fun M_freq =>
    2 * M_sup * (Real.sqrt (physicalInverseWeightConst Λ p_mid * K) *
      (1 + (M_freq : ℝ)) ^ (-α))
  have hC_low0 : ∀ M_freq, 0 ≤ C_low M_freq := fun M_freq => by
    dsimp only [C_low]
    positivity
  have ht_tail0 : ∀ M_freq, 0 ≤ t_tail M_freq := fun M_freq => by
    dsimp only [t_tail]
    positivity
  have ht_tendsto : Tendsto t_tail atTop (𝓝 0) := by
    have h1 := (tendsto_inv_one_add_rpow_pos hα_pos).const_mul
      (2 * M_sup * Real.sqrt (physicalInverseWeightConst Λ p_mid * K))
    simp only [mul_zero] at h1
    refine h1.congr fun M_freq => ?_
    dsimp only [t_tail]
    ring
  have hmod_tendsto : Tendsto (holeTailModulus C_low t_tail) (𝓝[>] 0) (𝓝 0) :=
    tendsto_holeTailModulus hC_low0 ht_tail0 ht_tendsto
  refine ⟨ρ₀, C_low, t_tail, hρ₀, hC_low0, ht_tail0, ht_tendsto, hmod_tendsto, ?_⟩
  intro l hl n m hn R v hfit hsym hfrac ρ hρ
  let S := Λ.supercell l hl
  have hρ0 : 0 < ρ := hρ.1
  let f_full : Cell → ColumnSpace' S m := fun θ =>
    (s3aNuclearCutoff S hr₀ R θ : ℂ) • singleSelection S hn v θ
  let M_op : ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
    auxHoleMask S m (Transport.cellPoint S R) (ρ / (l : ℝ))
  let L_op : ColumnSpace' S m →L[ℂ] ColumnSpace' S m :=
    ContinuousLinearMap.id ℂ (ColumnSpace' S m) - M_op
  let f_ret : Cell → ColumnSpace' S m := fun θ =>
    (s3aNuclearCutoff S hr₀ R θ : ℂ) • M_op (singleSelection S hn v θ)
  let f_lost : Cell → ColumnSpace' S m := fun θ =>
    (s3aNuclearCutoff S hr₀ R θ : ℂ) •
      (singleSelection S hn v θ - M_op (singleSelection S hn v θ))
  let z_full := UnitAddTorus.mFourierCoeff f_full
  let z_ret := UnitAddTorus.mFourierCoeff f_ret
  let z_lost := UnitAddTorus.mFourierCoeff f_lost
  have hf_full_mem : MemLp f_full 2 μcell :=
    memLp_s3aCutoff_singleSelection_μcell S hn hr₀ R v
  have hf_full_int : Integrable f_full μcell := hf_full_mem.integrable one_le_two
  have hf_ret_eq : f_ret = fun θ => M_op (f_full θ) := by
    funext θ
    dsimp only [f_ret, f_full]
    rw [M_op.map_smul]
  have hf_lost_eq : f_lost = fun θ => L_op (f_full θ) := by
    funext θ
    dsimp only [f_lost, f_full, L_op]
    rw [L_op.map_smul, sub_apply, ContinuousLinearMap.id_apply]
  have hz_ret_eq : ∀ k : Modes, z_ret k = M_op (z_full k) := by
    intro k
    dsimp only [z_ret, z_full]
    rw [hf_ret_eq]
    exact mFourierCoeff_comp_clm M_op hf_full_int k
  have hz_lost_eq : ∀ k : Modes, z_lost k = L_op (z_full k) := by
    intro k
    dsimp only [z_lost, z_full]
    rw [hf_lost_eq]
    exact mFourierCoeff_comp_clm L_op hf_full_int k
  have hz_split : ∀ k : Modes, z_full k = z_ret k + z_lost k := by
    intro k
    rw [hz_ret_eq k, hz_lost_eq k]
    dsimp only [L_op]
    rw [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  obtain ⟨⟨hz_full_sum, hsob_full⟩, hjet1⟩ := hfrac
  have hz_ret_norm : ∀ k : Modes, ‖z_ret k‖ ≤ ‖z_full k‖ := by
    intro k
    rw [hz_ret_eq k]
    exact norm_auxHoleMask_apply_le S m _ _ _
  have hz_lost_norm : ∀ k : Modes, ‖z_lost k‖ ≤ ‖z_full k‖ := by
    intro k
    rw [hz_lost_eq k]
    exact norm_id_sub_auxHoleMask_apply_le S m _ _ _
  have hz_ret_sum : Summable (fun k : Modes => physicalFourierWeight S k ^ t₁ * ‖z_ret k‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _) (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hz_ret_norm k) 2)
        (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      hz_full_sum
  have hz_lost_sum : Summable (fun k : Modes => physicalFourierWeight S k ^ t₁ * ‖z_lost k‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _) (sq_nonneg _))
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hz_lost_norm k) 2)
        (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      hz_full_sum
  have hsob_ret : physicalSpectatorSobolevNormSq S t₁ z_ret ≤ K := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans hsob_full
    exact hz_ret_sum.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hz_ret_norm k) 2)
        (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      hz_full_sum
  have hsob_lost : physicalSpectatorSobolevNormSq S t₁ z_lost ≤ K := by
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans hsob_full
    exact hz_lost_sum.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hz_lost_norm k) 2)
        (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      hz_full_sum
  let θ₀ := Transport.cellPoint S R
  have hu_full_le : ‖spectatorPointValue z_full θ₀‖ ≤ M_sup :=
    (hsup_gen hl z_full hz_full_sum R).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsob_full) hC_sup'0)
  have hu_ret_le : ‖spectatorPointValue z_ret θ₀‖ ≤ M_sup :=
    (hsup_gen hl z_ret hz_ret_sum R).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsob_ret) hC_sup'0)
  have hz_lost_std := (summable_physicalFourierWeight_iff S t₁ z_lost).mp hz_lost_sum
  have hz_lost_abs : Summable (fun k : Modes => ‖z_lost k‖) :=
    summable_spectator_coefficient_norm ht₁ z_lost hz_lost_std
  have hdiff_le : oneHolePromotedContact S hn hr₀ R v - auxHoleRetainedTrace S hn hr₀ R ρ l v ≤
      2 * M_sup * ∑' k : Modes, ‖z_lost k‖ := by
    have hs_ret := summable_spectatorPointValue ht₁ z_ret
      ((summable_physicalFourierWeight_iff S t₁ z_ret).mp hz_ret_sum) θ₀
    have hs_lost := summable_spectatorPointValue ht₁ z_lost hz_lost_std θ₀
    have hval_add : spectatorPointValue z_full θ₀ =
        spectatorPointValue z_ret θ₀ + spectatorPointValue z_lost θ₀ := by
      unfold spectatorPointValue
      simp_rw [hz_split, smul_add]
      exact (hs_ret.hasSum.add hs_lost.hasSum).tsum_eq
    have hnorm_sub : ‖spectatorPointValue z_full θ₀‖ - ‖spectatorPointValue z_ret θ₀‖ ≤
        ‖spectatorPointValue z_lost θ₀‖ := by
      rw [hval_add]
      linarith [norm_add_le (spectatorPointValue z_ret θ₀) (spectatorPointValue z_lost θ₀)]
    have hval_lost_le : ‖spectatorPointValue z_lost θ₀‖ ≤ ∑' k : Modes, ‖z_lost k‖ := by
      calc
        ‖spectatorPointValue z_lost θ₀‖
          ≤ ∑' k : Modes, ‖UnitAddTorus.mFourier k θ₀ • z_lost k‖ :=
            norm_tsum_le_tsum_norm
              (by simpa only [norm_smul, norm_mFourier_apply, one_mul] using hz_lost_abs)
        _ = ∑' k : Modes, ‖z_lost k‖ := tsum_congr fun k => by
            simp only [norm_smul, norm_mFourier_apply, one_mul]
    change ‖spectatorPointValue z_full θ₀‖ ^ 2 - ‖spectatorPointValue z_ret θ₀‖ ^ 2 ≤ _
    calc
      ‖spectatorPointValue z_full θ₀‖ ^ 2 - ‖spectatorPointValue z_ret θ₀‖ ^ 2
        = (‖spectatorPointValue z_full θ₀‖ - ‖spectatorPointValue z_ret θ₀‖) *
            (‖spectatorPointValue z_full θ₀‖ + ‖spectatorPointValue z_ret θ₀‖) := by ring
      _ ≤ ‖spectatorPointValue z_lost θ₀‖ * (M_sup + M_sup) := by
          by_cases hpos : 0 ≤ ‖spectatorPointValue z_full θ₀‖ - ‖spectatorPointValue z_ret θ₀‖
          · exact mul_le_mul hnorm_sub (add_le_add hu_full_le hu_ret_le)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          · exact le_trans
              (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos)
                (add_nonneg (norm_nonneg _) (norm_nonneg _)))
              (mul_nonneg (norm_nonneg _) (add_nonneg hM_sup0 hM_sup0))
      _ ≤ (∑' k : Modes, ‖z_lost k‖) * (2 * M_sup) := by
          rw [show M_sup + M_sup = 2 * M_sup by ring]
          exact mul_le_mul_of_nonneg_right hval_lost_le (by positivity)
      _ = 2 * M_sup * ∑' k : Modes, ‖z_lost k‖ := mul_comm _ _
  have hf_lost_mem : MemLp f_lost 2 μcell := by
    rw [hf_lost_eq]
    exact L_op.comp_memLp' hf_full_mem
  obtain ⟨hz_lost_l2_sum, hbessel⟩ := physLoc_bessel f_lost hf_lost_mem
  have hvol_pos : 0 < S.vol := vol_pos S
  have hl2_coeff_le : S.vol * (∑' k : Modes, ‖z_lost k‖ ^ 2) ≤ C_hardy * K * ρ ^ 2 := by
    have hcell_eq : S.vol * (∫ θ, ‖f_lost θ‖ ^ 2 ∂μcell) =
        ∫ θ, ‖f_lost θ‖ ^ 2 ∂cellMeasure S := by
      rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal hvol_pos.le, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left hbessel hvol_pos.le).trans
      (hcell_eq.le.trans (hhardy_lost hl hn R v hfit hsym hjet1 ρ hρ))
  refine le_holeTailModulus hC_low0 ht_tail0 hρ0.le fun M_freq => ?_
  classical
  let P : Modes → Prop := fun k => physicalFourierWeight S k ≤ 1 + (M_freq : ℝ)
  let a_low : Modes → ℝ := fun k => if P k then ‖z_lost k‖ else 0
  let a_high : Modes → ℝ := fun k => if P k then 0 else ‖z_lost k‖
  have ha_low0 : ∀ k, 0 ≤ a_low k := fun k => by dsimp only [a_low]; split_ifs <;> positivity
  have ha_high0 : ∀ k, 0 ≤ a_high k := fun k => by dsimp only [a_high]; split_ifs <;> positivity
  have ha_low_sum : Summable a_low :=
    Summable.of_nonneg_of_le ha_low0
      (fun k => by
        dsimp only [a_low]
        split_ifs
        · exact le_refl _
        · exact norm_nonneg _)
      hz_lost_abs
  have ha_high_sum : Summable a_high :=
    Summable.of_nonneg_of_le ha_high0
      (fun k => by
        dsimp only [a_high]
        split_ifs
        · exact norm_nonneg _
        · exact le_refl _)
      hz_lost_abs
  have htsum_split : (∑' k : Modes, ‖z_lost k‖) =
      (∑' k : Modes, a_low k) + ∑' k : Modes, a_high k := by
    rw [← (ha_low_sum.hasSum.add ha_high_sum.hasSum).tsum_eq]
    refine tsum_congr fun k => ?_
    dsimp only [a_low, a_high]
    by_cases hk : P k <;> simp [hk]
  have hM_pos : 0 < 1 + (M_freq : ℝ) := by positivity
  -- Low-mode Cauchy--Schwarz (`w ≤ 1 + M_freq`)
  have hlow_le : (∑' k : Modes, a_low k) ≤
      (1 + (M_freq : ℝ)) *
        Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K)) * ρ := by
    have hw2_sum := summable_physicalFourierWeight_rpow_neg S (p := 2) (by norm_num)
    let w_low : Modes → ℝ := fun k =>
      (1 + (M_freq : ℝ)) ^ 2 * physicalFourierWeight S k ^ (-2 : ℝ)
    have hw_low_sum : Summable w_low := hw2_sum.mul_left _
    have hpt_low : ∀ k : Modes, (a_low k) ^ 2 ≤ ‖z_lost k‖ ^ 2 * w_low k := by
      intro k
      dsimp only [a_low, w_low]
      split_ifs with hk
      · have hw_pos := physicalFourierWeight_pos S k
        have hrpow_le : (1 + (M_freq : ℝ)) ^ (-2 : ℝ) ≤ physicalFourierWeight S k ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hw_pos hk (by norm_num)
        have hcancel : (1 + (M_freq : ℝ)) ^ 2 * (1 + (M_freq : ℝ)) ^ (-2 : ℝ) = 1 := by
          rw [show (1 + (M_freq : ℝ)) ^ 2 = (1 + (M_freq : ℝ)) ^ (2 : ℝ) by
            rw [← Real.rpow_natCast]; norm_num, ← Real.rpow_add hM_pos]
          norm_num
        have h1 : 1 ≤ (1 + (M_freq : ℝ)) ^ 2 * physicalFourierWeight S k ^ (-2 : ℝ) := by
          calc
            (1 : ℝ) = (1 + (M_freq : ℝ)) ^ 2 * (1 + (M_freq : ℝ)) ^ (-2 : ℝ) := hcancel.symm
            _ ≤ (1 + (M_freq : ℝ)) ^ 2 * physicalFourierWeight S k ^ (-2 : ℝ) :=
                mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z_lost k‖)
      · rw [sq, zero_mul]
        exact mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
    have hcs := tsum_sq_le_tsum_mul_tsum ha_low_sum hz_lost_l2_sum hw_low_sum
      (fun _ => sq_nonneg _)
      (fun k => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      hpt_low
    have hinv_le := physicalFourierWeight_inv_tsum_le_const Λ (p := 2) (by norm_num) hl
    have hsq_le : (∑' k : Modes, a_low k) ^ 2 ≤
        ((1 + (M_freq : ℝ)) *
          Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K)) * ρ) ^ 2 := by
      calc
        (∑' k : Modes, a_low k) ^ 2
          ≤ (∑' k : Modes, ‖z_lost k‖ ^ 2) * ∑' k : Modes, w_low k := hcs
        _ = (S.vol * ∑' k : Modes, ‖z_lost k‖ ^ 2) *
              ((1 + (M_freq : ℝ)) ^ 2 *
                (S.vol⁻¹ * ∑' k : Modes, physicalFourierWeight S k ^ (-2 : ℝ))) := by
            dsimp only [w_low]
            rw [tsum_mul_left]
            field_simp [hvol_pos.ne']
        _ ≤ (C_hardy * K * ρ ^ 2) *
              ((1 + (M_freq : ℝ)) ^ 2 * physicalInverseWeightConst Λ 2) := by
            refine mul_le_mul hl2_coeff_le
              (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _))
              (mul_nonneg (sq_nonneg _)
                (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
                  (tsum_nonneg fun k =>
                    Real.rpow_nonneg (physicalFourierWeight_pos S k).le _)))
              (by positivity)
        _ = ((1 + (M_freq : ℝ)) *
              Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K)) * ρ) ^ 2 := by
            rw [mul_pow, mul_pow,
              Real.sq_sqrt (mul_nonneg (physicalInverseWeightConst_nonneg Λ 2)
                (mul_nonneg hC_hardy0 hK))]
            ring
    have hlhs0 : 0 ≤ ∑' k : Modes, a_low k := tsum_nonneg ha_low0
    have hrhs0 : 0 ≤ (1 + (M_freq : ℝ)) *
        Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K)) * ρ := by positivity
    nlinarith
  -- High-mode Cauchy--Schwarz (`w > 1 + M_freq`, exponent `p_mid = (t₁ + 3 / 2) / 2 > 3 / 2`)
  have hhigh_le : (∑' k : Modes, a_high k) ≤
      Real.sqrt (physicalInverseWeightConst Λ p_mid * K) *
        (1 + (M_freq : ℝ)) ^ (-α) := by
    have hpm_sum := summable_physicalFourierWeight_rpow_neg S hp_mid
    let u_high : Modes → ℝ := fun k => physicalFourierWeight S k ^ t₁ * ‖z_lost k‖ ^ 2
    let w_high : Modes → ℝ := fun k =>
      (1 + (M_freq : ℝ)) ^ (-(2 * α)) * physicalFourierWeight S k ^ (-p_mid)
    have hw_high_sum : Summable w_high := hpm_sum.mul_left _
    have hpt_high : ∀ k : Modes, (a_high k) ^ 2 ≤ u_high k * w_high k := by
      intro k
      dsimp only [a_high, u_high, w_high]
      split_ifs with hk
      · rw [sq, zero_mul]
        exact mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _) (sq_nonneg _))
          (mul_nonneg (Real.rpow_nonneg hM_pos.le _)
            (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      · have hw_pos := physicalFourierWeight_pos S k
        have hgt : 1 + (M_freq : ℝ) ≤ physicalFourierWeight S k := le_of_not_ge hk
        have hrpow_le : physicalFourierWeight S k ^ (-(2 * α)) ≤
            (1 + (M_freq : ℝ)) ^ (-(2 * α)) :=
          Real.rpow_le_rpow_of_nonpos hM_pos hgt (by linarith)
        have hcancel : physicalFourierWeight S k ^ t₁ *
            (physicalFourierWeight S k ^ (-(2 * α)) *
              physicalFourierWeight S k ^ (-p_mid)) = 1 := by
          rw [← mul_assoc, ← Real.rpow_add hw_pos, ← Real.rpow_add hw_pos]
          have hexp : t₁ + -(2 * α) + -p_mid = 0 := by
            dsimp only [α, p_mid]
            ring
          rw [hexp, Real.rpow_zero]
        have h1 : 1 ≤ physicalFourierWeight S k ^ t₁ *
            ((1 + (M_freq : ℝ)) ^ (-(2 * α)) *
              physicalFourierWeight S k ^ (-p_mid)) := by
          calc
            (1 : ℝ) = physicalFourierWeight S k ^ t₁ *
                (physicalFourierWeight S k ^ (-(2 * α)) *
                  physicalFourierWeight S k ^ (-p_mid)) := hcancel.symm
            _ ≤ physicalFourierWeight S k ^ t₁ *
                ((1 + (M_freq : ℝ)) ^ (-(2 * α)) *
                  physicalFourierWeight S k ^ (-p_mid)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hw_pos.le _))
                  (Real.rpow_nonneg hw_pos.le _)
        calc
          ‖z_lost k‖ ^ 2 = 1 * ‖z_lost k‖ ^ 2 := (one_mul _).symm
          _ ≤ (physicalFourierWeight S k ^ t₁ *
                ((1 + (M_freq : ℝ)) ^ (-(2 * α)) *
                  physicalFourierWeight S k ^ (-p_mid))) * ‖z_lost k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (physicalFourierWeight S k ^ t₁ * ‖z_lost k‖ ^ 2) *
                ((1 + (M_freq : ℝ)) ^ (-(2 * α)) *
                  physicalFourierWeight S k ^ (-p_mid)) := by ring
    have hcs := tsum_sq_le_tsum_mul_tsum ha_high_sum hz_lost_sum hw_high_sum
      (fun k => mul_nonneg (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _) (sq_nonneg _))
      (fun k => mul_nonneg (Real.rpow_nonneg hM_pos.le _)
        (Real.rpow_nonneg (physicalFourierWeight_pos S k).le _))
      hpt_high
    have hinv_le := physicalFourierWeight_inv_tsum_le_const Λ hp_mid hl
    have hsq_le : (∑' k : Modes, a_high k) ^ 2 ≤
        (Real.sqrt (physicalInverseWeightConst Λ p_mid * K) *
          (1 + (M_freq : ℝ)) ^ (-α)) ^ 2 := by
      calc
        (∑' k : Modes, a_high k) ^ 2
          ≤ (∑' k : Modes, u_high k) * ∑' k : Modes, w_high k := hcs
        _ = physicalSpectatorSobolevNormSq S t₁ z_lost *
              ((1 + (M_freq : ℝ)) ^ (-(2 * α)) *
                (S.vol⁻¹ * ∑' k : Modes,
                  physicalFourierWeight S k ^ (-p_mid))) := by
            unfold physicalSpectatorSobolevNormSq
            dsimp only [u_high, w_high]
            rw [tsum_mul_left]
            field_simp [hvol_pos.ne']
        _ ≤ K * ((1 + (M_freq : ℝ)) ^ (-(2 * α)) *
              physicalInverseWeightConst Λ p_mid) := by
            refine mul_le_mul hsob_lost
              (mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hM_pos.le _))
              (mul_nonneg (Real.rpow_nonneg hM_pos.le _)
                (mul_nonneg (inv_nonneg.mpr hvol_pos.le)
                  (tsum_nonneg fun k =>
                    Real.rpow_nonneg (physicalFourierWeight_pos S k).le _)))
              hK
        _ = (Real.sqrt (physicalInverseWeightConst Λ p_mid * K) *
              (1 + (M_freq : ℝ)) ^ (-α)) ^ 2 := by
            have hrpow_sq : ((1 + (M_freq : ℝ)) ^ (-α)) ^ 2 =
                (1 + (M_freq : ℝ)) ^ (-(2 * α)) := by
              rw [show ((1 + (M_freq : ℝ)) ^ (-α)) ^ 2 =
                ((1 + (M_freq : ℝ)) ^ (-α)) ^ (2 : ℝ) by
                  rw [← Real.rpow_natCast]; norm_num,
                ← Real.rpow_mul hM_pos.le]
              congr 1
              ring
            rw [mul_pow, hrpow_sq,
              Real.sq_sqrt (mul_nonneg (physicalInverseWeightConst_nonneg Λ p_mid) hK)]
            ring
    have hlhs0 : 0 ≤ ∑' k : Modes, a_high k := tsum_nonneg ha_high0
    have hrhs0 : 0 ≤ Real.sqrt (physicalInverseWeightConst Λ p_mid * K) *
        (1 + (M_freq : ℝ)) ^ (-α) := by positivity
    nlinarith
  have hsum_le : 2 * M_sup * (∑' k : Modes, ‖z_lost k‖) ≤
      C_low M_freq * ρ + t_tail M_freq := by
    rw [htsum_split, mul_add]
    have h1 : 2 * M_sup * (∑' k : Modes, a_low k) ≤ C_low M_freq * ρ := by
      dsimp only [C_low]
      calc
        2 * M_sup * (∑' k : Modes, a_low k)
          ≤ 2 * M_sup * ((1 + (M_freq : ℝ)) *
              Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K)) * ρ) :=
            mul_le_mul_of_nonneg_left hlow_le (by positivity)
        _ = 2 * M_sup * ((1 + (M_freq : ℝ)) *
              Real.sqrt (physicalInverseWeightConst Λ 2 * (C_hardy * K))) * ρ := by ring
    have h2 : 2 * M_sup * (∑' k : Modes, a_high k) ≤ t_tail M_freq := by
      dsimp only [t_tail]
      exact mul_le_mul_of_nonneg_left hhigh_le (by positivity)
    exact add_le_add h1 h2
  linarith [hdiff_le]

/-! ## 4. Sequence removal modulus (`oneHole_removal_sequence_modulus_of_fractionalSplit`) and `ContactModulus` closing -/

/-- Under `Transport.HasHole (Λ.supercell l hl) c r_c v` with `0 < ρ` and `s3aBoxConst Λ * ρ ≤ r_c`,
`twoHoleRetainedTrace` and `auxHoleRetainedTrace` agree identically (unconditionally on whether
`R ≠ c` or `R = c`). -/
theorem twoHoleRetainedTrace_eq_auxHoleRetainedTrace_of_hasHole_supercell (Λ : Lattice)
    {l : ℕ} (hl : 1 ≤ l) {n m : ℕ} (hn : n = m + 1) {r₀ r_c : ℝ} (hr₀ : 0 < r₀)
    (c R : Phys) {ρ : ℝ} (hρ : 0 < ρ) (hr : s3aBoxConst Λ * ρ ≤ r_c)
    (v : ColumnSpace (Λ.supercell l hl) n)
    (hhole : Transport.HasHole (Λ.supercell l hl) c r_c v) :
    twoHoleRetainedTrace (Λ.supercell l hl) hn hr₀ c R ρ l v =
      auxHoleRetainedTrace (Λ.supercell l hl) hn hr₀ R ρ l v := by
  let S := Λ.supercell l hl
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hδ : 0 < ρ / (l : ℝ) := div_pos hρ hl0
  have hae := twoHoleSmoothMask_eq_auxHoleMask_of_hasHole S hn c (Transport.cellPoint S R) hδ
    (fun _ hdist => mem_radialCoreBall_of_dist_lt_supercell Λ hl c hρ hr hdist) v hhole
  have hae_μ := (ae_cellMeasure_iff S).mp hae
  have hco : UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) •
        twoHoleSmoothMask S m (Transport.cellPoint S c) (Transport.cellPoint S R) (ρ / (l : ℝ))
          (singleSelection S hn v θ)) =
      UnitAddTorus.mFourierCoeff
      (fun θ => (s3aNuclearCutoff S hr₀ R θ : ℂ) •
        auxHoleMask S m (Transport.cellPoint S R) (ρ / (l : ℝ))
          (singleSelection S hn v θ)) := by
    funext k
    unfold UnitAddTorus.mFourierCoeff
    refine integral_congr_ae ?_
    filter_upwards [hae_μ] with θ hθ
    rw [hθ]
  unfold twoHoleRetainedTrace auxHoleRetainedTrace
  dsimp only [S] at hco
  rw [hco]

/-- **Fractional-split sequence removal modulus** under
`OneHoleSequenceFractionalSplitHypothesis`, for any fractional Fourier order `t₁ > 3 / 2`. -/
theorem oneHole_removal_sequence_modulus_of_fractionalSplit (Λ : Lattice) {r₀ r_c t₁ : ℝ}
    (hr₀ : 0 < r₀) (hr_c : 0 < r_c) (ht₁ : 3 / 2 < t₁)
    {l n m : ℕ → ℕ} (hl : ∀ j, 1 ≤ l j) (hl_top : Tendsto l atTop atTop)
    (hn : ∀ j, n j = m j + 1) (c : Phys)
    (z : ∀ j, ColumnSpace (Λ.supercell (l j) (hl j)) (n j))
    (hsym : ∀ᶠ j in atTop, ∀ π : Equiv.Perm (Fin (n j)),
      ∀ᵐ p ∂columnMeasure (Λ.supercell (l j) (hl j)) (n j),
        ‖z j (spectatorPermIndex π p)‖ = ‖z j p‖)
    (hhole : ∀ᶠ j in atTop, Transport.HasHole (Λ.supercell (l j) (hl j)) c r_c (z j))
    {ι : Type*} (s : Finset ι) (R : ι → Phys)
    (hjet : ∀ i ∈ s, OneHoleSequenceFractionalSplitHypothesis Λ hl hn hr₀ t₁ (R i) z) :
    ∃ modFun : ℝ → ℝ, Tendsto modFun (𝓝[>] 0) (𝓝 0) ∧
      ∀ i ∈ s, ∀ ρ > (0 : ℝ), ∀ᶠ j in atTop,
        oneHolePromotedContact (Λ.supercell (l j) (hl j)) (hn j) hr₀ (R i) (z j) ≤
          twoHoleRetainedTrace (Λ.supercell (l j) (hl j)) (hn j) hr₀ c (R i) ρ (l j) (z j) +
            modFun ρ ∧
        oneHolePromotedContact (Λ.supercell (l j) (hl j)) (hn j) hr₀ (R i) (z j) ≤
          auxHoleRetainedTrace (Λ.supercell (l j) (hl j)) (hn j) hr₀ (R i) ρ (l j) (z j) +
            modFun ρ := by
  let K_i : {i // i ∈ s} → ℝ := fun p => Classical.choose (hjet p.1 p.2)
  have hK_i0 : ∀ p : {i // i ∈ s}, 0 ≤ K_i p :=
    fun p => (Classical.choose_spec (hjet p.1 p.2)).1
  have hK_i_ev : ∀ p : {i // i ∈ s}, ∀ᶠ j in atTop,
      OneHoleNuclearFractionalSplitBound
        (Λ.supercell (l j) (hl j)) (hn j) hr₀ t₁ (R p.1) (K_i p) (z j) :=
    fun p => (Classical.choose_spec (hjet p.1 p.2)).2
  let K_tot : ℝ := ∑ p ∈ s.attach, K_i p
  have hK_tot0 : 0 ≤ K_tot := Finset.sum_nonneg fun p _ => hK_i0 p
  obtain ⟨ρ₀, C_low, t_tail, hρ₀, _, _, _, hmod_tendsto, hunif⟩ :=
    oneHole_removal_holeTailModulus_uniform_of_fractionalSplit Λ hr₀ ht₁ hK_tot0
  obtain ⟨C_sup, _, hsup_bd⟩ := oneHolePromotedContact_sup_le_of_fractionalSplit Λ ht₁
  obtain ⟨L, fit⟩ := Transport.chartFits_supercell Λ (2 * r₀)
  let B_sup : ℝ := C_sup ^ 2 * max K_tot 0
  have hbox_pos := s3aBoxConst_pos Λ
  let ρ_cut : ℝ := min ρ₀ (r_c / s3aBoxConst Λ)
  have hρ_cut : 0 < ρ_cut := lt_min hρ₀ (div_pos hr_c hbox_pos)
  let modFun : ℝ → ℝ := fun ρ =>
    if ρ ≤ ρ_cut then holeTailModulus C_low t_tail ρ else B_sup
  have hmodFun_tendsto : Tendsto modFun (𝓝[>] 0) (𝓝 0) := by
    have heq : modFun =ᶠ[𝓝[>] (0 : ℝ)] holeTailModulus C_low t_tail := by
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [eventually_lt_nhds hρ_cut] with ρ hlt _
      dsimp only [modFun]
      split_ifs with hle
      · rfl
      · exact absurd hlt.le hle
    exact hmod_tendsto.congr' heq.symm
  refine ⟨modFun, hmodFun_tendsto, fun i hi ρ hρ => ?_⟩
  let p : {k // k ∈ s} := ⟨i, hi⟩
  have hKi_le : K_i p ≤ K_tot :=
    Finset.single_le_sum (fun q _ => hK_i0 q) (Finset.mem_attach s p)
  filter_upwards [hl_top.eventually_ge_atTop L, hsym, hhole, hK_i_ev p] with
    j hjL hsym_j hhole_j hfrac_j
  have hfit_j : Transport.ChartFits (Λ.supercell (l j) (hl j)) (2 * r₀) :=
    fit (l j) (hl j) hjL
  have hfrac_tot : OneHoleNuclearFractionalSplitBound
      (Λ.supercell (l j) (hl j)) (hn j) hr₀ t₁ (R i) K_tot (z j) :=
    hfrac_j.mono_K hKi_le
  dsimp only [modFun]
  split_ifs with hle
  · have hρ_mem : ρ ∈ Ioc (0 : ℝ) ρ₀ := ⟨hρ, hle.trans (min_le_left _ _)⟩
    have haux := hunif (hl j) (hn j) (R i) (z j) hfit_j hsym_j hfrac_tot ρ hρ_mem
    have hrc : s3aBoxConst Λ * ρ ≤ r_c :=
      (le_div_iff₀' hbox_pos).mp (hle.trans (min_le_right _ _))
    have htwo_eq := twoHoleRetainedTrace_eq_auxHoleRetainedTrace_of_hasHole_supercell
      Λ (hl j) (hn j) hr₀ c (R i) hρ hrc (z j) hhole_j
    exact ⟨htwo_eq ▸ haux, haux⟩
  · have hκ_le : oneHolePromotedContact (Λ.supercell (l j) (hl j)) (hn j) hr₀ (R i) (z j) ≤
        B_sup :=
      hsup_bd hr₀ (hl j) (hn j) (R i) (z j) hfrac_tot
    have htwo0 := twoHoleRetainedTrace_nonneg
      (Λ.supercell (l j) (hl j)) (hn j) hr₀ c (R i) ρ (l j) (z j)
    have haux0 := auxHoleRetainedTrace_nonneg
      (Λ.supercell (l j) (hl j)) (hn j) hr₀ (R i) ρ (l j) (z j)
    exact ⟨by linarith, by linarith⟩

end ThermalCrystals.Ground
