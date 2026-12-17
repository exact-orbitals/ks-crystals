import ThermalCrystals.SharedWardShortInterpolation
import ThermalCrystals.SharedTaggedHessianShortAnchorCost
import ThermalCrystals.ClampedChargePeriodicity
import ThermalCrystals.PhysicalSpectatorChart

/-! # The count ceiling and the near-pole mass from one near-diagonal pair bound (W3m)

`ShortCountCeiling` and `ShortNearPoleMass` (the two inputs of
`uniformShortForceMajorant_of_ceiling_nearPole`) both follow from a single estimate on the
Gibbs pair law near the diagonal, `ShortPairDomination`:

`Σ_t Σ_{c ≠ t} E F(x_t, x_c) ≤ ∫∫ F(x, x') k(x') dx dx'`

for every nonnegative `F` supported in chart distance `R`, with a partner density `k` on the
supercell of intensive mass. In words, the pair density `ρ₂(x, x')` near the diagonal is
bounded by `k(x')`: the pair law is bounded in the tag at fixed partner, with a bound that is
integrable in the partner.

* The near-pole mass is the case `F(x, x') = 1_U(fold x') 1{|x - x'| < δ} |x - x'|⁻²`
  (after the exchange `t ↔ c`), since `∫_{|z| < δ} |z|⁻² dz = δ ∫_{|z| < 1} |z|⁻² dz`.
* The count ceiling is the case `F(x, x') = 1_U(fold x) 1{|x - x'| ≤ 2a}`: the inner integral
  `|{x : fold x ∈ U, |x - x'| ≤ 2a}|` is at most a lattice constant times `|U|`, because a ball
  of radius `2a` meets only finitely many primitive fundamental domains. No separate
  count-weighted density ceiling is needed.
-/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace ThermalCrystals.PhysicalBoundary
open SharedWard

/-! ## Folding and fundamental domains -/

/-- Folding a supercell projection gives the primitive projection. -/
theorem fold_greenProjection (Λ : Lattice) (l : ℕ) (hl : 1 ≤ l) (z : Phys) :
    l • greenProjection (Λ.supercell l hl) z = greenProjection Λ z := by
  have hx := toCoord_supercell_fromCoord Λ l hl (toCoord (Λ.supercell l hl) z)
  rw [fromCoord_toCoord] at hx
  funext i
  change l • ((toCoord (Λ.supercell l hl) z i : ℝ) : UnitAddCircle) = ((toCoord Λ z i : ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hx]
  rfl

instance μcell_isAddHaar : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance

instance cellMeasure_isAddRightInvariant (L : Lattice) : (cellMeasure L).IsAddRightInvariant := by
  unfold cellMeasure; infer_instance

/-- The cell measure of a set equals the volume of its chart preimage in any fundamental chart. -/
theorem cellMeasure_eq_chart (S : Lattice) (b : Fin 3 → ℝ) (A : Set Cell) (hA : MeasurableSet A) :
    cellMeasure S A = volume (greenProjection S ⁻¹' A ∩ hardyChartRegion S b) := by
  have mp := measurePreserving_hardyChartPosition S b
  have hpre : MeasurableSet (greenProjection S ⁻¹' A) := PhysicalSpectator.measurable_greenProjection S hA
  have e := mp.measure_preimage hpre.nullMeasurableSet
  have inv := chart_relative_inverse S b
  have hset : hardyChartPosition S b ⁻¹' (greenProjection S ⁻¹' A) = A := by
    ext θ; simp [inv.2 θ]
  rw [hset] at e
  rw [e, Measure.restrict_apply hpre]

/-- A closed ball meets at most a fixed number of primitive fundamental charts:
`vol(B(0,R) ∩ π⁻¹ W) ≤ C · |W|` for every set `W` of the primitive cell. -/
theorem ball_projection_measure_le (Λ : Lattice) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ W : Set Cell, MeasurableSet W →
      volume (closedBall (0:Phys) R ∩ greenProjection Λ ⁻¹' W) ≤ C * cellMeasure Λ W := by
  obtain ⟨D, hD, bd⟩ := WardShell.primitive_chart_radius Λ hR
  set n : ℤ := ⌈D⌉ + 1
  let box : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-n) n
  refine ⟨box.card, ENNReal.natCast_ne_top _, fun W hW => ?_⟩
  have cover : closedBall (0:Phys) R ⊆
      ⋃ m ∈ box, hardyChartRegion Λ (fun i => (m i : ℝ)) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hc (d : Fin 3) : |toCoord Λ z d| ≤ D :=
      bd z (fun j => (PiLp.norm_apply_le z j).trans hz |>.trans' (le_of_eq (Real.norm_eq_abs _).symm)) d
    let m : Fin 3 → ℤ := fun d => ⌈toCoord Λ z d⌉ - 1
    refine mem_biUnion (x := m) ?_ ?_
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro d
      rw [Finset.mem_Icc]
      have h1 := abs_le.mp (hc d)
      constructor
      · have : ⌈-D⌉ ≤ ⌈toCoord Λ z d⌉ := Int.ceil_mono h1.1
        have h2 : -⌈D⌉ ≤ ⌈-D⌉ := by rw [Int.ceil_neg]; exact neg_le_neg (Int.floor_le_ceil D)
        dsimp only [m, n]; omega
      · have : ⌈toCoord Λ z d⌉ ≤ ⌈D⌉ := Int.ceil_mono h1.2
        dsimp only [m, n]; omega
    · refine ⟨toCoord Λ z, fun d => ?_, fromCoord_toCoord Λ z⟩
      simp only [m, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact ⟨by linarith [Int.ceil_lt_add_one (toCoord Λ z d)], Int.le_ceil _⟩
  calc volume (closedBall (0:Phys) R ∩ greenProjection Λ ⁻¹' W)
      ≤ volume (⋃ m ∈ box, greenProjection Λ ⁻¹' W ∩ hardyChartRegion Λ (fun i => (m i : ℝ))) := by
        apply measure_mono
        intro z ⟨hz, hw⟩
        obtain ⟨m, hm, hz'⟩ := mem_iUnion₂.mp (cover hz)
        exact mem_iUnion₂.mpr ⟨m, hm, hw, hz'⟩
    _ ≤ ∑ m ∈ box, volume (greenProjection Λ ⁻¹' W ∩ hardyChartRegion Λ (fun i => (m i : ℝ))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _m ∈ box, cellMeasure Λ W :=
        Finset.sum_congr rfl fun m _ => (cellMeasure_eq_chart Λ _ W hW).symm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A supercell chart ball meets the preimage of a primitive window in at most a fixed
multiple of the window volume: `|{x : fold x ∈ V, |x - x'| ≤ R}| ≤ C |V|`. -/
theorem supercell_ball_fold_measure_le (Λ : Lattice) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (l : ℕ) (hl : 1 ≤ l) (x' : Cell) (V : Set Cell), MeasurableSet V →
      cellMeasure (Λ.supercell l hl)
        {x | l • x ∈ V ∧ ‖hardyChartPosition (Λ.supercell l hl) centredChart (x - x')‖ ≤ R} ≤
        C * cellMeasure Λ V := by
  obtain ⟨C, hC, hball⟩ := ball_projection_measure_le Λ hR
  refine ⟨C, hC, fun l hl x' V hV => ?_⟩
  set S := Λ.supercell l hl
  have mch : Measurable (hardyChartPosition S centredChart) :=
    (measurePreserving_hardyChartPosition S _).measurable
  set A' : Set Cell := {w | l • (w + x') ∈ V ∧ ‖hardyChartPosition S centredChart w‖ ≤ R}
  have mA' : MeasurableSet A' :=
    ((by fun_prop : Measurable fun w : Cell => l • (w + x')) hV).inter
      (measurableSet_le mch.norm measurable_const)
  have hA : {x | l • x ∈ V ∧ ‖hardyChartPosition S centredChart (x - x')‖ ≤ R} =
      (fun x => x - x') ⁻¹' A' := by
    ext x; simp only [A', mem_preimage, mem_ofPred_eq, sub_add_cancel]
  have tr : cellMeasure S ((fun x => x - x') ⁻¹' A') = cellMeasure S A' :=
    (measurePreserving_sub_right (cellMeasure S) x').measure_preimage mA'.nullMeasurableSet
  set W : Set Cell := (fun θ => θ + l • x') ⁻¹' V
  have mW : MeasurableSet W := (by fun_prop : Measurable fun θ : Cell => θ + l • x') hV
  have hW : cellMeasure Λ W = cellMeasure Λ V :=
    (measurePreserving_add_right (cellMeasure Λ) (l • x')).measure_preimage hV.nullMeasurableSet
  have inv := chart_relative_inverse S centredChart
  rw [hA, tr, cellMeasure_eq_chart S centredChart A' mA', ← hW]
  refine (measure_mono fun z hzr => ?_).trans (hball W mW)
  obtain ⟨hz, hreg⟩ := hzr
  simp only [A', mem_preimage, mem_ofPred_eq, inv.1 z hreg] at hz
  refine ⟨by rw [mem_closedBall, dist_zero_right]; exact hz.2, ?_⟩
  simp only [W, mem_preimage]
  rw [← fold_greenProjection Λ l hl z, ← smul_add]
  exact hz.1

/-! ## The near-diagonal pair bound -/

/-- **Near-diagonal pair domination (open).** For every radius `R > 0` the Gibbs pair law near
the diagonal is dominated by a partner density `k` on the supercell of intensive mass:
for every nonnegative `F` on pairs of supercell points vanishing at chart distance `> R`,
`Σ_t Σ_{c ≠ t} E F(x_t, x_c) ≤ ∫∫ F(x, x') k(x') dx dx'`.

Equivalently the pair density obeys `ρ₂(x, x') ≤ k(x')` for `|x - x'| ≤ R`. The expected
proof: at fixed partner `x_c = x'` and fixed spectators, `H² ⊂ L^∞` in the tag on the ball
`B(x', R + 1)` bounds `|ψ|²` by the local tag `H²` norm; `k(x')` is the density at the partner of
these norms summed over tags, and its mass is the count-weighted tagged `H²` norm
`Σ_t E[n_t (|ψ|² + |∇_t ψ|² + |∇_t² ψ|²)]`. -/
def ShortPairDomination (Λ : Lattice) (M : NeutralMotif Λ) (β : ℝ) : Prop :=
  ∀ R > (0:ℝ), ∃ K : ℝ, ∀ᶠ l in atTop, ∀ (hl : 1 ≤ l) (B : GibbsCell M β l hl),
    ∃ k : Cell → ℝ≥0∞, Measurable k ∧
      (∫⁻ x, k x ∂cellMeasure (Λ.supercell l hl)) ≤ ENNReal.ofReal (K * (l:ℝ)^3) ∧
      ∀ F : Cell × Cell → ℝ≥0∞, Measurable F →
        (∀ x x' : Cell, R < ‖hardyChartPosition (Λ.supercell l hl) centredChart (x - x')‖ →
          F (x, x') = 0) →
        ∑ t : Fin (M.q*l^3), ∑ c ∈ Finset.univ.erase t,
            ∫⁻ q, F ((q t).1, (q c).1) ∂B.configurationLaw ≤
          ∫⁻ p, F p * k p.2 ∂(cellMeasure (Λ.supercell l hl)).prod (cellMeasure (Λ.supercell l hl))

/-- Exchanging the tag and the partner in a sum over ordered pairs. -/
theorem sum_erase_swap {n : ℕ} (f : Fin n → Fin n → ℝ≥0∞) :
    ∑ t, ∑ c ∈ Finset.univ.erase t, f t c = ∑ t, ∑ c ∈ Finset.univ.erase t, f c t := by
  have h (g : Fin n → Fin n → ℝ≥0∞) :
      ∑ t, ∑ c ∈ Finset.univ.erase t, g t c = ∑ t, ∑ c, if t = c then 0 else g t c := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), ite_eq_left rfl, zero_add]
    exact Finset.sum_congr rfl fun c hc => (ite_eq_right (Finset.ne_of_mem_erase hc).symm).symm
  rw [h, h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
  rcases eq_or_ne c t with rfl | hct
  · simp
  · rw [ite_eq_right hct, ite_eq_right hct.symm]

theorem ofReal_inv_cube_mul {l : ℕ} (hl : 1 ≤ l) {Y : ℝ} (hY : 0 ≤ Y) (X : ℝ≥0∞) :
    ENNReal.ofReal ((l:ℝ)^3)⁻¹ * (X * ENNReal.ofReal (Y * (l:ℝ)^3)) = ENNReal.ofReal Y * X := by
  have lpos : (0:ℝ) < (l:ℝ)^3 := pow_pos (by exact_mod_cast hl) 3
  calc _ = ENNReal.ofReal Y * X * (ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ENNReal.ofReal ((l:ℝ)^3)) := by
          rw [ENNReal.ofReal_mul hY]; ring
    _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ lpos.ne', ENNReal.ofReal_one,
            mul_one]

/-- **The count ceiling from the pair domination.** -/
theorem shortCountCeiling_of_domination {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (dom : ShortPairDomination Λ M β) : ShortCountCeiling Λ M β := by
  intro a ha
  obtain ⟨K, hK⟩ := dom (2*a) (by linarith)
  obtain ⟨C, hC, hball⟩ := supercell_ball_fold_measure_le Λ (R := 2*a) (by linarith)
  refine ⟨C.toReal * max K 0, ?_⟩
  filter_upwards [hK] with l hKl hl B U hU
  obtain ⟨k, mk, kK, hk⟩ := hKl hl B
  set S := Λ.supercell l hl
  have mch : Measurable (hardyChartPosition S centredChart) :=
    (measurePreserving_hardyChartPosition S _).measurable
  set E : Set (Cell × Cell) :=
    {p | l • p.1 ∈ U ∧ ‖hardyChartPosition S centredChart (p.1 - p.2)‖ ≤ 2*a}
  have mE : MeasurableSet E :=
    ((by fun_prop : Measurable fun p : Cell × Cell => l • p.1) hU).inter
      (measurableSet_le (mch.comp (by fun_prop : Measurable fun p : Cell × Cell => p.1 - p.2)).norm
        measurable_const)
  set F : Cell × Cell → ℝ≥0∞ := E.indicator 1
  have mF : Measurable F := measurable_one.indicator mE
  have supp (x x' : Cell) (h : 2*a < ‖hardyChartPosition S centredChart (x - x')‖) : F (x, x') = 0 :=
    indicator_of_notMem (fun hm => not_le.mpr h (id hm : l • x ∈ U ∧ _).2) _
  have lhs (t c : Fin (M.q*l^3)) :
      B.configurationLaw ({q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q ≤ 2*a}) =
        ∫⁻ q, F ((q t).1, (q c).1) ∂B.configurationLaw := by
    have hm : Measurable fun q : SectorConfig (M.q*l^3) => ((q t).1, (q c).1) := by fun_prop
    have e : (fun q : SectorConfig (M.q*l^3) => F ((q t).1, (q c).1)) =
        ((fun q : SectorConfig (M.q*l^3) => ((q t).1, (q c).1)) ⁻¹' E).indicator 1 := by
      funext q; rfl
    rw [e, lintegral_indicator_one (hm mE)]
    rfl
  have rhs : (∫⁻ p, F p * k p.2 ∂(cellMeasure S).prod (cellMeasure S)) ≤
      C * cellMeasure Λ U * ENNReal.ofReal (max K 0 * (l:ℝ)^3) := by
    rw [lintegral_prod_symm' (fun p => F p * k p.2) (mF.mul (mk.comp measurable_snd))]
    calc (∫⁻ x', ∫⁻ x, F (x, x') * k (x, x').2 ∂cellMeasure S ∂cellMeasure S)
        = ∫⁻ x', (∫⁻ x, F (x, x') ∂cellMeasure S) * k x' ∂cellMeasure S := by
          refine lintegral_congr fun x' => ?_
          exact lintegral_mul_const (k x') (f := fun x => F (x, x'))
            (mF.comp (by fun_prop : Measurable fun x : Cell => (x, x')))
      _ ≤ ∫⁻ x', C * cellMeasure Λ U * k x' ∂cellMeasure S := by
          refine lintegral_mono fun x' => mul_le_mul_left ?_ _
          have e : (fun x => F (x, x')) = ((fun x => (x, x')) ⁻¹' E).indicator 1 := by
            funext x; rfl
          rw [e, lintegral_indicator_one (mE.preimage (by fun_prop : Measurable fun x : Cell => (x, x')))]
          exact hball l hl x' U hU
      _ = C * cellMeasure Λ U * ∫⁻ x', k x' ∂cellMeasure S := lintegral_const_mul _ mk
      _ ≤ _ := by
          gcongr
          exact kK.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  calc ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin (M.q*l^3), ∑ c ∈ Finset.univ.erase t,
        B.configurationLaw ({q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q ≤ 2*a})
      ≤ ENNReal.ofReal ((l:ℝ)^3)⁻¹ * (C * cellMeasure Λ U * ENNReal.ofReal (max K 0 * (l:ℝ)^3)) := by
        gcongr
        simp only [lhs]
        exact (hk F mF supp).trans rhs
    _ = ENNReal.ofReal (max K 0) * (C * cellMeasure Λ U) := ofReal_inv_cube_mul hl (le_max_right _ _) _
    _ = _ := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]; ring

/-! ## The near-pole mass -/

/-- The inverse-square pole truncated at radius `δ`. -/
def poleKernel (δ : ℝ) (z : Phys) : ℝ≥0∞ :=
  if ‖z‖ < δ then (ENNReal.ofReal ‖z‖)⁻¹ ^ 2 else 0

theorem poleKernel_measurable (δ : ℝ) : Measurable (poleKernel δ) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    ((ENNReal.measurable_ofReal.comp measurable_norm).inv.pow_const 2) measurable_const

theorem poleKernel_smul {δ : ℝ} (hδ : 0 < δ) (u : Phys) :
    poleKernel δ (δ • u) = (ENNReal.ofReal δ)⁻¹ ^ 2 * poleKernel 1 u := by
  unfold poleKernel
  rw [norm_smul, Real.norm_of_nonneg hδ.le]
  by_cases hu : ‖u‖ < 1
  · rw [ite_eq_left ((mul_lt_iff_lt_one_right hδ).mpr hu), ite_eq_left hu, ENNReal.ofReal_mul hδ.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hδ).ne') (Or.inl ENNReal.ofReal_ne_top), mul_pow]
  · rw [ite_eq_right (fun h => hu ((mul_lt_iff_lt_one_right hδ).mp h)), ite_eq_right hu, mul_zero]

/-- Scaling of the pole mass: `∫_{|z| < δ} |z|⁻² dz = δ ∫_{|z| < 1} |z|⁻² dz`. -/
theorem lintegral_poleKernel {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z, poleKernel δ z = ENNReal.ofReal δ * ∫⁻ z, poleKernel 1 z := by
  have hmap := Measure.map_addHaar_smul (volume : Measure Phys) hδ.ne'
  have h1 : ∫⁻ u, poleKernel δ (δ • u) =
      ENNReal.ofReal (|(δ ^ Module.finrank ℝ Phys)⁻¹|) * ∫⁻ z, poleKernel δ z := by
    rw [← lintegral_map (poleKernel_measurable δ) (measurable_const_smul δ), hmap,
      lintegral_smul_measure, smul_eq_mul]
  simp_rw [poleKernel_smul hδ] at h1
  rw [lintegral_const_mul _ (poleKernel_measurable 1), finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.2 (pow_pos hδ 3))] at h1
  set e := ENNReal.ofReal δ
  have e0 : e ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  have et : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : e ^ 3 * e⁻¹ ^ 2 = e := by
    rw [show e ^ 3 * e⁻¹ ^ 2 = e * (e * e⁻¹) ^ 2 by ring, ENNReal.mul_inv_cancel e0 et, one_pow,
      mul_one]
  calc ∫⁻ z, poleKernel δ z
      = ENNReal.ofReal (δ^3) * ENNReal.ofReal ((δ^3)⁻¹) * ∫⁻ z, poleKernel δ z := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos hδ 3).ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal (δ^3) * (e⁻¹ ^ 2 * ∫⁻ z, poleKernel 1 z) := by rw [mul_assoc, ← h1]
    _ = e * ∫⁻ z, poleKernel 1 z := by rw [ENNReal.ofReal_pow hδ.le, ← mul_assoc, key]

theorem lintegral_poleKernel_one_ne_top : ∫⁻ z, poleKernel 1 z ≠ ⊤ := by
  have hle : ∫⁻ z, poleKernel 1 z ≤ poleMass (1/3) := by
    unfold poleMass
    rw [show 3 * (1/3:ℝ) = 1 by norm_num, ← lintegral_indicator measurableSet_closedBall]
    apply lintegral_mono_ae
    have h0 : ∀ᵐ z ∂(volume : Measure Phys), z ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
      exact measure_singleton 0
    filter_upwards [h0] with z hz
    unfold poleKernel
    split_ifs with h
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h.le),
        ENNReal.ofReal_pow (inv_nonneg.2 (norm_nonneg _)),
        ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hz)]
    · exact zero_le
  exact ne_top_of_le_ne_top (poleMass_ne_top _) hle

theorem chart_norm_neg_eq (S : Lattice)
    (inside : closedBall (0:Phys) 1 ⊆ hardyChartRegion S centredChart) {w : Cell}
    (h : ‖hardyChartPosition S centredChart w‖ ≤ 1 ∨ ‖hardyChartPosition S centredChart (-w)‖ ≤ 1) :
    ‖hardyChartPosition S centredChart (-w)‖ = ‖hardyChartPosition S centredChart w‖ := by
  rcases h with h | h
  · exact chart_neg_norm S inside w h
  · have := chart_neg_norm S inside (-w) h
    rw [neg_neg] at this
    exact this.symm

/-- The truncated pole in the chart is even once the unit chart ball is a fundamental piece. -/
theorem poleKernel_chart_neg (S : Lattice)
    (inside : closedBall (0:Phys) 1 ⊆ hardyChartRegion S centredChart) {δ : ℝ} (hδ1 : δ ≤ 1)
    (w : Cell) :
    poleKernel δ (hardyChartPosition S centredChart (-w)) =
      poleKernel δ (hardyChartPosition S centredChart w) := by
  by_cases h : ‖hardyChartPosition S centredChart w‖ ≤ 1 ∨
      ‖hardyChartPosition S centredChart (-w)‖ ≤ 1
  · unfold poleKernel; rw [chart_norm_neg_eq S inside h]
  · push Not at h
    unfold poleKernel
    rw [ite_eq_right (not_lt.mpr (by linarith [h.2])), ite_eq_right (not_lt.mpr (by linarith [h.1]))]

/-- The pole mass of a supercell chart: `∫ 1{|ch w| < δ} |ch w|⁻² dw ≤ δ C₁`. -/
theorem lintegral_poleKernel_chart_le (S : Lattice) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ w, poleKernel δ (hardyChartPosition S centredChart w) ∂cellMeasure S ≤
      ENNReal.ofReal δ * ∫⁻ z, poleKernel 1 z := by
  rw [(measurePreserving_hardyChartPosition S centredChart).lintegral_comp (poleKernel_measurable δ),
    ← lintegral_poleKernel hδ]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- **The near-pole mass from the pair domination.** -/
theorem shortNearPoleMass_of_domination {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ}
    (dom : ShortPairDomination Λ M β) : ShortNearPoleMass Λ M β := by
  obtain ⟨K, hK⟩ := dom 1 one_pos
  obtain ⟨l₀, h₀⟩ := eventual_collision_chart Λ (R := 1) zero_le_one
  set C₁ : ℝ≥0∞ := ∫⁻ z, poleKernel 1 z
  have hC₁ : C₁ ≠ ⊤ := lintegral_poleKernel_one_ne_top
  refine ⟨C₁.toReal * max K 0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop l₀] with l hKl hll hl B
  obtain ⟨kS, mk, kK, hk⟩ := hKl hl B
  set S := Λ.supercell l hl
  have inside : closedBall (0:Phys) 1 ⊆ hardyChartRegion S centredChart := h₀ l hll hl
  have mch : Measurable (hardyChartPosition S centredChart) :=
    (measurePreserving_hardyChartPosition S _).measurable
  have mfold : Measurable fun x : Cell => l • x := by fun_prop
  -- the folded partner density
  set ν : Measure Cell := ((cellMeasure S).withDensity kS).map (fun x : Cell => l • x)
  have νU (U : Set Cell) (hU : MeasurableSet U) :
      ν U = ∫⁻ x, U.indicator 1 (l • x) * kS x ∂cellMeasure S := by
    rw [Measure.map_apply mfold hU, withDensity_apply _ (mfold hU), ← lintegral_indicator (mfold hU)]
    refine lintegral_congr fun x => ?_
    by_cases hx : l • x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ (fun x : Cell => l • x) ⁻¹' U from hx),
        Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (show x ∉ (fun x : Cell => l • x) ⁻¹' U from hx), zero_mul]
  have kfin : (∫⁻ x, kS x ∂cellMeasure S) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top kK
  have νuniv : ν univ = ∫⁻ x, kS x ∂cellMeasure S := by
    rw [νU univ MeasurableSet.univ]
    refine lintegral_congr fun x => ?_
    rw [indicator_of_mem (mem_univ _), Pi.one_apply, one_mul]
  have : IsFiniteMeasure ν := ⟨by rw [νuniv]; exact kfin.lt_top⟩
  have hac : ν ≪ cellMeasure Λ := Measure.AbsolutelyContinuous.mk fun A hA h0 => by
    have hμ : μcell A = 0 := by
      rw [cellMeasure_apply] at h0
      exact (mul_eq_zero.mp h0).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (vol_pos Λ))
    have hpre : cellMeasure S ((fun x : Cell => l • x) ⁻¹' A) = 0 := by
      rw [cellMeasure_apply, (cellFold_preserving l hl).measure_preimage hA.nullMeasurableSet, hμ,
        mul_zero]
    rw [Measure.map_apply mfold hA]
    exact withDensity_absolutelyContinuous _ _ hpre
  set k : Cell → ℝ≥0∞ := fun y => ENNReal.ofReal ((l:ℝ)^3)⁻¹ * C₁ * ν.rnDeriv (cellMeasure Λ) y
  have mkf : Measurable k := measurable_const.mul (Measure.measurable_rnDeriv _ _)
  have kU (U : Set Cell) (hU : MeasurableSet U) :
      ∫⁻ y in U, k y ∂cellMeasure Λ = ENNReal.ofReal ((l:ℝ)^3)⁻¹ * C₁ * ν U := by
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), Measure.setLIntegral_rnDeriv' hac hU]
  refine ⟨k, mkf, ?_, fun δ hδ hδ1 U hU => ?_⟩
  · -- the mass
    rw [← setLIntegral_univ, kU univ MeasurableSet.univ, νuniv]
    calc ENNReal.ofReal ((l:ℝ)^3)⁻¹ * C₁ * ∫⁻ x, kS x ∂cellMeasure S
        ≤ ENNReal.ofReal ((l:ℝ)^3)⁻¹ * (C₁ * ENNReal.ofReal (max K 0 * (l:ℝ)^3)) := by
          rw [mul_assoc]
          gcongr
          exact kK.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
      _ = ENNReal.ofReal (max K 0) * C₁ := ofReal_inv_cube_mul hl (le_max_right _ _) _
      _ = _ := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC₁]; ring
  -- the pole bound
  set φ : Cell → ℝ≥0∞ := fun w => poleKernel δ (hardyChartPosition S centredChart w)
  have mφ : Measurable φ := (poleKernel_measurable δ).comp mch
  set F : Cell × Cell → ℝ≥0∞ := fun p => U.indicator 1 (l • p.2) * φ (p.1 - p.2)
  have mF : Measurable F :=
    ((measurable_one.indicator hU).comp (mfold.comp measurable_snd)).mul
      (mφ.comp (by fun_prop : Measurable fun p : Cell × Cell => p.1 - p.2))
  have supp (x x' : Cell) (h : 1 < ‖hardyChartPosition S centredChart (x - x')‖) : F (x, x') = 0 := by
    simp only [F, φ, poleKernel]
    rw [ite_eq_right (not_lt.mpr (by linarith)), mul_zero]
  have term (t c : Fin (M.q*l^3)) :
      (∫⁻ q in {q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q < δ},
        (ENNReal.ofReal (shortPairDist S t c q))⁻¹ ^ 2 ∂B.configurationLaw) =
        ∫⁻ q, F ((q c).1, (q t).1) ∂B.configurationLaw := by
    have hE : MeasurableSet ({q : SectorConfig (M.q*l^3) | l • (q t).1 ∈ U} ∩
        {q | shortPairDist S t c q < δ}) :=
      ((by fun_prop : Measurable fun q : SectorConfig (M.q*l^3) => l • (q t).1) hU).inter
        (measurableSet_lt (shortPairDist_measurable S t c) measurable_const)
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun q => ?_
    simp only [F, φ]
    rw [← poleKernel_chart_neg S inside hδ1, neg_sub]
    simp only [poleKernel, shortPairDist]
    by_cases hU' : l • (q t).1 ∈ U <;>
      by_cases hd : ‖hardyChartPosition S centredChart ((q t).1 - (q c).1)‖ < δ <;>
      simp [hU', hd]
  have rhs : (∫⁻ p, F p * kS p.2 ∂(cellMeasure S).prod (cellMeasure S)) ≤
      ν U * (ENNReal.ofReal δ * C₁) := by
    rw [lintegral_prod_symm' (fun p => F p * kS p.2) (mF.mul (mk.comp measurable_snd))]
    calc (∫⁻ x', ∫⁻ x, F (x, x') * kS (x, x').2 ∂cellMeasure S ∂cellMeasure S)
        = ∫⁻ x', (U.indicator 1 (l • x') * kS x') * ∫⁻ x, φ x ∂cellMeasure S ∂cellMeasure S := by
          refine lintegral_congr fun x' => ?_
          rw [← lintegral_sub_right_eq_self φ x',
            ← lintegral_const_mul (U.indicator 1 (l • x') * kS x') (f := fun x => φ (x - x'))
              (mφ.comp (by fun_prop : Measurable fun x : Cell => x - x'))]
          refine lintegral_congr fun x => ?_
          simp only [F]; ring
      _ ≤ ∫⁻ x', (U.indicator 1 (l • x') * kS x') * (ENNReal.ofReal δ * C₁) ∂cellMeasure S :=
          lintegral_mono fun x' => by gcongr; exact lintegral_poleKernel_chart_le S hδ
      _ = ν U * (ENNReal.ofReal δ * C₁) := by
          rw [lintegral_mul_const (ENNReal.ofReal δ * C₁) (f := fun x' => U.indicator 1 (l • x') * kS x')
            (((measurable_one.indicator hU).comp mfold).mul mk), νU U hU]
  calc ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin (M.q*l^3), ∑ c ∈ Finset.univ.erase t,
        ∫⁻ q in {q | l • (q t).1 ∈ U} ∩ {q | shortPairDist S t c q < δ},
          (ENNReal.ofReal (shortPairDist S t c q))⁻¹ ^ 2 ∂B.configurationLaw
      = ENNReal.ofReal ((l:ℝ)^3)⁻¹ * ∑ t : Fin (M.q*l^3), ∑ c ∈ Finset.univ.erase t,
          ∫⁻ q, F ((q t).1, (q c).1) ∂B.configurationLaw := by
        simp only [term]
        rw [sum_erase_swap (fun t c => ∫⁻ q, F ((q c).1, (q t).1) ∂B.configurationLaw)]
    _ ≤ ENNReal.ofReal ((l:ℝ)^3)⁻¹ * (ν U * (ENNReal.ofReal δ * C₁)) := by
        gcongr
        exact (hk F mF supp).trans rhs
    _ = ENNReal.ofReal δ * ∫⁻ y in U, k y ∂cellMeasure Λ := by rw [kU U hU]; ring

end ThermalCrystals.PhysicalBoundary
