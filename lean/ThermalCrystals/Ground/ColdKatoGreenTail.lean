import ThermalCrystals.SharedCountCalibratedCoulombIntegrable
import ThermalCrystals.GibbsNonvacuity.CoulombKato
import ThermalCrystals.PhysicalSmearChoice
import ThermalCrystals.Uniqueness.KatoPolynomial

/-! # Green row bounds for the high-potential tail of a periodic Kato potential

A bounded remainder and a truncated Newton kernel control the absolute periodic
Green function. Unfolding the truncated kernel recovers the defining physical
Kato integral, with the cell volume accounting for Haar normalization. -/

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
namespace ThermalCrystals.Ground
open PhysicalBoundary

private instance : μcell.IsAddHaarMeasure := by unfold μcell; infer_instance
private instance : μcell.IsNegInvariant := ⟨(measurePreserving_pi (fun _ : Fin 3 => AddCircle.haarAddCircle)
  (fun _ => AddCircle.haarAddCircle) (fun _ => Measure.measurePreserving_neg
    (AddCircle.haarAddCircle : Measure UnitAddCircle))).map_eq⟩

/-- For any fixed truncation radius the periodic Newton singularity has a bounded
remainder, in the one-sided estimate required for the absolute Green kernel. -/
theorem green_abs_le_periodized_trunc {L : Lattice} {G : Cell → ℝ} (hG : IsPeriodicGreen L G)
    {r : ℝ} (hr : 0 < r) :
    ∃ B ≥ (0 : ℝ), ∀ᵐ θ ∂μcell, |G θ| ≤ B + greenPeriodize L (truncCoulomb r) θ := by
  obtain ⟨η, hη⟩ := small_green_smear hr
  let W := fun θ => greenPhysicalConvolution L G (greenPeriodize L η.profile) θ -
    pointShortMass η.profile / L.vol
  have hc : Continuous W := (greenPhysicalConvolution_continuous L hG.1
    (greenPeriodize_continuous L hη.smooth hη.hasCompactSupport')).sub continuous_const
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ θ, |W θ| ≤ B := fun θ => by simpa only [Real.norm_eq_abs] using hB θ (mem_univ _)
  refine ⟨max B |G 0|, (abs_nonneg _).trans (le_max_right _ _), ?_⟩
  filter_upwards [green_point_split newtonEnclosedMassLaw euclidean_newton_poisson hη hG] with θ hθ
  by_cases h0 : θ = 0
  · subst θ
    exact (le_max_right B _).trans (le_add_of_nonneg_right (tsum_nonneg fun _ => truncCoulomb_nonneg _ _))
  have nn := greenPeriodize_nonneg (Λ := L) (fun y hy => (pointShort_bounds newtonEnclosedMassLaw hη hy).1) h0
  have top := greenPeriodize_pointShort_le_truncCoulomb L hη (le_refl r) θ
  have h : G θ = W θ + greenPeriodize L (pointShort η.profile) θ := by
    rw [hθ]
    dsimp [W]
    ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add ((hb θ).trans (le_max_left _ _)) (by simpa only [abs_of_nonneg nn] using top))

/-- The ordinary mass of the absolute tail tends to zero. -/
theorem integral_high_tail_tendsto {w : Cell → ℝ} (hw : Integrable w μcell) :
    Tendsto (fun k : ℕ => ∫ x, (if (k : ℝ) < |w x| then |w x| else 0) ∂μcell) atTop (𝓝 0) := by
  have tail' (w' : Cell → ℝ) (hm : Measurable w') (hi : Integrable w' μcell) :
      Tendsto (fun k : ℕ => ∫ x, (if (k : ℝ) < |w' x| then |w' x| else 0) ∂μcell) atTop (𝓝 0) := by
    convert tendsto_integral_of_dominated_convergence (fun x => |w' x|)
      (F := fun k : ℕ => fun x => if (k : ℝ) < |w' x| then |w' x| else 0)
      (f := fun _ => 0) (fun _ => (Measurable.ite (measurableSet_lt measurable_const hm.abs)
        hm.abs measurable_const).aestronglyMeasurable) hi.abs
      (fun k => .of_forall fun x => by split_ifs <;> simp)
      (.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop ⌈|w' x|⌉₊] with k hk
        rw [ite_eq_right (not_lt.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hk)))]) using 1
    simp
  have h := hw.aestronglyMeasurable
  have e := h.ae_eq_mk
  apply (tail' (h.mk w) h.stronglyMeasurable_mk.measurable (hw.congr e)).congr'
  exact .of_forall fun n => integral_congr_ae (e.mono fun x hx => by dsimp only; rw [hx])

private theorem lift_sub (L : Lattice) (p q : Phys) :
    L.lift id (p - q) = L.lift id p - L.lift id q := by
  change toCell (toCoord L (p - q)) = toCell (toCoord L p) - toCell (toCoord L q)
  have h : toCoord L (p - q) = toCoord L p - toCoord L q := by
    simp only [toCoord]
    rw [← Matrix.mulVec_sub]
    rfl
  rw [h]
  funext i
  simp [toCell]

open private greenTileRep greenTileRep_measurePreserving greenPeriodize_finset from ThermalCrystals.GreenSmearing

/-- Unfold the periodization in the lower integral, allowing any unbounded
weight whose physical pairing is integrable. -/
private theorem trunc_pairing (L : Lattice) (r : ℝ) {g : Cell → ℝ}
    (hg : ∀ θ, 0 ≤ g θ) (hi : Integrable (fun x => truncCoulomb r x * L.lift g x) volume) :
    (ENNReal.ofReal L.vol) *
      (∫⁻ θ, ENNReal.ofReal (greenPeriodize L (truncCoulomb r) θ * g θ) ∂μcell) =
      ∫⁻ x, ENNReal.ofReal (truncCoulomb r x * L.lift g x) := by
  let f := truncCoulomb r
  have hn (θ : Cell) : 0 ≤ greenPeriodize L f θ := tsum_nonneg fun _ => truncCoulomb_nonneg _ _
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Phys) r) (truncCoulomb_support r)
  let ν := ENNReal.ofReal L.vol • μcell
  obtain ⟨K, _, hK⟩ := greenPeriodize_finset L hc
  have integ (j : Fin 3 → ℤ) : Integrable (fun θ => f (greenTileRep L j θ) * g θ) ν := by
    have hj := (greenTileRep_measurePreserving L j).integrable_comp_of_integrable
      (hi.integrableOn (s := fromCoord L '' cellCube j))
    convert hj using 1
    funext θ
    let e := UnitAddTorus.measurableEquivPiIoc (fun i => (j i : ℝ))
    have he : L.lift id (greenTileRep L j θ) = θ := by
      change (fun i => (toCoord L (fromCoord L (e θ).val) i : UnitAddCircle)) = θ
      rw [toCoord_fromCoord]
      exact (UnitAddTorus.coe_symm_measurableEquivPiIoc_apply _ (e θ)).symm.trans (e.symm_apply_apply θ)
    exact congrArg (fun z => f (greenTileRep L j θ) * g z) he.symm
  have ih : Integrable (fun θ => greenPeriodize L f θ * g θ) ν := by
    simpa only [hK, Finset.sum_mul] using
      (integrable_finsetSum K (fun j _ => integ j))
  have eq := greenPeriodize_pairing L (g := g) hc hi
  have measure : (∫⁻ θ, ENNReal.ofReal (greenPeriodize L f θ * g θ) ∂ν) =
      ENNReal.ofReal L.vol * ∫⁻ θ, ENNReal.ofReal (greenPeriodize L f θ * g θ) ∂μcell := by
    rw [show ν = ENNReal.ofReal L.vol • μcell from rfl, lintegral_smul_measure]; rfl
  rw [← measure, ← ofReal_integral_eq_lintegral_ofReal ih
      (.of_forall fun θ => mul_nonneg (hn θ) (hg θ)),
    ← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun x => mul_nonneg (truncCoulomb_nonneg _ _) (hg _))]
  exact congrArg ENNReal.ofReal eq

/-- Multiplication by a truncated, periodized Coulomb kernel transfers the original
ball modulus without a covering constant. Haar probability introduces just L.vol. -/
theorem kato_periodized_trunc_row (L : Lattice) {w : Cell → ℝ} (hm : Measurable w)
    {r ε : ℝ} (ballBound : ∀ x : Phys, ∫⁻ y in ball x r, ENNReal.ofReal
      (|L.lift w y| / dist x y) ≤ ENNReal.ofReal ε) (z : Cell) :
    ENNReal.ofReal L.vol * (∫⁻ y, ENNReal.ofReal
      (greenPeriodize L (truncCoulomb r) (z - y) * |w y|) ∂μcell) ≤ ENNReal.ofReal ε := by
  obtain ⟨v, hv⟩ := toCell_surjective z
  let p := fromCoord L v
  have hp : L.lift id p = z := by
    change toCell (toCoord L (fromCoord L v)) = z
    rwa [toCoord_fromCoord]
  let g (θ : Cell) := |w (z - θ)|
  have shift (x : Phys) : L.lift g x = |L.lift w (p - x)| := by
    change |w (z - L.lift id x)| = |w (L.lift id (p - x))|
    rw [lift_sub, hp]
  have geom : (∫⁻ x, ENNReal.ofReal (truncCoulomb r x * L.lift g x)) ≤ ENNReal.ofReal ε := by
    rw [← lintegral_sub_left_eq_self (μ := volume) _ p]
    apply le_trans _ (ballBound p)
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_mono
    intro y
    dsimp only
    rw [shift, sub_sub_cancel]
    by_cases hy : y ∈ ball p r
    · have hh : ‖p - y‖ < r := by simpa only [mem_ball, dist_comm y p, dist_eq_norm] using hy
      simp [hy, truncCoulomb, hh, dist_eq_norm, div_eq_mul_inv, mul_comm]
    · have hh : ¬ ‖p - y‖ < r := by simpa only [mem_ball, dist_comm y p, dist_eq_norm] using hy
      simp [hy, truncCoulomb, hh]
  have htm : Measurable (truncCoulomb r) :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_norm.inv measurable_const
  have im : Measurable (fun x : Phys => L.lift g x) :=
    (hm.comp (measurable_const.sub measurable_id)).abs.comp (measurable_liftId L)
  have hi := (lintegral_ofReal_ne_top_iff_integrable (htm.mul im).aestronglyMeasurable
    (.of_forall fun x => mul_nonneg (truncCoulomb_nonneg _ _) (abs_nonneg _))).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top geom)
  rw [← trunc_pairing L r (g := g) (fun _ => abs_nonneg _) hi] at geom
  convert geom using 2
  rw [← lintegral_sub_left_eq_self (μ := μcell) (fun y => ENNReal.ofReal
    (greenPeriodize L (truncCoulomb r) y * g y)) z]
  simp [g]

/-- The part of the potential strictly above a fixed threshold. -/
def katoHighTail (w : Cell → ℝ) (T : ℝ) (y : Cell) : ℝ :=
  if T < |w y| then |w y| else 0

private theorem kato_green_high_tail_measurable {L : Lattice} {G w : Cell → ℝ}
    (hG : IsPeriodicGreen L G) (hw : Kato L w) (mw : Measurable w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ≥ (0 : ℝ), (∫⁻ y, ENNReal.ofReal (katoHighTail w T y) ∂μcell) ≤ ENNReal.ofReal δ ∧
      ∀ z : Cell, (∫⁻ y, ENNReal.ofReal (|G (z - y)| * katoHighTail w T y) ∂μcell) ≤ ENNReal.ofReal δ := by
  obtain ⟨r, hr, near⟩ := hw.2 (L.vol * (δ / 2)) (mul_pos (vol_pos L) (half_pos hδ))
  obtain ⟨B, hB, point⟩ := green_abs_le_periodized_trunc hG hr
  let c := δ / (2 * (B + 1))
  have hc : 0 < c := div_pos hδ (by positivity)
  have decomp : (B + 1) * c = δ / 2 := by
    dsimp [c]
    field_simp [show B + 1 ≠ 0 by positivity]
  have hcsmall : c ≤ δ := by nlinarith [mul_nonneg hB hc.le]
  have hi := Uniqueness.kato_integrable L hw
  obtain ⟨n, hn⟩ := ((integral_high_tail_tendsto hi).eventually (gt_mem_nhds hc)).exists
  let V := katoHighTail w n
  have v0 (y) : 0 ≤ V y := by dsimp only [V, katoHighTail]; split_ifs <;> positivity
  have vle (y) : V y ≤ |w y| := by dsimp only [V, katoHighTail]; split_ifs <;> simp
  have vm : Measurable V := Measurable.ite (measurableSet_lt measurable_const mw.abs) mw.abs measurable_const
  have vi : Integrable V μcell := hi.abs.mono' vm.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_of_nonneg (v0 y)]; exact vle y)
  have mass : (∫⁻ y, ENNReal.ofReal (V y) ∂μcell) ≤ ENNReal.ofReal c := by
    rw [← ofReal_integral_eq_lintegral_ofReal vi (.of_forall v0)]
    apply ENNReal.ofReal_le_ofReal
    exact hn.le
  refine ⟨n, Nat.cast_nonneg _, mass.trans (ENNReal.ofReal_le_ofReal hcsmall), ?_⟩
  intro z
  let K := greenPeriodize L (truncCoulomb r)
  have kn (θ) : 0 ≤ K θ := tsum_nonneg fun _ => truncCoulomb_nonneg _ _
  have hz : ∀ᵐ y ∂μcell, |G (z - y)| ≤ B + K (z - y) :=
    (Measure.measurePreserving_sub_left μcell z).quasiMeasurePreserving.ae point
  have pole := kato_periodized_trunc_row L mw near z
  rw [ENNReal.ofReal_mul (vol_pos L).le] at pole
  have boundNear := (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (vol_pos L)).ne' ENNReal.ofReal_ne_top).mp pole
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal B * ENNReal.ofReal (V y) + ENNReal.ofReal (K (z - y) * |w y|) ∂μcell := by
      apply lintegral_mono_ae
      filter_upwards [hz] with y hy
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (mul_nonneg hB (v0 y))
        (mul_nonneg (kn _) (abs_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      calc
        |G (z - y)| * V y ≤ (B + K (z - y)) * V y := mul_le_mul_of_nonneg_right hy (v0 y)
        _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (vle y) (kn _))
    _ = ENNReal.ofReal B * (∫⁻ y, ENNReal.ofReal (V y) ∂μcell) +
          (∫⁻ y, ENNReal.ofReal (K (z - y) * |w y|) ∂μcell) := by
      rw [lintegral_add_left (f := fun y => ENNReal.ofReal B * ENNReal.ofReal (V y))
        (measurable_const.mul vm.ennreal_ofReal), lintegral_const_mul _ vm.ennreal_ofReal]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal c + ENNReal.ofReal (δ / 2) :=
      add_le_add (mul_le_mul_right mass _) boundNear
    _ ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add (mul_nonneg hB hc.le) (half_pos hδ).le]
      apply ENNReal.ofReal_le_ofReal
      nlinarith

/-- The physical Kato modulus uniformly controls the Green pairing with the
high-potential tail. One threshold controls both its mass and every torus centre. -/
theorem kato_green_high_tail {L : Lattice} {G w : Cell → ℝ}
    (hG : IsPeriodicGreen L G) (hw : Kato L w) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ≥ (0 : ℝ), (∫⁻ y, ENNReal.ofReal (katoHighTail w T y) ∂μcell) ≤ ENNReal.ofReal δ ∧
      ∀ z : Cell, (∫⁻ y, ENNReal.ofReal (|G (z - y)| * katoHighTail w T y) ∂μcell) ≤ ENNReal.ofReal δ := by
  let w' := hw.1.mk w
  have e : w =ᵐ[μcell] w' := hw.1.ae_eq_mk
  obtain ⟨T, hT, mass, row⟩ := kato_green_high_tail_measurable hG (Uniqueness.kato_ae_transfer L hw e)
    hw.1.stronglyMeasurable_mk.measurable hδ
  refine ⟨T, hT, ?_, fun z => ?_⟩
  · exact (lintegral_congr_ae (e.mono fun y hy => by dsimp [katoHighTail]; rw [hy])).trans_le mass
  · exact (lintegral_congr_ae (e.mono fun y hy => by dsimp [katoHighTail]; rw [hy])).trans_le (row z)

/-- One measurable, exactly even Green representative works simultaneously for
all Kato potentials and all target sizes. -/
theorem exists_kato_green_high_tail (L : Lattice) :
    ∃ G : Cell → ℝ, IsPeriodicGreen L G ∧ MemLp G 2 μcell ∧ Measurable G ∧
      (∀ θ, G (-θ) = G θ) ∧ ∀ {w : Cell → ℝ}, Kato L w → ∀ {δ : ℝ}, 0 < δ →
      ∃ T ≥ (0 : ℝ), (∫⁻ y, ENNReal.ofReal (katoHighTail w T y) ∂μcell) ≤ ENNReal.ofReal δ ∧
        ∀ z : Cell, (∫⁻ y, ENNReal.ofReal (|G (z - y)| * katoHighTail w T y) ∂μcell) ≤ ENNReal.ofReal δ := by
  obtain ⟨G, hG, h2, hm, heven⟩ := GibbsNonvacuity.exists_even_green_measurable L
  exact ⟨G, hG, h2, hm, heven, fun {_} hw {_} hδ => kato_green_high_tail hG hw hδ⟩

end ThermalCrystals.Ground
