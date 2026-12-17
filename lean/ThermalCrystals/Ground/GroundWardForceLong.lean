import ThermalCrystals.Ground.GroundWardForceShort
import ThermalCrystals.Ground.GroundFieldBudget

/-!
# The long pair force of a ground ensemble from its collar field energy

Ground twin of the warm files `SharedWardFoldedForce` (`folded_mark_force_three_halves`),
`SharedWardGibbsLongField` (`restoredField_spatial`), `SharedWardPatchAverage`,
`SharedWardLongWindow`, `SharedWardLongMoment`, `SharedWardIntensiveLongForce` and
`SharedWardLongPairForce`. Expectations are taken in the ground law `E.configurationLaw` and
level sums use the ground weights. The restored field mark, its continuity and its pointwise
patch bound, the full smear chart, the Ward row of the doubly smeared pair energy on one
column (`GibbsCell.long_electronic_current`) and the count comparison
`smearWindowCount_le_ball` are state-agnostic and are applied to `E.cell` unchanged.

* `ground_intensive_restored_force`: ground twin of `intensive_restored_force`; its collar
  premise is `GroundUniformCollarEnergy` (module `GroundFieldBudget`).
* `groundUniformLongPairForce_of_collar`: ground twin of `uniformLongPairForce_of_collar`.
-/

noncomputable section
open MeasureTheory Set Filter Complex Metric ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace ThermalCrystals.Ground
open PhysicalBoundary SharedWard

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
local notation "Nₑ" => M.q*l^3
local notation "Mark" => Fin Nₑ → SectorConfig Nₑ → Phys
local notation "p₀" => ENNReal.ofReal (3/2:ℝ)
local instance groundWardForceLong_haar : μcell.IsAddHaarMeasure := by
  unfold μcell; infer_instance
/-! ## The spatial force density of a folded marked law -/

/-- Abstract form of the disintegration step: a finite joint law on `Cell × Phys` whose first
marginal has a bounded density carries a spatial force density in `L^(3/2)`. -/
private theorem mark_force_three_halves_aux {η : Measure (Cell × Phys)} [IsFiniteMeasure η]
    {ν : Measure Cell} {ρ : Cell → ℝ≥0} {H : ℝ≥0}
    (mρ : Measurable ρ) (hc : ∀ᵐ x ∂ν, ρ x ≤ H)
    (hmarg : η.fst = ν.withDensity fun x => (ρ x:ℝ≥0∞))
    (one : Integrable (fun z : Cell × Phys => z.2) η)
    (pow : Integrable (fun z : Cell × Phys => ‖z.2‖^(3/2:ℝ)) η) :
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) ν ∧
      (∀ U, MeasurableSet U → (∫ x in U, F x ∂ν) = ∫ z in U ×ˢ univ, z.2 ∂η) ∧
      (∫ x, ‖F x‖^(3/2:ℝ) ∂ν) ≤ Real.sqrt H * ∫ z, ‖z.2‖^(3/2:ℝ) ∂η := by
  have force := SharedWard.longForceDensity_three_halves (mark:=fun v : Phys => v)
    mρ hc hmarg stronglyMeasurable_id one pow
  exact ⟨_, force.1, fun U hU => longForceDensity_pairing mρ hmarg one hU, force.2⟩

/-- The signed spatial force of a folded marked law of the ground ensemble: it is identified
on every measurable window, and its `3/2` cost is the folded tag expectation times the square
root of the density ceiling (ground twin of `GibbsCell.folded_mark_force_three_halves`). -/
theorem GroundCell.folded_mark_force_three_halves (E : GroundCell M l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) E.configurationLaw)
    (mh : ∀ i, Integrable (fun x => ‖mark i x‖^(3/2:ℝ)) E.configurationLaw)
    {H : ℝ≥0} (cap : ∀ᵐ x ∂cellMeasure Λ, E.primitiveDensity x ≤ (H:ℝ)) :
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∀ U, MeasurableSet U → (∫ x in U, F x ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw mark) ∧
      (∫ x, ‖F x‖^(3/2:ℝ) ∂cellMeasure Λ) ≤
        Real.sqrt H * (((l:ℝ)^3)⁻¹ * ∑ i : Fin Nₑ, ∫ x, ‖mark i x‖^(3/2:ℝ) ∂E.configurationLaw) := by
  have mρ : Measurable fun x : Cell => (E.primitiveDensity x).toNNReal :=
    E.measurable_primitiveDensity.real_toNNReal
  have hmarg : (E.foldedMarkLaw mark).fst = (cellMeasure Λ).withDensity
      fun x => (((E.primitiveDensity x).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    (E.foldedMarkLaw_fst hm).trans E.primitiveDensity_represents
  have hc : ∀ᵐ x ∂cellMeasure Λ, (E.primitiveDensity x).toNNReal ≤ H :=
    cap.mono (fun x hx => Real.toNNReal_le_iff_le_coe.mpr hx)
  have one := E.foldedMarkLaw_observable hm (f:=fun z => z.2) measurable_snd.stronglyMeasurable mi
  have pow := E.foldedMarkLaw_observable hm (f:=fun z => ‖z.2‖^(3/2:ℝ))
    ((continuous_snd.norm.rpow_const fun _ => Or.inr (by norm_num)).stronglyMeasurable) mh
  obtain ⟨F, hF, pair, bound⟩ := mark_force_three_halves_aux mρ hc hmarg one.1 pow.1
  refine ⟨F, hF, pair, bound.trans_eq ?_⟩
  rw [pow.2, smul_eq_mul]

/-- Spatial disintegration of the restored field in the ground law (ground twin of
`GibbsCell.restoredField_spatial`). -/
theorem GroundCell.restoredField_spatial (E : GroundCell M l hl) (η : NeutralSmear)
    {H : ℝ≥0} (cap : ∀ᵐ x ∂cellMeasure Λ, E.primitiveDensity x ≤ (H:ℝ)) :
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∀ U, MeasurableSet U → (∫ x in U, F x ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw (E.cell.restoredFieldMark η)) ∧
      (∫ x, ‖F x‖^(3/2:ℝ) ∂cellMeasure Λ) ≤ Real.sqrt H *
        (((l:ℝ)^3)⁻¹ * ∑ i : Fin Nₑ, ∫ x, ‖E.cell.restoredFieldMark η i x‖^(3/2:ℝ) ∂E.configurationLaw) := by
  have c := E.cell.continuous_restoredFieldMark η
  apply E.folded_mark_force_three_halves (fun i => (c i).measurable)
    (fun i => (c i).integrable_of_hasCompactSupport (.of_compactSpace _)) _ cap
  intro i
  exact ((c i).norm.rpow_const fun _ => Or.inr (by norm_num)).integrable_of_hasCompactSupport (.of_compactSpace _)

/-! ## Averaging a window over its centers -/

/-- A normalized window recovers the extensive marked moment from the local ground
expectations, including at torus seams (ground twin of `GibbsCell.patch_average`). -/
theorem GroundCell.patch_average (E : GroundCell M l hl) (η : NeutralSmear)
    (h : Fin Nₑ → C(SectorConfig Nₑ,ℝ)) :
    let S := Λ.supercell l hl
    let W := periodizedSmear S η.profile
    (∫ p, ∫ x, ∑ i, W (p-(x i).1)*h i x ∂E.configurationLaw ∂cellMeasure S) =
      ∑ i, ∫ x, h i x ∂E.configurationLaw := by
  intro S W
  have cw : Continuous W := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have unit (θ : Cell) : (∫ p, W (p-θ) ∂cellMeasure S) = 1 := by
    have mass := (periodizedSmear_mass S η.smooth η.compact).trans η.mass
    rw [cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos S).le,smul_eq_mul] at mass ⊢
    rwa [integral_sub_right_eq_self]
  have joint : Continuous (fun z : Cell × SectorConfig Nₑ => ∑ i, W (z.1-(z.2 i).1)*h i z.2) :=
    continuous_finsetSum _ fun i _ => (cw.comp (continuous_fst.sub
      (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))).mul ((h i).continuous.comp continuous_snd)
  rw [integral_integral_swap (f:=fun p (x : SectorConfig Nₑ) => ∑ i, W (p-(x i).1)*h i x)
    (joint.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have one (x : SectorConfig Nₑ) :
      (∫ p, ∑ i, W (p-(x i).1)*h i x ∂cellMeasure S) = ∑ i, h i x := by
    have hi (i : Fin Nₑ) : Integrable (fun p : Cell => W (p-(x i).1)*h i x) (cellMeasure S) :=
      ((cw.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_mul_const,unit,one_mul]
  simp_rw [one]
  exact integral_finsetSum _ (fun i _ => (h i).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- A bound valid on every translated center costs precisely one physical primitive volume
in the intensive ground moment (ground twin of `GibbsCell.patch_moment_bound`). -/
theorem GroundCell.patch_moment_bound (E : GroundCell M l hl) (η : NeutralSmear)
    (h : Fin Nₑ → C(SectorConfig Nₑ,ℝ)) {K : ℝ}
    (localBound : ∀ p, (∫ x, ∑ i, periodizedSmear (Λ.supercell l hl) η.profile
      (p-(x i).1)*h i x ∂E.configurationLaw) ≤ K) :
    ((l:ℝ)^3)⁻¹ * (∑ i, ∫ x, h i x ∂E.configurationLaw) ≤ Λ.vol*K := by
  let S := Λ.supercell l hl
  let W := periodizedSmear S η.profile
  let g (p : Cell) := ∫ x, ∑ i, W (p-(x i).1)*h i x ∂E.configurationLaw
  have cw : Continuous W := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have cj : Continuous (fun z : Cell × SectorConfig Nₑ => ∑ i, W (z.1-(z.2 i).1)*h i z.2) :=
    continuous_finsetSum _ fun i _ => (cw.comp (continuous_fst.sub
      (continuous_fst.comp ((continuous_apply i).comp continuous_snd)))).mul ((h i).continuous.comp continuous_snd)
  have cg : Continuous g := by
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ:=E.configurationLaw)
        (f:=fun p (x : SectorConfig Nₑ) => ∑ i, W (p-(x i).1)*h i x) cj isCompact_univ)
  have hb := integral_mono (μ:=cellMeasure S) (cg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const K) localBound
  have avg := E.patch_average η h
  change (∫ p, g p ∂cellMeasure S) = _ at avg
  rw [avg,cellMeasure,integral_smul_measure,ENNReal.toReal_ofReal (vol_pos S).le] at hb
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hb
  have hl' : (0:ℝ)<l := by exact_mod_cast (show 0<l by omega)
  apply (inv_mul_le_iff₀ (pow_pos hl' 3)).mpr
  simpa only [S,supercell_volume,mul_assoc] using hb

/-! ## The local moment of the restored field mark -/

/-- The windowed `3/2` moment of the restored field mark costs a fourth moment of the smooth
window count and the field energy on one padded patch, both in the ground law (ground twin of
`GibbsCell.restoredFieldMark_local_moment`). -/
theorem GroundCell.restoredFieldMark_local_moment (E : GroundCell M l hl) (η : NeutralSmear)
    {a : ℝ} (hη : GreenSmear a η.profile) (p : Fin 3 → ℝ) :
    let S := Λ.supercell l hl
    let w := periodizedSmear S η.profile
    let count := smearWindowCount (n:=Nₑ) S η (toCell p)
    let O := closedBall (0:Phys) (2*a)
    let Eb := fun x => WardShell.fieldEnergy O (fullSmearChart E.cell η x p)
    let c := Real.sqrt (∫ r, ‖η.profile r‖^2)
    (∫ x, ∑ i, w (toCell p-(x i).1)*‖E.cell.restoredFieldMark η i x‖^(3/2:ℝ) ∂E.configurationLaw) ≤
      c^(3/2:ℝ) * ((∫ x, count x^4 ∂E.configurationLaw)^(1/4:ℝ) *
        (∫ x, Eb x ∂E.configurationLaw)^(3/4:ℝ)) := by
  intro S w count O Eb c
  let e x := Real.sqrt (Eb x)
  have hO : IsCompact O := isCompact_closedBall _ _
  have e0 (x) : 0 ≤ Eb x := integral_nonneg fun _ => sq_nonneg _
  have ecap x : e x ^ 2 = Eb x := Real.sq_sqrt (e0 x)
  have w0 := PhysicalBoundary.window_nonneg S η
  have cw : Continuous w := continuous_of_isSmoothCell (periodizedSmear_smooth S η.smooth η.compact)
  have cp (i : Fin Nₑ) : Continuous (fun x : SectorConfig Nₑ => toCell p - (x i).1) := by fun_prop
  have ct : Continuous count := continuous_finsetSum _ (fun i _ => cw.comp (cp i))
  have red : Continuous (toCoord S) := (Matrix.toLin' S.A⁻¹).continuous_of_finiteDimensional.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous
  have cc : Continuous (fun y => toCell (p+toCoord S y)) :=
    (continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)).comp
      (continuous_const.add red)
  have cE : Continuous Eb := by
    let t (x : SectorConfig Nₑ) (r : Phys) := ‖neutralField S E.cell.green η (chargeList M hl x) (toCell (p+toCoord S r))‖^2
    have f : Continuous t.uncurry := ((E.cell.continuous_configurationField η).comp
      ((cc.comp continuous_snd).prodMk continuous_fst)).norm.pow 2
    exact (continuous_parametric_integral_of_continuous (f:=t) f hO).congr fun x => (fullSmearChart_energy E.cell η x p O).symm
  have moment := SharedWard.count_field_moment E.configurationLaw
    (show ∀ᵐ x ∂E.configurationLaw, 0 ≤ count x from ae_of_all _ fun x => Finset.sum_nonneg fun _ _ => w0 _)
    (show ∀ x, 0 ≤ e x from fun _ => Real.sqrt_nonneg _)
    (ct.memLp_of_hasCompactSupport (.of_compactSpace _))
    (cE.sqrt.memLp_of_hasCompactSupport (.of_compactSpace _))
  have hsupport : tsupport η.profile ⊆ closedBall (0:Phys) a :=
    closure_minimal (hη.support_ball.trans ball_subset_closedBall) isClosed_closedBall
  have per (x : SectorConfig Nₑ) (i : Fin Nₑ) :
      w (toCell p-(x i).1) * ‖E.cell.restoredFieldMark η i x‖^(3/2:ℝ) ≤
        w (toCell p-(x i).1) * (c*e x)^(3/2:ℝ) := by
    by_cases z : w (toCell p-(x i).1) = 0
    · simp [z]
    obtain ⟨u,hu,rep⟩ := PhysicalBoundary.window_support S η _ z
    have gu : ‖u‖ ≤ a := mem_closedBall_zero_iff.mp (hsupport (subset_tsupport _ hu))
    have chart : (x i).1 = toCell (p+toCoord S (-u)) := by
      have hn : toCoord S (-u) = -toCoord S u := Matrix.mulVec_neg _ _
      have hcell : toCell (p+toCoord S (-u)) = toCell p - toCell (toCoord S u) := by
        rw [hn]
        funext j
        change ((p j + -(toCoord S u j):ℝ):UnitAddCircle) = _
        simp [toCell,sub_eq_add_neg]
      rw [hcell,rep,sub_sub_cancel]
    apply mul_le_mul_of_nonneg_left _ (w0 _)
    apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
    apply E.cell.restoredFieldMark_patch_bound η i x p (-u) hO _ chart
    intro r hr
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖-u-r‖ ≤ ‖-u‖+‖r‖ := norm_sub_le _ _
      _ ≤ 2*a := by rw [norm_neg]; linarith [mem_closedBall_zero_iff.mp (hsupport hr)]
  have point (x) := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => per x i)
  have cq i : Continuous (fun x => w (toCell p-(x i).1) * ‖E.cell.restoredFieldMark η i x‖^(3/2:ℝ)) :=
    (cw.comp (cp i)).mul
      ((E.cell.continuous_restoredFieldMark η i).norm.rpow_const fun _ => Or.inr (by norm_num))
  have int := integral_mono (μ:=E.configurationLaw)
    ((continuous_finsetSum _ fun i _ => cq i).integrable_of_hasCompactSupport (.of_compactSpace _))
    (moment.1.const_mul (c^(3/2:ℝ))) (fun x => (point x).trans_eq (by
      rw [← Finset.sum_mul,Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
      change count x * _ = _
      ring))
  rw [integral_const_mul] at int
  apply int.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  simpa only [ecap] using moment.2

/-- In the ground law, the fourth moment of every smooth window count is bounded by the
exponential moment of the ball count (ground twin of `GibbsCell.smearWindow_fourth_moment`). -/
theorem GroundCell.smearWindow_fourth_moment {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
    (η : NeutralSmear) {a r : ℝ} (hη : GreenSmear a η.profile) (har : a ≤ r) (b : Fin 3 → ℝ)
    (inside : closedBall (0:Phys) a ⊆ hardyChartRegion (Λ.supercell l hl) b)
    {Mη : ℝ} (hM : ∀ v, η.profile v ≤ Mη) {c Eb : ℝ} (hc : 0 < c)
    (hE : ∀ z, (∫ x, Real.exp (c * (taggedCount (N := M.q*l^3)
      (radialCoreBall (Λ.supercell l hl) z r) x)^(5/4:ℝ)) ∂E.configurationLaw) ≤ Eb) (p : Cell) :
    (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂E.configurationLaw) ≤
      Mη^4 * ((Nat.factorial 4 * Real.exp (2*c) / c^4) * Eb) := by
  classical
  let S := Λ.supercell l hl
  let U := radialCoreBall S (hardyChartPosition S b p) r
  let n := taggedCount (N := M.q*l^3) U
  have M0 : 0 ≤ Mη := (η.nonneg 0).trans (hM 0)
  have hU : MeasurableSet U := measurableSet_radialCoreBall _ _ _
  have mn : Measurable n := measurable_taggedCount hU
  have n0 x : 0 ≤ n x := by simp [n, regionTagCount]
  have nN x : n x ≤ (M.q*l^3 : ℕ) := by
    simp only [n, regionTagCount]
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  let K := (Nat.factorial 4 * Real.exp (2*c) / c^4)
  have K0 : 0 ≤ K := by positivity
  let g x := Real.exp (c * (n x)^(5/4:ℝ))
  have gi : Integrable g E.configurationLaw := by
    refine Integrable.of_bound (C := Real.exp (c * ((M.q*l^3 : ℕ):ℝ)^(5/4:ℝ)))
      (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (n0 x) (nN x) (by norm_num)) hc.le)
  have point x : (smearWindowCount S η p x)^4 ≤ Mη^4 * (K * g x) := by
    have w0 : 0 ≤ smearWindowCount S η p x := Finset.sum_nonneg fun i _ => by
      have surj : Function.Surjective (toCell : (Fin 3 → ℝ) → Cell) :=
        (IsOpenQuotientMap.piMap (fun _ : Fin 3 =>
          (QuotientAddGroup.isOpenQuotientMap_mk :
            IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle))))).surjective
      obtain ⟨y,hy⟩ := surj (p - (x i).1)
      rw [← hy, periodizedSmear_toCell]
      exact tsum_nonneg fun _ => η.nonneg _
    have wb := smearWindowCount_le_ball S η hη har b inside hM p x
    have p4 := pow_le_exp_rpow 4 hc (n0 x)
    calc _ ≤ (Mη * n x)^4 := pow_le_pow_left₀ w0 wb 4
      _ = Mη^4 * (n x)^4 := by ring
      _ ≤ Mη^4 * (1 + n x)^4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n0 x) (by linarith) 4) (pow_nonneg M0 4)
      _ ≤ _ := mul_le_mul_of_nonneg_left p4 (pow_nonneg M0 4)
  calc _ ≤ ∫ x, Mη^4 * (K * g x) ∂E.configurationLaw :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((gi.const_mul K).const_mul _) (ae_of_all _ point)
    _ = Mη^4 * (K * ∫ x, g x ∂E.configurationLaw) := by
        rw [integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        gcongr
        exact hE _

/-! ## The intensive restored force -/

/-- The restored field of a ground ensemble has a spatial force density bounded in `L^(3/2)`
by one constant at every supercell size; the pairing identifies its signed measure on every
measurable set (ground twin of `intensive_restored_force`). -/
theorem ground_intensive_restored_force (η : NeutralSmear) {a : ℝ}
    (hη : GreenSmear a η.profile)
    (collar : GroundUniformCollarEnergy M η (closedBall 0 (2*a))) (A H : ℝ≥0) :
    ∃ C : ℝ, ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl),
    (∀ p : Cell, (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂E.configurationLaw) ≤ A) →
    (∀ᵐ y ∂cellMeasure Λ, E.primitiveDensity y ≤ (H:ℝ)) →
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∫ y, ‖F y‖^(3/2:ℝ) ∂cellMeasure Λ) ≤ C ∧
      ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw (E.cell.restoredFieldMark η) := by
  obtain ⟨D,field⟩ := collar
  let c := Real.sqrt (∫ r, ‖η.profile r‖^2)
  let K := c^(3/2:ℝ) * ((A:ℝ)^(1/4:ℝ) * (D:ℝ)^(3/4:ℝ))
  refine ⟨Real.sqrt H * (Λ.vol*K),fun l hl E count cap => ?_⟩
  obtain ⟨F,Fmem,pair,bound⟩ := E.restoredField_spatial η cap
  refine ⟨F,Fmem,bound.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)),pair⟩
  let mark i : C(SectorConfig (M.q*l^3),ℝ) := ⟨fun x => ‖E.cell.restoredFieldMark η i x‖^(3/2:ℝ),(E.cell.continuous_restoredFieldMark η i).norm.rpow_const
    fun _ => Or.inr (by norm_num)⟩
  apply E.patch_moment_bound η mark
  intro p
  obtain ⟨b,rfl⟩ := (IsOpenQuotientMap.piMap (fun _ : Fin 3 => QuotientAddGroup.isOpenQuotientMap_mk :
    ∀ _ : Fin 3, IsOpenQuotientMap (fun x : ℝ => (x:UnitAddCircle)))).surjective p
  let Eb x := WardShell.fieldEnergy (closedBall 0 (2*a)) (fullSmearChart E.cell η x b)
  have pos x : 0 ≤ Eb x := integral_nonneg fun _ => sq_nonneg _
  have energy : (∫ x, Eb x ∂E.configurationLaw) ≤ (D:ℝ) := by
    by_cases m : AEStronglyMeasurable Eb E.configurationLaw
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ pos) m]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top (field l hl E b)
    · rw [integral_undef (fun h => m h.aestronglyMeasurable)]
      exact D.coe_nonneg
  apply (E.restoredFieldMark_local_moment η hη b).trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  apply mul_le_mul (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (count _) (by norm_num))
    (Real.rpow_le_rpow (integral_nonneg pos) energy (by norm_num))
    (Real.rpow_nonneg (integral_nonneg pos) _) (Real.rpow_nonneg A.coe_nonneg _)

/-! ## The long Ward rows of a ground ensemble -/

/-- A spatial force density identified on all measurable sets with the
marked folded law is also identified against every continuous test (ground twin of
`GibbsCell.folded_mark_test`). -/
theorem GroundCell.folded_mark_test (E : GroundCell M l hl) {mark : Fin Nₑ → SectorConfig Nₑ → Phys}
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) E.configurationLaw)
    {F : Cell → Phys} (hF : Integrable F (cellMeasure Λ))
    (pair : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw mark)
    (L : Phys →L[ℝ] ℂ) (g : C(Cell, ℂ)) :
    (∫ z, g z.1 * L z.2 ∂E.foldedMarkLaw mark) = ∫ y, g y * L (F y) ∂cellMeasure Λ := by
  let η := E.foldedMarkLaw mark
  let : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (E.foldedMarkLaw mark))
  let ν := cellMeasure Λ
  let ρ (x : Cell) := (E.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := E.measurable_primitiveDensity.real_toNNReal
  have marg : η.fst = ν.withDensity fun x => (ρ x:ℝ≥0∞) :=
    (E.foldedMarkLaw_fst hm).trans E.primitiveDensity_represents
  have im : Integrable (fun z : Cell × Phys => z.2) η :=
    (E.foldedMarkLaw_observable hm measurable_snd.stronglyMeasurable mi).1
  let F' := longForceDensity η ρ (fun y => y) im
  have inF' : Integrable F' ν := by
    have h := im.integral_condKernel
    rw [marg] at h
    exact (integrable_withDensity_iff_integrable_coe_smul mρ).1 h
  have same : F =ᵐ[ν] F' := by
    apply hF.ae_eq_of_forall_setIntegral_eq _ _ inF'
    intro s hs _
    rw [pair s hs, longForceDensity_pairing (mark := fun y : Phys => y) mρ marg im hs]
  let φ (z : Cell × Phys) : ℂ := g z.1 * L z.2
  have gb : ∀ x, ‖g x‖ ≤ ‖g‖ := g.norm_coe_le_norm
  have iφ : Integrable φ η := by
    refine (im.norm.const_mul (‖g‖ * ‖L‖)).mono'
      ((g.continuous.comp continuous_fst).mul (L.continuous.comp continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    simp only [φ, norm_mul]
    calc ‖g z.1‖ * ‖L z.2‖ ≤ ‖g‖ * (‖L‖ * ‖z.2‖) :=
          mul_le_mul (gb _) (L.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have inner (x : Cell) (hx : Integrable (fun y : Phys => y) (η.condKernel x)) :
      (∫ y, φ (x, y) ∂η.condKernel x) = g x * L (∫ y, y ∂η.condKernel x) := by
    simp only [φ]
    rw [integral_const_mul, L.integral_comp_comm hx]
  have fibers : ∀ᵐ x ∂η.fst, Integrable (fun y : Phys => y) (η.condKernel x) := by
    have dis := im
    rw [← η.disintegrate η.condKernel] at dis
    exact ((Measure.integrable_compProd_iff dis.aestronglyMeasurable).1 dis).1
  rw [← η.integral_condKernel iφ, integral_congr_ae (g := fun x => g x * L (∫ y, y ∂η.condKernel x))
    (fibers.mono fun x hx => inner x hx), marg,
    integral_withDensity_eq_integral_smul mρ]
  apply integral_congr_ae
  filter_upwards [same] with x hx
  rw [hx]
  simp only [F', longForceDensity, map_smul, NNReal.smul_def, Complex.real_smul]
  ring

/-- Level series of a bounded continuous tagged observable of the ground columns (ground twin
of `GibbsCell.level_observable`). -/
theorem GroundCell.level_observable (E : GroundCell M l hl) (f : Fin Nₑ → SectorConfig Nₑ → ℂ)
    (hf : ∀ i, Integrable (f i) E.configurationLaw) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (E.weight t •
      ∑ i : Fin Nₑ, ∫ x, ‖E.cell.ψ t x‖^2 • f i x ∂fermionConfigMeasure (Λ.supercell l hl) Nₑ))
      (((l:ℝ)^3)⁻¹ • ∑ i : Fin Nₑ, ∫ x, f i x ∂E.configurationLaw) := by
  let μ := fermionConfigMeasure (Λ.supercell l hl) Nₑ
  let one (t : ℕ) := ENNReal.ofReal (E.weight t) •
      μ.withDensity (fun x => ENNReal.ofReal (‖E.cell.ψ t x‖^2))
  have occ i : HasSum (fun t => E.weight t •
      ∫ x, ‖E.cell.ψ t x‖^2 • f i x ∂μ) (∫ x, f i x ∂E.configurationLaw) := by
    have H := hasSum_integral_measure (μ:=one) (hf i)
    apply H.congr_fun
    intro t
    have m : AEMeasurable (fun x => ENNReal.ofReal (‖E.cell.ψ t x‖^2)) μ :=
      ((Lp.aestronglyMeasurable (E.cell.ψ t)).norm.pow 2).aemeasurable.ennreal_ofReal
    rw [show one t = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (E.weight_nonneg _),
      integral_withDensity_eq_integral_toReal_smul₀ m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  simpa only [Finset.smul_sum] using
    (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin Nₑ))) => occ i).const_smul ((l:ℝ)^3)⁻¹

/-- The restored-field part of the long Ward rows, summed over the levels, is a
Fourier coefficient of the spatial restored force (ground twin of
`GibbsCell.restored_force_mode`). -/
theorem GroundCell.restored_force_mode (E : GroundCell M l hl) (η : NeutralSmear)
    {F : Cell → Phys} (hF : Integrable F (cellMeasure Λ))
    (pair : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw (E.cell.restoredFieldMark η))
    (m : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => ((l:ℝ)^3)⁻¹ • (E.weight t •
      ∑ i : Fin Nₑ, ∫ x, ‖E.cell.ψ t x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
        ((E.cell.restoredFieldMark η i x j : ℝ) : ℂ)) ∂fermionConfigMeasure (Λ.supercell l hl) Nₑ))
      ((Λ.vol:ℂ) * coeff (fun y => ((F y j : ℝ) : ℂ)) m) := by
  let mark := E.cell.restoredFieldMark η
  have c := E.cell.continuous_restoredFieldMark η
  have hm : ∀ i, Measurable (mark i) := fun i => (c i).measurable
  have mi : ∀ i, Integrable (mark i) E.configurationLaw :=
    fun i => (c i).integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : Phys →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  let g : C(Cell, ℂ) := UnitAddTorus.mFourier (-m)
  let f (i : Fin Nₑ) (x : SectorConfig Nₑ) : ℂ := g (l • (x i).1) * L (mark i x)
  have fc i : Continuous (f i) :=
    (g.continuous.comp (by fun_prop)).mul (L.continuous.comp (c i))
  have hf i : Integrable (f i) E.configurationLaw :=
    (fc i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have series := E.level_observable f hf
  let φ (z : Cell × Phys) : ℂ := g z.1 * L z.2
  have obs := E.foldedMarkLaw_observable hm (f := φ)
    ((g.continuous.comp continuous_fst).mul (L.continuous.comp continuous_snd)).stronglyMeasurable hf
  have test := E.folded_mark_test hm mi hF pair L g
  have val : ((Λ.vol:ℂ) * coeff (fun y => ((F y j : ℝ) : ℂ)) m) =
      ((l:ℝ)^3)⁻¹ • ∑ i : Fin Nₑ, ∫ x, f i x ∂E.configurationLaw := by
    calc _ = ∫ y, g y * L (F y) ∂cellMeasure Λ := by
          rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le,
            Complex.real_smul]
          rfl
      _ = ∫ z, φ z ∂E.foldedMarkLaw mark := test.symm
      _ = _ := obs.2
  rw [val]
  exact series

/-- Each long Ward row is minus the restored-field term minus the folded smooth
nuclear term, in the level-observable form (ground twin of `GibbsCell.long_row_eq`). -/
theorem GroundCell.long_row_eq (E : GroundCell M l hl) (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) {H : Cell → ℝ} (hH : IsPeriodicGreen Λ H)
    (m : Fin 3 → ℤ) (j : Fin 3) (t : ℕ) :
    let μ := fermionConfigMeasure (Λ.supercell l hl) Nₑ
    let V := fun y => smoothNuclearGradient M H η hr y j
    E.wardLevelRow m j t (fun _ => electronPairEnergy M l (symmetricSmearPair (Λ.supercell l hl) E.cell.green η)) =
      -(((l:ℝ)^3)⁻¹ • (E.weight t •
          ∑ i : Fin Nₑ, ∫ x, ‖E.cell.ψ t x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
            ((E.cell.restoredFieldMark η i x j : ℝ) : ℂ)) ∂μ) +
        ((l:ℝ)^3)⁻¹ • (E.weight t •
          ∑ i : Fin Nₑ, ∫ x, ‖E.cell.ψ t x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
            (V (l • (x i).1) : ℂ)) ∂μ)) := by
  intro μ V
  let S := Λ.supercell l hl
  let u := E.cell.ψ t
  have hu2 : Integrable (fun x => ‖u x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have cR := E.cell.continuous_restoredFieldMark η
  have cV : Continuous V :=
    (EuclideanSpace.proj j).continuous.comp (continuous_smoothNuclearGradient M hH η hr)
  have bdd (w : SectorConfig Nₑ → ℂ) (hw : Continuous w) :
      Integrable (fun x => ‖u x‖^2 • w x) μ := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
    simp only [Complex.real_smul]
    exact (hu2.ofReal.mul_bdd (c := C) hw.aestronglyMeasurable
      (ae_of_all _ fun x => hC x (mem_univ x)))
  have mom : ((Λ.supercell l hl).momentum 0 (l • (-m)) j : ℂ) = (Λ.momentum 0 (-m) j : ℂ) := by
    rw [folded_tag_momentum Λ l hl (-m)]
  have each (i : Fin Nₑ) :
      (∫ x, ((electronPairEnergy M l (symmetricSmearPair S E.cell.green η) x : ℝ) : ℂ) *
          tagMode i (l • (-m)) x * (I*(Λ.momentum 0 (-m) j:ℂ)*(conj (u x)*u x) +
          conj (WardPilot.first S u i j x)*u x + conj (u x)*WardPilot.first S u i j x) ∂μ) =
        -((∫ x, ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
            ((E.cell.restoredFieldMark η i x j : ℝ) : ℂ)) ∂μ) +
          ∫ x, ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) * (V (l • (x i).1) : ℂ)) ∂μ) := by
    have e := E.cell.long_electronic_current η hr hH i j (l • (-m)) t
    dsimp only at e
    rw [mom] at e
    have fold : Continuous fun x : SectorConfig Nₑ => l • (x i).1 := by fun_prop
    have iR : Integrable (fun x => ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
        ((E.cell.restoredFieldMark η i x j : ℝ) : ℂ))) μ :=
      bdd _ ((UnitAddTorus.mFourier (-m)).continuous.comp fold |>.mul
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp (cR i))))
    have iV : Integrable (fun x => ‖u x‖^2 • (UnitAddTorus.mFourier (-m) (l • (x i).1) *
        (V (l • (x i).1) : ℂ))) μ :=
      bdd _ ((UnitAddTorus.mFourier (-m)).continuous.comp fold |>.mul
      (Complex.continuous_ofReal.comp (cV.comp fold)))
    rw [← integral_add iR iV]
    refine e.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun x => ?_)))
    simp only [tagMode, ← cell_character_fold, smul_neg, Complex.real_smul,
      Complex.ofReal_add, Complex.ofReal_pow, V]
    rw [Complex.conj_mul']
    change _ = ((‖(E.cell.ψ t) x‖ : ℂ))^2 * _ + ((‖(E.cell.ψ t) x‖ : ℂ))^2 * _
    ring
  simp only [GroundCell.wardLevelRow]
  rw [Finset.sum_congr rfl fun i _ => each i]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  ring
/-- The long Ward rows of one ground cell, summed over the levels, are minus the
Fourier coefficients of the restored force plus the smooth nuclear force density (ground twin
of `GibbsCell.long_pair_mode`). -/
theorem GroundCell.long_pair_mode (E : GroundCell M l hl) (η : NeutralSmear) {r : ℝ}
    (hr : GreenSmear r η.profile) {H : Cell → ℝ} (hH : IsPeriodicGreen Λ H)
    {F : Cell → Phys} (hF : Integrable F (cellMeasure Λ))
    (pair : ∀ U, MeasurableSet U → (∫ y in U, F y ∂cellMeasure Λ) =
      ∫ z in U ×ˢ univ, z.2 ∂E.foldedMarkLaw (E.cell.restoredFieldMark η))
    {U : ℝ} (cap : ∀ᵐ y ∂μcell, E.primitiveDensity y ≤ U) (m : Fin 3 → ℤ) (j : Fin 3) :
    HasSum (fun t => E.wardLevelRow m j t
        (fun _ => electronPairEnergy M l (symmetricSmearPair (Λ.supercell l hl) E.cell.green η)))
      (-((Λ.vol:ℂ) * coeff (fun y => ((F y j : ℝ) : ℂ) +
        ((smoothNuclearGradient M H η hr y j * E.primitiveDensity y : ℝ) : ℂ)) m)) := by
  let V := fun y => smoothNuclearGradient M H η hr y j
  have cV : Continuous V :=
    (EuclideanSpace.proj j).continuous.comp (continuous_smoothNuclearGradient M hH η hr)
  have hV : MemLp V 2 μcell := cV.memLp_of_hasCompactSupport (.of_compactSpace _)
  have restored := E.restored_force_mode η hF pair m j
  have nuclear := E.nuclear_product_mode cap hV m
  have total := (restored.add nuclear).neg
  have hFj : Integrable (fun y => ((F y j : ℝ) : ℂ)) μcell := by
    have h1 : Integrable F μcell := hF.of_measure_le_smul (c := (ENNReal.ofReal Λ.vol)⁻¹)
      (ENNReal.inv_ne_top.mpr (by simpa using vol_pos Λ)) (by
        rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel (by simpa using vol_pos Λ) (by simp), one_smul])
    exact (((EuclideanSpace.proj j : Phys →L[ℝ] ℝ)).integrable_comp h1).ofReal
  have hVρ : Integrable (fun y => ((V y * E.primitiveDensity y : ℝ) : ℂ)) μcell := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cV.continuousOn
    have ρi : Integrable E.primitiveDensity μcell := by
      refine Integrable.of_bound (C := max U 0) E.measurable_primitiveDensity.aestronglyMeasurable ?_
      filter_upwards [cap] with y hy
      rw [Real.norm_of_nonneg (show 0 ≤ E.primitiveDensity y from ENNReal.toReal_nonneg)]
      exact hy.trans (le_max_left _ _)
    exact (ρi.bdd_mul (c := C) cV.aestronglyMeasurable (ae_of_all _ fun y => hC y (mem_univ y))).ofReal
  rw [Quotient.coeff_add_integrable hFj hVρ, mul_add]
  refine total.congr_fun fun t => ?_
  rw [E.long_row_eq η hr hH m j t]

/-- **The ground long pair force.** For a smear of radius `a`, the uniform ground collar
field energy, the uniform ground tagged Hessian (density ceiling) and a uniform exponential
moment of the ball count at radius `a` give the uniform ground long pair force (ground twin
of `uniformLongPairForce_of_collar`). -/
theorem groundUniformLongPairForce_of_collar {M : NeutralMotif Λ}
    (η : NeutralSmear) {a : ℝ} (ha : GreenSmear a η.profile)
    (collar : GroundUniformCollarEnergy M η (Metric.closedBall 0 (2*a)))
    (hessian : GroundUniformTaggedHessian M) {c Eb : ℝ} (hc : 0 < c)
    (count : ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (z : Phys),
      (∫ x, Real.exp (c * (taggedCount (N := M.q*l^3)
        (radialCoreBall (Λ.supercell l hl) z a) x)^(5/4:ℝ)) ∂E.configurationLaw) ≤ Eb) :
    GroundUniformLongPairForce M η := by
  have : IsFiniteMeasure (cellMeasure Λ) := ⟨by
    rw [cellMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  obtain ⟨H,hH⟩ := hessian
  obtain ⟨U,ceil⟩ := GroundCell.ceiling_of_hessian Λ M H
  let U' := max U 0
  obtain ⟨Mη,hMη⟩ := η.smooth.continuous.bddAbove_range_of_hasCompactSupport η.compact
  have hM : ∀ v, η.profile v ≤ Mη := fun v => hMη ⟨v, rfl⟩
  let A := Mη^4 * ((Nat.factorial 4 * Real.exp (2*c) / c^4) * Eb)
  obtain ⟨C,restored⟩ := ground_intensive_restored_force η ha collar A.toNNReal U'.toNNReal
  obtain ⟨Gp,hGp,_⟩ := periodicGreen_exists Λ
  have cN := continuous_smoothNuclearGradient M hGp η ha
  obtain ⟨Vm,hVm⟩ := isCompact_univ.exists_bound_of_continuousOn cN.continuousOn
  obtain ⟨l₀,chart⟩ := SharedWard.eventual_collision_chart Λ ha.radius_pos.le
  let bF := (C / Λ.vol)^(2/3:ℝ)
  let bV := ((Vm * U')^(3/2:ℝ))^(2/3:ℝ)
  refine ⟨3*(bF + bV), (hH.and (eventually_ge_atTop l₀)).mono fun l h hl E => ?_⟩
  obtain ⟨summ,bd⟩ := h.1 hl E
  have cap : ∀ᵐ y ∂μcell, E.primitiveDensity y ≤ U := ceil E summ bd
  have cap' : ∀ᵐ y ∂cellMeasure Λ, E.primitiveDensity y ≤ (U'.toNNReal:ℝ) := by
    refine Measure.smul_absolutelyContinuous.ae_le (cap.mono fun y hy => ?_)
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    exact hy.trans (le_max_left _ _)
  have moment (p : Cell) : (∫ x, (smearWindowCount (Λ.supercell l hl) η p x)^4 ∂E.configurationLaw) ≤
      (A.toNNReal : ℝ) :=
    (E.smearWindow_fourth_moment η ha le_rfl _ (chart l h.2 hl) hM hc (count l hl E) p).trans
      (Real.le_coe_toNNReal A)
  obtain ⟨F,rest⟩ := restored l hl E moment cap'
  have hFm : MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) := rest.1
  have hFC := rest.2.1
  have pairF := rest.2.2
  have hFi : Integrable F (cellMeasure Λ) := hFm.integrable (by norm_num)
  have hF32 : Integrable (fun y => ‖F y‖^(3/2:ℝ)) μcell := by
    have h1 := hFm.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal (by norm_num)] at h1
    exact h1.of_measure_le_smul (c := (ENNReal.ofReal Λ.vol)⁻¹)
      (ENNReal.inv_ne_top.mpr (by simpa using vol_pos Λ)) (by
        rw [cellMeasure, smul_smul, ENNReal.inv_mul_cancel (by simpa using vol_pos Λ) (by simp), one_smul])
  have hFμ : (∫ y, ‖F y‖^(3/2:ℝ) ∂μcell) ≤ C / Λ.vol := by
    rw [cellMeasure, integral_smul_measure, ENNReal.toReal_ofReal (vol_pos Λ).le, smul_eq_mul] at hFC
    rw [le_div_iff₀ (vol_pos Λ)]
    linarith
  let V (j : Fin 3) (y : Cell) := smoothNuclearGradient M Gp η ha y j
  have parts (j : Fin 3) :
      MemLp (fun y => ((F y j : ℝ) : ℂ)) p₀ μcell ∧ lpNorm (fun y => ((F y j : ℝ) : ℂ)) p₀ μcell ≤ bF ∧
      MemLp (fun y => ((V j y * E.primitiveDensity y : ℝ) : ℂ)) p₀ μcell ∧
      lpNorm (fun y => ((V j y * E.primitiveDensity y : ℝ) : ℂ)) p₀ μcell ≤ bV := by
    have comp (y : Cell) : ‖((F y j : ℝ) : ℂ)‖ ≤ ‖F y‖ := by
      rw [Complex.norm_real]
      exact PiLp.norm_apply_le (F y) j
    have mF : AEStronglyMeasurable (fun y => ((F y j : ℝ) : ℂ)) μcell := by
      have h1 : AEStronglyMeasurable F μcell := hFm.aestronglyMeasurable.mono_ac
        (Measure.absolutelyContinuous_smul (by simpa using vol_pos Λ))
      exact (Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).comp_aestronglyMeasurable h1
    have pF := lpNorm_three_halves_le mF
      (hF32.mono' (mF.norm.aemeasurable.pow_const (3/2:ℝ)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (norm_nonneg _) (comp y) (by norm_num)))
      ((integral_mono_of_nonneg (ae_of_all _ fun y => by positivity) hF32
        (ae_of_all _ fun y => Real.rpow_le_rpow (norm_nonneg _) (comp y) (by norm_num))).trans hFμ)
    let f (y : Cell) : ℂ := ((V j y * E.primitiveDensity y : ℝ) : ℂ)
    have mV : AEStronglyMeasurable f μcell :=
      (Complex.measurable_ofReal.comp
        ((((EuclideanSpace.proj j).continuous.comp cN).measurable).mul
          E.measurable_primitiveDensity)).aestronglyMeasurable
    have fb : ∀ᵐ y ∂μcell, ‖f y‖^(3/2:ℝ) ≤ (Vm * U')^(3/2:ℝ) := by
      filter_upwards [cap] with y hy
      apply Real.rpow_le_rpow (norm_nonneg _) _ (by norm_num)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (show 0 ≤ E.primitiveDensity y from ENNReal.toReal_nonneg)]
      have v1 : |V j y| ≤ Vm :=
        (PiLp.norm_apply_le (smoothNuclearGradient M Gp η ha y) j).trans (hVm y (mem_univ y))
      exact mul_le_mul v1 (hy.trans (le_max_left _ _)) ENNReal.toReal_nonneg ((abs_nonneg _).trans v1)
    have fi : Integrable (fun y => ‖f y‖^(3/2:ℝ)) μcell :=
      Integrable.of_bound (mV.norm.aemeasurable.pow_const _).aestronglyMeasurable _
        (fb.mono fun y hy => by rwa [Real.norm_of_nonneg (by positivity)])
    have pV := lpNorm_three_halves_le (C := (Vm * U')^(3/2:ℝ)) mV fi ((integral_mono_ae fi (integrable_const _) fb).trans
      (by simp))
    exact ⟨pF.1, pF.2, pV.1, pV.2⟩
  refine ⟨fun j y => ((F y j : ℝ) : ℂ) + ((V j y * E.primitiveDensity y : ℝ) : ℂ),
    fun j => (parts j).1.add (parts j).2.2.1, ?_, fun m _ j => E.long_pair_mode η ha hGp hFi pairF cap m j⟩
  calc _ ≤ ∑ j : Fin 3, (bF + bV) := Finset.sum_le_sum fun j _ =>
        (lpNorm_add_le (parts j).1 (by norm_num)).trans (add_le_add (parts j).2.1 (parts j).2.2.2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-! ## The count moment at a smaller radius -/

/-- The ground exponential count moment at its radius bounds the exponential moment of the
ball count at every smaller radius, uniformly in the supercell and the center (ground twin of
`GibbsCountExpMoment.smaller_radius`). -/
theorem GroundCountExpMoment.smaller_radius {M : NeutralMotif Λ}
    {r c D : ℝ} (mom : ∀ {l : ℕ} {hl : 1 ≤ l} (state : GroundCell M l hl) (z : Phys),
      let small := taggedCount (N := M.q*l^3) (radialCoreBall (Λ.supercell l hl) z r)
      (∀ K ≥ 0, state.configurationLaw.real {x | K ≤ small x} ≤ D * Real.exp (-c * K^(5/4:ℝ))) ∧
      (∫ x, Real.exp ((c / 2) * (small x)^(5/4:ℝ)) ∂state.configurationLaw) ≤
        D / (1 - Real.exp (-c / 2)))
    (hc : 0 < c) {a : ℝ} (har : a ≤ r) :
    ∀ l (hl : 1 ≤ l) (E : GroundCell M l hl) (z : Phys),
      (∫ x, Real.exp ((c/2) * (taggedCount (N := M.q*l^3)
        (radialCoreBall (Λ.supercell l hl) z a) x)^(5/4:ℝ)) ∂E.configurationLaw) ≤
        D / (1 - Real.exp (-c / 2)) := by
  classical
  intro l hl E z
  let S := Λ.supercell l hl
  have sub : radialCoreBall S z a ⊆ radialCoreBall S z r :=
    image_mono (Metric.closedBall_subset_closedBall har)
  have cnt (U : Set Cell) (x : SectorConfig (M.q*l^3)) : taggedCount (N := M.q*l^3) U x =
      ((Finset.univ.filter fun i => (x i).1 ∈ U).card : ℝ) := by
    simp [taggedCount, regionTagCount]
  have mono x : taggedCount (N := M.q*l^3) (radialCoreBall S z a) x ≤
      taggedCount (N := M.q*l^3) (radialCoreBall S z r) x := by
    rw [cnt, cnt]
    exact_mod_cast Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact sub hi)
  have pos U x : 0 ≤ taggedCount (N := M.q*l^3) U x := by rw [cnt]; positivity
  have bound U x : taggedCount (N := M.q*l^3) U x ≤ ((M.q*l^3 : ℕ) : ℝ) := by
    rw [cnt]; exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have integ (U : Set Cell) (hU : MeasurableSet U) :
      Integrable (fun x => Real.exp ((c/2) * (taggedCount (N := M.q*l^3) U x)^(5/4:ℝ)))
        E.configurationLaw := by
    refine Integrable.of_bound (C := Real.exp ((c/2) * ((M.q*l^3 : ℕ):ℝ)^(5/4:ℝ)))
      (((measurable_taggedCount hU).pow_const _).const_mul _).exp.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pos U x) (bound U x) (by norm_num)) (by positivity))
  refine (integral_mono (integ _ (measurableSet_radialCoreBall _ _ _))
    (integ _ (measurableSet_radialCoreBall _ _ _)) fun x => ?_).trans (mom E z).2
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (pos _ x) (mono x) (by norm_num)) (by positivity))

end ThermalCrystals.Ground
