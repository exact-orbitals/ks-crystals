module

public import ThermalCrystals.CountCalibratedSelf
public import ThermalCrystals.GreenFunctionSplit
public import ThermalCrystals.LocalBumpWindowMeasurable
public import ThermalCrystals.CellCoordinates
public import ThermalCrystals.EuclideanCalculus

/-! # The loss of nuclear attraction and the truncated nuclear field

The Coulomb potential of a point minus that of a smeared charge is at most the Coulomb potential
truncated at the radius of the charge. Summed over lattice translates and nuclei, this bounds the
loss of nuclear attraction of the trial by the truncated nuclear field at the inside electrons.
The loss is measurable. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Metric
open scoped Convolution

namespace ThermalCrystals.Interacting

variable {Λ : Lattice}

/-- The Coulomb kernel cut off at radius `R`. -/
def truncCoulomb (R : ℝ) (y : Phys) : ℝ := if ‖y‖ < R then ‖y‖⁻¹ else 0

/-- The truncated Coulomb kernel is nonnegative. -/
theorem truncCoulomb_nonneg (R : ℝ) (y : Phys) : 0 ≤ truncCoulomb R y := by
  unfold truncCoulomb
  split_ifs
  · exact inv_nonneg.mpr (norm_nonneg y)
  · exact le_rfl

/-- The truncated Coulomb potentials of all nuclei of the supercell and their periodic images,
with their charges. -/
def nuclearTruncField (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (R : ℝ) (θ : Cell) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
    greenPeriodize (Λ.supercell l hl) (truncCoulomb R) (θ - nucleusCell M l hl j s)

/-- At the origin, the difference of the point and the smeared potential is not positive (`0⁻¹ =
0` in Lean). -/
theorem pointShort_origin_nonpos {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    pointShort ρ 0 ≤ 0 := by
  rw [pointShort, greenBareCoulomb, norm_zero, inv_zero, zero_sub, neg_nonpos, convolution_mul]
  exact integral_nonneg fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg y)) (hρ.nonneg _)

/-- The difference of the point and the smeared potential of a charge of radius at most `R` is at
most the Coulomb potential truncated at `R`. -/
theorem pointShort_le_truncCoulomb {a R : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (haR : a ≤ R) (y : Phys) : pointShort ρ y ≤ truncCoulomb R y := by
  by_cases hy0 : y = 0
  · subst y
    simpa [truncCoulomb] using pointShort_origin_nonpos hρ
  by_cases hy : ‖y‖ < R
  · rw [truncCoulomb, ite_eq_left hy]
    exact (pointShort_bounds hρ hy0).2
  · rw [truncCoulomb, ite_eq_right hy]
    exact (pointShort_zero_outside hρ
      (haR.trans (le_of_not_gt hy))).le

/-- The same bound for the sums over lattice translates, which are finite. -/
theorem greenPeriodize_pointShort_le_truncCoulomb (S : Lattice) {a R : ℝ} {ρ : Phys → ℝ}
    (hρ : GreenSmear a ρ) (haR : a ≤ R) (θ : Cell) :
    greenPeriodize S (pointShort ρ) θ ≤ greenPeriodize S (truncCoulomb R) θ := by
  obtain ⟨x, rfl⟩ := toCell_surjective θ
  simp only [greenPeriodize_eq_periodizedSmear, periodizedSmear_toCell]
  have sf : Summable (fun m : Fin 3 → ℤ =>
      pointShort ρ (fromCoord S (x + fun i => (m i : ℝ)))) := by
    apply summable_of_ne_finset_zero (s := (translates_finite S x a).toFinset)
    intro m hm
    by_contra hne
    exact hm ((translates_finite S x a).mem_toFinset.mpr
      (mem_closedBall_zero_iff.mp (pointShort_support hρ hne)))
  have htrunc : Function.support (truncCoulomb R) ⊆ closedBall 0 R := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra! h
    exact hy (by simp [truncCoulomb, not_lt_of_ge h.le])
  have sg : Summable (fun m : Fin 3 → ℤ =>
      truncCoulomb R (fromCoord S (x + fun i => (m i : ℝ)))) := by
    apply summable_of_ne_finset_zero (s := (translates_finite S x R).toFinset)
    intro m hm
    by_contra hne
    exact hm ((translates_finite S x R).mem_toFinset.mpr
      (mem_closedBall_zero_iff.mp (htrunc hne)))
  exact sf.tsum_le_tsum (fun m => pointShort_le_truncCoulomb hρ haR _) sg

/-- **Bound of the loss of nuclear attraction.** Where the cutoff is not zero, the loss is at most
the nuclear field truncated at radius `W r`, summed over the inside electrons. -/
theorem calibrated_nuclearShortLoss_le_nuclearTruncField
    {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) (hx : w.D.cutoff x ≠ 0) :
    nuclearShortLoss M w.D.l w.D.hl (w.D.inside x) (w.trial.profile x) x ≤
      ∑ i ∈ w.D.inside x, nuclearTruncField M w.D.l w.D.hl (W*w.D.r) (x i).1 := by
  classical
  let := M.fintypeSite
  unfold nuclearShortLoss nuclearTruncField
  apply Finset.sum_le_sum
  intro i hi
  have hiInside : (x i).1 ∈ torusBall w.D.S w.D.z w.D.t := by
    simpa only [CountWindow.inside, radialCoreLabels, Finset.mem_filter,
      Finset.mem_univ, true_and] using hi
  let e : Fin 1 ↪ Fin w.D.N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have he : ∀ k, (x (e k)).1 ∈ torusBall w.D.S w.D.z w.D.t := by
    intro k
    change (x i).1 ∈ torusBall w.D.S w.D.z w.D.t
    exact hiInside
  obtain ⟨-, -, -, gap, -⟩ := w.lists x hx e he
  have hb : 0 < w.D.A*w.D.K := mul_pos w.D.hA (by linarith [w.D.hK])
  have hℓ : 0 < w.D.ℓ := (RadialCountCutoff.collar_width_bounds w.D.hr hb).1
  have hpos : 0 < w.clip x i := by
    apply (half_pos hℓ).trans_le
    have hg := gap (0 : Fin 1)
    change w.D.ℓ / 2 ≤ w.clip x i at hg
    exact hg
  have hsm : GreenSmear (w.clip x i) (w.trial.profile x i) := by
    have hs := w.trial.smear x i hi
    rw [CalibratedWindow.profile_eq] at hs ⊢
    have hr : w.trial.radius x i = w.clip x i := by
      change (if 0 < w.clip x i then w.clip x i else 1) = w.clip x i
      rw [ite_eq_left hpos]
    rwa [hr] at hs
  have hclip : w.clip x i ≤ W*w.D.r := min_le_right _ _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left
    (greenPeriodize_pointShort_le_truncCoulomb w.D.S hsm hclip _) (M.charge_pos s).le

/-- The profile of the smeared charge is jointly measurable in its radius and its argument. -/
theorem measurable_calProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (bumpChargeProfile u)) := by
  have e : Function.uncurry (bumpChargeProfile u) = fun p : ℝ × Phys =>
      if 0 < p.1 then bumpDensity u p.1 0 p.2 else u p.2 ^ 2 := by
    funext p
    rcases p with ⟨a, q⟩
    by_cases h : 0 < a <;> simp [bumpChargeProfile, h]
  rw [e]
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · simp only [bumpDensity, Crowding.bumpRoot, add_zero, sub_zero]
    exact ((Real.continuous_sqrt.measurable.comp
      ((measurable_fst.pow_const 3).inv)).mul
      (hu.comp (measurable_fst.inv.smul measurable_snd))).pow_const 2
  · exact (hu.comp measurable_snd).pow_const 2

/-- The difference of the point and the smeared potential is jointly measurable in the radius and
the point. -/
theorem measurable_pointShort_calProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (fun a => pointShort (bumpChargeProfile u a))) := by
  let k : (ℝ × Phys) × Phys → ℝ := fun p =>
    ‖p.2‖⁻¹ * bumpChargeProfile u p.1.1 (p.1.2 - p.2)
  have hk : Measurable k := by
    apply Measurable.mul (measurable_norm.inv.comp measurable_snd)
    exact (measurable_calProfile hu).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))
  change Measurable (fun p : ℝ × Phys =>
    ‖p.2‖⁻¹ - ∫ t, ‖t‖⁻¹ * bumpChargeProfile u p.1 (p.2 - t))
  exact (measurable_norm.inv.comp measurable_snd).sub
    (hk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- The periodized differences are measurable in the configuration. -/
theorem measurable_periodized_pointShort_calProfile (S : Lattice) {u : Phys → ℝ}
    (hu : Measurable u) {X : Type*} [MeasurableSpace X] {a : X → ℝ} (ha : Measurable a)
    {θ : X → Cell} (hθ : Measurable θ) :
    Measurable (fun x => greenPeriodize S (pointShort (bumpChargeProfile u (a x))) (θ x)) := by
  let g : X → Phys → ℝ := fun x => pointShort (bumpChargeProfile u (a x))
  have hpair : Measurable (fun p : X × Phys => (a p.1, p.2)) :=
    (ha.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable (Function.uncurry g) := by
    change Measurable (fun p : X × Phys => pointShort (bumpChargeProfile u (a p.1)) p.2)
    have e : (Function.uncurry (fun a => pointShort (bumpChargeProfile u a))) ∘
        (fun p : X × Phys => (a p.1, p.2)) =
        (fun p => pointShort (bumpChargeProfile u (a p.1)) p.2) := by
      funext p
      rfl
    rw [← e]
    exact (measurable_pointShort_calProfile hu).comp hpair
  have h := Crowding.measurable_periodized_family (X := X) S (g := g) hg hθ
  simpa only [g, greenPeriodize_eq_periodizedSmear] using h

/-- The loss of nuclear attraction, times the squared cutoff, as a sum over all electrons with the
indicator of the ball. -/
theorem CalibratedWindow.nuclear_eq {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) :
    letI := M.fintypeSite
    w.trial.nuclear x = (w.D.cutoff x)^2 * ∑ i : Fin w.D.N,
      (torusBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        (∑ j : Fin 3 → Fin w.D.l, ∑ s : M.Site, M.charge s *
          greenPeriodize w.D.S (pointShort (bumpChargeProfile d.u (w.clip x i)))
            ((x i).1 - nucleusCell M w.D.l w.D.hl j s)) := by
  classical
  let := M.fintypeSite
  simp only [ReplacementTrial.nuclear, nuclearShortLoss, CalibratedWindow.profile_eq]
  apply congrArg ((w.D.cutoff x)^2 * ·)
  simp only [CountWindow.inside, radialCoreLabels, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [Set.indicator_of_mem h, one_mul]
  · rw [Set.indicator_of_notMem h, zero_mul]

/-- The loss of nuclear attraction, times the squared cutoff, is measurable. -/
theorem CalibratedWindow.measurable_nuclear {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ}
    {β : ℝ} (w : CalibratedWindow d M β) : Measurable w.trial.nuclear := by
  classical
  let := M.fintypeSite
  rw [show w.trial.nuclear = _ from funext w.nuclear_eq]
  apply (w.D.cutoff.continuous.measurable.pow_const 2).mul
  apply Finset.measurable_sum _ (fun i _ => ?_)
  have mi : Measurable fun x : SectorConfig w.D.N => (x i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  apply Measurable.mul
  · exact (measurable_const.indicator (measurableSet_radialCoreBall w.D.S w.D.z w.D.t)).comp mi
  apply Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun s _ => ?_))
  apply measurable_const.mul
  exact measurable_periodized_pointShort_calProfile w.D.S d.hu.root_test.1.continuous.measurable
    ((Crowding.continuous_clippedRadius _ _ _ _).measurable.comp (w.mL.comp mi))
    (mi.sub measurable_const)

end ThermalCrystals.Interacting
