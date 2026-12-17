import ThermalCrystals.SharedCountCalibratedSelf
import ThermalCrystals.SharedCountClassicalInputs
import ThermalCrystals.LocalBlobWindowMeasurable

/-!
# The classical pole cover for the calibrated count trial

The point-minus-smear kernel is bounded by the Coulomb kernel truncated at the
smear radius. Periodizing this bound and summing over the nuclei bounds the
near-nuclear short loss by a common Hardy field on the gate support.
-/

noncomputable section
open MeasureTheory Set Finset Metric
open scoped Convolution

namespace ThermalCrystals.PhysicalBoundary

variable {Λ : Lattice}

/-- The Coulomb kernel cut off at radius `R`. -/
def truncCoulomb (R : ℝ) (y : Phys) : ℝ := if ‖y‖ < R then ‖y‖⁻¹ else 0

/-- The periodized truncated Coulomb field of all replicated nuclei. -/
def nuclearTruncField (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) (R : ℝ) (θ : Cell) : ℝ :=
  letI := M.fintypeSite
  ∑ j : Fin 3 → Fin l, ∑ s : M.Site, M.charge s *
    greenPeriodize (Λ.supercell l hl) (truncCoulomb R) (θ - nucleusCell M l hl j s)

/-- At the pole, the point-minus-smear kernel is nonpositive. -/
theorem pointShort_origin_nonpos {a : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ) :
    pointShort ρ 0 ≤ 0 := by
  rw [pointShort, greenBareCoulomb, norm_zero, inv_zero, zero_sub, neg_nonpos, convolution_mul]
  exact integral_nonneg fun y => mul_nonneg (inv_nonneg.mpr (norm_nonneg y)) (hρ.nonneg _)

/-- A smear of radius at most `R` has its short kernel dominated by the
Coulomb kernel truncated at `R`. -/
theorem pointShort_le_truncCoulomb {a R : ℝ} {ρ : Phys → ℝ} (hρ : GreenSmear a ρ)
    (haR : a ≤ R) (y : Phys) : pointShort ρ y ≤ truncCoulomb R y := by
  by_cases hy0 : y = 0
  · subst y
    simpa [truncCoulomb] using pointShort_origin_nonpos hρ
  by_cases hy : ‖y‖ < R
  · rw [truncCoulomb, if_pos hy]
    exact (pointShort_bounds newtonEnclosedMassLaw hρ hy0).2
  · rw [truncCoulomb, if_neg hy]
    exact (pointShort_zero_outside newtonEnclosedMassLaw hρ
      (haR.trans (le_of_not_gt hy))).le

/-- Periodization preserves the truncated-Coulomb majorant. Both series are
summable because only finitely many lattice translates meet the supports. -/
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
      (mem_closedBall_zero_iff.mp (pointShort_support newtonEnclosedMassLaw hρ hne)))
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

/-- **Classical pole cover.** On the support of the calibrated gate, the
near-nuclear short loss is bounded by the common truncated nuclear field at
radius `W*r`. -/
theorem calibrated_nuclearShortLoss_le_nuclearTruncField
    {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) (hx : w.D.gate x ≠ 0) :
    nuclearShortLoss M w.D.l w.D.hl (w.D.inside x) (w.trial.profile x) x ≤
      ∑ i ∈ w.D.inside x, nuclearTruncField M w.D.l w.D.hl (W*w.D.r) (x i).1 := by
  classical
  letI := M.fintypeSite
  unfold nuclearShortLoss nuclearTruncField
  apply Finset.sum_le_sum
  intro i hi
  have hiInside : (x i).1 ∈ radialCoreBall w.D.S w.D.z w.D.t := by
    simpa only [CountWindow.inside, radialCoreLabels, Finset.mem_filter,
      Finset.mem_univ, true_and] using hi
  let e : Fin 1 ↪ Fin w.D.N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have he : ∀ k, (x (e k)).1 ∈ radialCoreBall w.D.S w.D.z w.D.t := by
    intro k
    change (x i).1 ∈ radialCoreBall w.D.S w.D.z w.D.t
    exact hiInside
  obtain ⟨-, -, -, gap, -⟩ := w.lists x hx e he
  have hb : 0 < w.D.A*w.D.K := mul_pos w.D.hA (by linarith [w.D.hK])
  have hℓ : 0 < w.D.ℓ := (RadialCountGate.physical_collar_width w.D.hr hb).1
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
      rw [if_pos hpos]
    rwa [hr] at hs
  have hclip : w.clip x i ≤ W*w.D.r := min_le_right _ _
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro s _
  exact mul_le_mul_of_nonneg_left
    (greenPeriodize_pointShort_le_truncCoulomb w.D.S hsm hclip _) (M.charge_pos s).le

/-- The calibrated profile is jointly measurable in its radius and argument. -/
theorem measurable_calProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (calProfile u)) := by
  have e : Function.uncurry (calProfile u) = fun p : ℝ × Phys =>
      if 0 < p.1 then blobProfile u p.1 0 p.2 else u p.2 ^ 2 := by
    funext p
    rcases p with ⟨a, q⟩
    by_cases h : 0 < a <;> simp [calProfile, h]
  rw [e]
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · simp only [blobProfile, BlobBudget.blobRoot, add_zero, sub_zero]
    exact ((Real.continuous_sqrt.measurable.comp
      ((measurable_fst.pow_const 3).inv)).mul
      (hu.comp (measurable_fst.inv.smul measurable_snd))).pow_const 2
  · exact (hu.comp measurable_snd).pow_const 2

/-- The point-minus-smear kernel of a calibrated profile is jointly measurable
in the profile radius and the evaluation point. -/
theorem measurable_pointShort_calProfile {u : Phys → ℝ} (hu : Measurable u) :
    Measurable (Function.uncurry (fun a => pointShort (calProfile u a))) := by
  let k : (ℝ × Phys) × Phys → ℝ := fun p =>
    ‖p.2‖⁻¹ * calProfile u p.1.1 (p.1.2 - p.2)
  have hk : Measurable k := by
    apply Measurable.mul (measurable_norm.inv.comp measurable_snd)
    exact (measurable_calProfile hu).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))
  change Measurable (fun p : ℝ × Phys =>
    ‖p.2‖⁻¹ - ∫ t, ‖t‖⁻¹ * calProfile u p.1 (p.2 - t))
  exact (measurable_norm.inv.comp measurable_snd).sub
    (hk.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- Periodized calibrated short kernels are measurable in the old configuration. -/
theorem measurable_periodized_pointShort_calProfile (S : Lattice) {u : Phys → ℝ}
    (hu : Measurable u) {X : Type*} [MeasurableSpace X] {a : X → ℝ} (ha : Measurable a)
    {θ : X → Cell} (hθ : Measurable θ) :
    Measurable (fun x => greenPeriodize S (pointShort (calProfile u (a x))) (θ x)) := by
  let g : X → Phys → ℝ := fun x => pointShort (calProfile u (a x))
  have hpair : Measurable (fun p : X × Phys => (a p.1, p.2)) :=
    (ha.comp measurable_fst).prodMk measurable_snd
  have hg : Measurable (Function.uncurry g) := by
    change Measurable (fun p : X × Phys => pointShort (calProfile u (a p.1)) p.2)
    have e : (Function.uncurry (fun a => pointShort (calProfile u a))) ∘
        (fun p : X × Phys => (a p.1, p.2)) =
        (fun p => pointShort (calProfile u (a p.1)) p.2) := by
      funext p
      rfl
    rw [← e]
    exact (measurable_pointShort_calProfile hu).comp hpair
  have h := BlobBudget.measurable_periodized_family (X := X) S (g := g) hg hθ
  simpa only [g, greenPeriodize_eq_periodizedSmear] using h

/-- The gated near-nuclear loss as a sum over all labels, with an indicator of
the inside ball. -/
theorem CalibratedWindow.nuclear_eq {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
    (w : CalibratedWindow d M β) (x : SectorConfig w.D.N) :
    letI := M.fintypeSite
    w.trial.nuclear x = (w.D.gate x)^2 * ∑ i : Fin w.D.N,
      (radialCoreBall w.D.S w.D.z w.D.t).indicator (fun _ => (1:ℝ)) (x i).1 *
        (∑ j : Fin 3 → Fin w.D.l, ∑ s : M.Site, M.charge s *
          greenPeriodize w.D.S (pointShort (calProfile d.u (w.clip x i)))
            ((x i).1 - nucleusCell M w.D.l w.D.hl j s)) := by
  classical
  letI := M.fintypeSite
  simp only [ReplacementTrial.nuclear, nuclearShortLoss, CalibratedWindow.profile_eq]
  apply congrArg ((w.D.gate x)^2 * ·)
  simp only [CountWindow.inside, radialCoreLabels, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · rw [Set.indicator_of_mem h, one_mul]
  · rw [Set.indicator_of_notMem h, zero_mul]

/-- The calibrated gated near-nuclear loss is measurable. -/
theorem CalibratedWindow.measurable_nuclear {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ}
    {β : ℝ} (w : CalibratedWindow d M β) : Measurable w.trial.nuclear := by
  classical
  letI := M.fintypeSite
  rw [show w.trial.nuclear = _ from funext w.nuclear_eq]
  apply (w.D.gate.continuous.measurable.pow_const 2).mul
  apply Finset.measurable_sum _ (fun i _ => ?_)
  have mi : Measurable fun x : SectorConfig w.D.N => (x i).1 :=
    measurable_fst.comp (measurable_pi_apply i)
  apply Measurable.mul
  · exact (measurable_const.indicator (measurableSet_radialCoreBall w.D.S w.D.z w.D.t)).comp mi
  apply Finset.measurable_sum _ (fun j _ => Finset.measurable_sum _ (fun s _ => ?_))
  apply measurable_const.mul
  exact measurable_periodized_pointShort_calProfile w.D.S d.hu.root_test.1.continuous.measurable
    ((BlobBudget.continuous_clippedRadius _ _ _ _).measurable.comp (w.mL.comp mi))
    (mi.sub measurable_const)

end ThermalCrystals.PhysicalBoundary
