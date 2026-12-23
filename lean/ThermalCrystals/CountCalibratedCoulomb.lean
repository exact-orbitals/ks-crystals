module

public import ThermalCrystals.CountCalibratedSlater
public import ThermalCrystals.CountCalibratedClassical
public import ThermalCrystals.CountCalibratedKinetic
public import ThermalCrystals.CountCalibratedCoulombIntegrable
public import ThermalCrystals.GibbsNonvacuity.CoulombKato
public import ThermalCrystals.L2Norm

/-! # The Coulomb energy of the vectors of the calibrated trial

The sum of the Coulomb energies of the trial vectors, weighted by the Gibbs weights, is at most
the Coulomb energy of the postselected state plus the expected classical change
`bumpCoulombChange`, plus a constant times `K^(3/2)`. The positive and negative parts of the
interaction are compared separately at each Gibbs level, so that only finite numbers are
subtracted. -/

@[expose] public noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.Crowding
open Interacting CanonicalOccupations

theorem measurable_fixedSpinSlater {k : ℕ}
    (f : SectorConfig k → Fin k → C(Cell, ℝ))
    (mf : ∀ r : Fin k, Measurable (fun p : SectorConfig k × Cell => f p.1 r p.2)) :
    Measurable (fun q : SectorConfig k × SectorConfig k =>
      fixedSpinTrial (fun i => (q.1 i).2)
        (boxSlater (fun r => (f q.1 r : Cell → ℝ))) q.2) := by
  let word : SectorConfig k → Fin k → Fin 2 := fun z i => (z i).2
  have mw : Measurable word :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have words : Measurable (fun q : SectorConfig k × SectorConfig k => (word q.1, word q.2)) :=
    (mw.comp measurable_fst).prodMk (mw.comp measurable_snd)
  have spin : Measurable (fun p : (Fin k → Fin 2) × (Fin k → Fin 2) =>
      symmetricSpin p.1 p.2) :=
    measurable_of_countable _
  exact (spin.comp words).mul (measurable_window_slater f mf)

/-- Joint measurability of `(z, y') ↦ h.trialWave j z y'` on
`SectorConfig (n + 2) × SectorConfig (n + 2)`. -/
theorem GibbsIntegratedWindowTrial.measurable_trialWave
    {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
    {e : Fin (n + 2) ⊕ Fin m ≃ Fin (M.q * l ^ 3)} {O : Set Phys}
    {E : Set (SectorConfig (n + 2))} {u : Phys → ℝ} {U C : ℝ}
    {a : E → Fin (n + 2) → ℝ} {y : E → Fin (n + 2) → Phys}
    (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (j : WindowOutcome (n + 2)) :
    Measurable (fun q : SectorConfig (n + 2) × SectorConfig (n + 2) =>
      h.trialWave j q.1 q.2) := by
  classical
  obtain ⟨_, mF, _⟩ := Classical.choose_spec (Classical.choose_spec h)
  refine measurable_fixedSpinSlater
    (fun z r => maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i z) r)
    fun r => ?_
  by_cases card : j.2.card = n + 2
  · let enum := (Fintype.equivFinOfCardEq
      (show Fintype.card (↥j.2) = n + 2 from (Fintype.card_coe _).trans card)).symm
    have eqn (p : SectorConfig (n + 2) × Cell) :
        maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i p.1) r p.2 =
          Classical.choose (Classical.choose_spec h) j.1 (enum r).val p.1 p.2 := by
      simp only [maskRows, card, ↓reduceDIte]
      rfl
    rw [show (fun p : SectorConfig (n + 2) × Cell =>
        maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i p.1) r p.2) = _
      from funext eqn]
    exact mF j.1 (enum r).val
  · have eqn (p : SectorConfig (n + 2) × Cell) :
        maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i p.1) r p.2 = 0 := by
      simp only [maskRows, card, ↓reduceDIte, ContinuousMap.zero_apply]
    rw [show (fun p : SectorConfig (n + 2) × Cell =>
        maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i p.1) r p.2) = _
      from funext eqn]
    exact measurable_const

end ThermalCrystals.Crowding

namespace ThermalCrystals.Interacting
open RadialCountCutoff Crowding TraceForm

/-- The constant in front of `K^(3/2)` in the Coulomb estimate. It depends only on the constant
`d.C` of the trial states and on the ratio `A` of the two counts. -/
def calibratedCoulombConst {W : ℝ} (d : CalibratedData W) (A _r : ℝ) : ℝ :=
  max 0 d.C * max 0 A

@[simp]
theorem calibratedCoulombConst_of_pos {W : ℝ} (d : CalibratedData W) {A : ℝ}
    (hA : 0 ≤ A) (r : ℝ) :
    calibratedCoulombConst d A r = max 0 d.C * A := by
  simp [calibratedCoulombConst, max_eq_right hA]

theorem max_zero_mul (a c : ℝ) (hc : 0 ≤ c) :
    max a 0 * c = max (a * c) 0 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_left (mul_nonneg ha hc)]
  · rw [max_eq_right ha, zero_mul, max_eq_right (mul_nonpos_of_nonpos_of_nonneg ha hc)]

private theorem gibbs_ennreal_sum {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    {S : ℕ → ℝ≥0∞} (hfin : ∑' k, ENNReal.ofReal (c k) * S k ≠ ⊤) :
    (∀ k, S k ≠ ⊤) ∧
    Summable (fun k => c k * (S k).toReal) ∧
    (∑' k, ENNReal.ofReal (c k) * S k).toReal = ∑' k, c k * (S k).toReal := by
  have hS (k : ℕ) : S k ≠ ⊤ := by
    intro htop
    have hle : ENNReal.ofReal (c k) * S k ≤ ∑' n, ENNReal.ofReal (c n) * S n :=
      le_tsum (fun n => ENNReal.ofReal (c n) * S n) k
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hc k)).ne'] at hle
    exact hfin (top_le_iff.mp hle)
  have hterm (k : ℕ) : ENNReal.ofReal (c k) * S k = ENNReal.ofReal (c k * (S k).toReal) := by
    rw [ENNReal.ofReal_mul (hc k).le, ENNReal.ofReal_toReal (hS k)]
  simp_rw [hterm] at hfin ⊢
  obtain ⟨hsum, heq⟩ := TraceForm.real_tsum_of_ofReal _
    (fun k => mul_nonneg (hc k).le ENNReal.toReal_nonneg) hfin
  exact ⟨hS, hsum, heq.symm⟩

private theorem cc_configurationLaw_level_hasSum
    {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
    (B : GibbsCell M β l hl) {g : SectorConfig (M.q * l ^ 3) → ℝ}
    (hg_meas : Measurable g) (hi_g : Integrable g B.configurationLaw) :
    let μ_N := fermionConfigMeasure (Λ.supercell l hl) (M.q * l ^ 3)
    (∀ k, Integrable (fun x => g x * ‖B.ψ k x‖ ^ 2) μ_N) ∧
    HasSum (fun k => canonicalGibbs B.levels k * ∫ x, g x * ‖B.ψ k x‖ ^ 2 ∂μ_N)
      (∫ x, g x ∂B.configurationLaw) := by
  intro μ_N
  let c := canonicalGibbs B.levels
  have hdens_aem (k : ℕ) :
      AEMeasurable (fun x => ENNReal.ofReal (‖B.ψ k x‖ ^ 2)) μ_N :=
    ((Lp.aestronglyMeasurable (B.ψ k)).norm.pow 2).aemeasurable.ennreal_ofReal
  have hint_k (k : ℕ) : Integrable (fun x => g x * ‖B.ψ k x‖ ^ 2) μ_N := by
    have hfin_tot : (∫⁻ x, ENNReal.ofReal |g x| ∂B.configurationLaw) ≠ ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi_g.abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_ne_top
    rw [B.configurationLaw_lintegral (fun x => ENNReal.ofReal |g x|)] at hfin_tot
    have hfin_k := (gibbs_ennreal_sum (canonicalGibbs_pos B.levels) hfin_tot).1 k
    have hae_k :
        (fun x => ENNReal.ofReal |g x| * ‖B.ψ k x‖ₑ ^ 2) =
          fun x => ENNReal.ofReal ‖g x * ‖B.ψ k x‖ ^ 2‖ := by
      funext x
      have hψ_enorm : ‖B.ψ k x‖ₑ ^ 2 = ENNReal.ofReal (‖B.ψ k x‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hψ_enorm, ← ENNReal.ofReal_mul (abs_nonneg _), Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (sq_nonneg ‖B.ψ k x‖)]
    rw [hae_k] at hfin_k
    have haesm_k : AEStronglyMeasurable (fun x => g x * ‖B.ψ k x‖ ^ 2) μ_N :=
      hg_meas.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (B.ψ k)).norm.pow 2)
    have hint_norm : Integrable (fun x => ‖g x * ‖B.ψ k x‖ ^ 2‖) μ_N :=
      (lintegral_ofReal_ne_top_iff_integrable haesm_k.norm
        (ae_of_all _ fun _ => norm_nonneg _)).1 hfin_k
    exact (integrable_norm_iff haesm_k).1 hint_norm
  refine ⟨hint_k, ?_⟩
  have hsum := hasSum_integral_measure (f := g)
    (μ := fun k => ENNReal.ofReal (c k) •
      μ_N.withDensity (fun x => ENNReal.ofReal (‖B.ψ k x‖ ^ 2))) hi_g
  refine hsum.congr_fun fun k => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (canonicalGibbs_pos B.levels k).le,
    smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul₀ (hdens_aem k)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-- The positive (`sgn = 1`) or negative (`sgn = -1`) part of the Coulomb energy, averaged over
the new inside positions of the trial state that belongs to the old inside positions `z`, with the
outside electrons at `b`. -/
def chartInsideRealPart (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ)
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) : ℝ :=
  let tr := w.banks (placementChart I) d.hu d.ub
  let p := Classical.choose tr
  let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
  ∑' j, p j z *
    ∫ y', max (sgn * Ve (chamberJoin (placementChart I) (y', b))) 0 *
      ‖(tr.trialWave j z y' : ℂ)‖ ^ 2
      ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)

/-- The positive or negative part of the Coulomb energy of the trial vectors made from the Gibbs
level `k`, summed over all sets of inside labels. -/
def levelKetCoulombPart (sgn : ℝ) (k : ℕ) : ℝ≥0∞ :=
  let O := torusBall w.D.S w.D.z w.D.t
  ∑' I : CrowdedLabels (M.q * w.D.l ^ 3) 2,
    ∫⁻ z in directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2),
      ∫⁻ b, ENNReal.ofReal (w.chartInsideRealPart I sgn z b *
        ‖chamberColumn w.D.S (placementChart I) O (w.D.level k) z b‖ ^ 2)
        ∂fermionConfigMeasure w.D.S (outerCount I.val)
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)

theorem chartInsideRealPart_nonneg (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ)
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    0 ≤ w.chartInsideRealPart I sgn z b := by
  let tr := w.banks (placementChart I) d.hu d.ub
  obtain ⟨_, _, range, _, _⟩ := Classical.choose_spec (Classical.choose_spec tr)
  exact tsum_nonneg fun j => mul_nonneg (range j z).1
    (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))

theorem chartInsideRealPart_eq_zero_of_notMem
    (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ)
    {z : SectorConfig (innerCount I.val - 2 + 2)}
    (hz : z ∉ directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ
      (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    w.chartInsideRealPart I sgn z b = 0 := by
  let tr := w.banks (placementChart I) d.hu d.ub
  unfold chartInsideRealPart
  convert tsum_zero with j
  change Classical.choose tr j z * _ = 0
  rw [tr.prob_eq_zero_of_notMem j hz, zero_mul]

theorem chartInsideRealPart_summable (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ)
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    let tr := w.banks (placementChart I) d.hu d.ub
    let p := Classical.choose tr
    let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    Summable (fun j => p j z *
      ∫ y', max (sgn * Ve (chamberJoin (placementChart I) (y', b))) 0 *
        ‖(tr.trialWave j z y' : ℂ)‖ ^ 2
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) := by
  classical
  intro tr p Ve
  let E := directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2)
  by_cases hz : z ∈ E
  · let zE : E := ⟨z, hz⟩
    let t := bumpModeCount (max 1 (64 * d.U ^ 2))
      (fun i => (clippedRadius w.D.z w.D.t W w.D.r (w.L (z i).1)) ^ (-(6 / 5) : ℝ))
    let incl : Finset (WindowRowIndex t) ↪ WindowOutcome (innerCount I.val - 2 + 2) :=
      ⟨fun J => ⟨t, J⟩, fun _ _ h => by cases h; rfl⟩
    let s := Finset.univ.map incl
    refine summable_of_ne_finset_zero (s := s) fun j hj => ?_
    obtain ⟨t', J⟩ := j
    have hne : t' ≠ t := by
      intro heq
      subst heq
      exact hj (Finset.mem_map.mpr ⟨J, Finset.mem_univ _, rfl⟩)
    have hp0 : p ⟨t', J⟩ z = 0 := tr.prob_eq_zero_of_ne_alloc zE ⟨t', J⟩ hne
    simp [hp0]
  · refine (summable_zero (α := ℝ)).congr fun j => ?_
    have hp0 : p j z = 0 := tr.prob_eq_zero_of_notMem j hz
    rw [hp0, zero_mul]

private theorem cc_chart_slater_part_integrable
    (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ)
    (j : WindowOutcome (innerCount I.val - 2 + 2))
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    let tr := w.banks (placementChart I) d.hu d.ub
    let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    Integrable
      (fun y' => max (sgn * Ve (chamberJoin (placementChart I) (y', b))) 0 *
        ‖(tr.trialWave j z y' : ℂ)‖ ^ 2)
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) := by
  intro tr Ve
  have hbase := w.chart_slater_coulomb_integrable I j z b
  refine ((hbase.const_mul sgn).sup (integrable_zero _ _ _)).congr (ae_of_all _ fun y' => ?_)
  dsimp only [Pi.sup_apply, Pi.zero_apply]
  rw [← mul_assoc, ← max_zero_mul _ _ (sq_nonneg _)]

theorem ofReal_chartInsideRealPart (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ)
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    let tr := w.banks (placementChart I) d.hu d.ub
    let p := Classical.choose tr
    let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    ENNReal.ofReal (w.chartInsideRealPart I sgn z b) =
      ∑' j, ENNReal.ofReal (p j z) *
        ∫⁻ y', ENNReal.ofReal
          (max (sgn * Ve (chamberJoin (placementChart I) (y', b))) 0 *
            ‖(tr.trialWave j z y' : ℂ)‖ ^ 2)
          ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  intro tr p Ve
  obtain ⟨_, _, range, _, _⟩ := Classical.choose_spec (Classical.choose_spec tr)
  have hnn (j : WindowOutcome (innerCount I.val - 2 + 2)) :
      0 ≤ p j z *
        ∫ y', max (sgn * Ve (chamberJoin (placementChart I) (y', b))) 0 *
          ‖(tr.trialWave j z y' : ℂ)‖ ^ 2
          ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) :=
    mul_nonneg (range j z).1 (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))
  unfold chartInsideRealPart
  rw [ENNReal.ofReal_tsum_of_nonneg hnn (w.chartInsideRealPart_summable I sgn z b)]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_mul (range j z).1,
    ofReal_integral_eq_lintegral_ofReal (w.cc_chart_slater_part_integrable I sgn j z b)
      (ae_of_all _ fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))]

theorem chartInsideRealPart_sub_eq (I : CrowdedLabels (M.q * w.D.l ^ 3) 2)
    (z : directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val)) :
    let tr := w.banks (placementChart I) d.hu d.ub
    let p := Classical.choose tr
    let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
    w.chartInsideRealPart I 1 z.val b - w.chartInsideRealPart I (-1) z.val b =
      ∑' j, p j z.val *
        ∫ y', Ve (chamberJoin (placementChart I) (y', b)) *
          ‖(tr.trialWave j z.val y' : ℂ)‖ ^ 2
          ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  intro tr p Ve
  unfold chartInsideRealPart
  rw [← (w.chartInsideRealPart_summable I 1 z.val b).tsum_sub
    (w.chartInsideRealPart_summable I (-1) z.val b)]
  refine tsum_congr fun j => ?_
  rw [← mul_sub, ← integral_sub (w.cc_chart_slater_part_integrable I 1 j z.val b)
    (w.cc_chart_slater_part_integrable I (-1) j z.val b)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y' => ?_)
  dsimp only
  rw [one_mul, neg_one_mul, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

/-- For one set of inside labels and one eigenfunction, the positive or negative part of the
Coulomb energy of the trial vectors is the integral of `chartInsideRealPart` against the old
positions. -/
theorem multDensity_coulomb_part_eq (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) (sgn : ℝ) (k : ℕ) :
    ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose (w.banks (placementChart I) d.hu d.ub) j z) *
          (w.banks (placementChart I) d.hu d.ub).multDensity w.D.cutoff w.D.cutoff_le
            (fun x => max (sgn * coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq) x) 0) k j z
          ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) =
      ∫⁻ z in directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2),
        ∫⁻ b, ENNReal.ofReal (w.chartInsideRealPart I sgn z b *
          ‖chamberColumn w.D.S (placementChart I) (torusBall w.D.S w.D.z w.D.t)
            (w.D.level k) z b‖ ^ 2)
          ∂fermionConfigMeasure w.D.S (outerCount I.val)
          ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  let S := w.D.S
  let O := torusBall S w.D.z w.D.t
  have mO : MeasurableSet O := measurableSet_radialCoreBall S w.D.z w.D.t
  let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
  let V_s : SectorConfig w.D.N → ℝ := fun x => max (sgn * Ve x) 0
  have mV_s : Measurable V_s :=
    ((GibbsNonvacuity.coulomb_measurable M w.D.l w.D.hl (evenGreen_measurable w.D.B.green_eq)).const_mul sgn).max
      measurable_const
  let n := innerCount I.val - 2
  let m := outerCount I.val
  let e := placementChart I
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  have mE : MeasurableSet E :=
    measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let tr := w.banks e d.hu d.ub
  let p := Classical.choose tr
  obtain ⟨mp, _⟩ := Classical.choose_spec (Classical.choose_spec tr)
  let μ_in := fermionConfigMeasure S (n + 2)
  let μ_out := fermionConfigMeasure S m
  have hmult_pos : 0 < windowMultiplicity e := windowMultiplicity_pos e
  change ENNReal.ofReal (windowMultiplicity e)⁻¹ *
      (∑' j, ∫⁻ z, ENNReal.ofReal (p j z) * tr.multDensity w.D.cutoff w.D.cutoff_le V_s k j z ∂μ_in) =
    ∫⁻ z in E, ∫⁻ b, ENNReal.ofReal (w.chartInsideRealPart I sgn z b *
      ‖chamberColumn S e O (w.D.level k) z b‖ ^ 2) ∂μ_out ∂μ_in
  have mcol : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
      ENNReal.ofReal (‖chamberColumn S e O (w.D.level k) q.1 q.2‖ ^ 2)) :=
    ((measurable_chamberColumn S e O mO (w.D.level k)).norm.pow_const 2).ennreal_ofReal
  have minner_meas (j : WindowOutcome (n + 2)) :
      Measurable (fun r : (SectorConfig (n + 2) × SectorConfig m) × SectorConfig (n + 2) =>
        ENNReal.ofReal (V_s (chamberJoin e (r.2, r.1.2)) *
          ‖(tr.trialWave j r.1.1 r.2 : ℂ)‖ ^ 2)) := by
    have m1 : Measurable (fun r : (SectorConfig (n + 2) × SectorConfig m) × SectorConfig (n + 2) =>
        V_s (chamberJoin e (r.2, r.1.2))) :=
      mV_s.comp ((chamberJoin e).measurable.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have m2 : Measurable (fun r : (SectorConfig (n + 2) × SectorConfig m) × SectorConfig (n + 2) =>
        ‖(tr.trialWave j r.1.1 r.2 : ℂ)‖ ^ 2) :=
      ((Complex.continuous_ofReal.measurable.comp
        ((tr.measurable_trialWave j).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).norm).pow_const 2
    exact (m1.mul m2).ennreal_ofReal
  have m_int_y (j : WindowOutcome (n + 2)) :
      Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
        ∫⁻ y', ENNReal.ofReal (V_s (chamberJoin e (y', q.2)) *
          ‖(tr.trialWave j q.1 y' : ℂ)‖ ^ 2) ∂μ_in) :=
    (minner_meas j).lintegral_prod_right'
  have m_term_zb (j : WindowOutcome (n + 2)) :
      Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
        (ENNReal.ofReal (p j q.1) *
          ∫⁻ y', ENNReal.ofReal (V_s (chamberJoin e (y', q.2)) *
            ‖(tr.trialWave j q.1 y' : ℂ)‖ ^ 2) ∂μ_in) *
          ENNReal.ofReal (‖chamberColumn S e O (w.D.level k) q.1 q.2‖ ^ 2)) :=
    (((mp j).ennreal_ofReal.comp measurable_fst).mul (m_int_y j)).mul mcol
  have hterm_j (j : WindowOutcome (n + 2)) (z : SectorConfig (n + 2)) :
      ENNReal.ofReal (p j z) * tr.multDensity w.D.cutoff w.D.cutoff_le V_s k j z =
        ENNReal.ofReal (windowMultiplicity e) *
          ∫⁻ b, (ENNReal.ofReal (p j z) *
            ∫⁻ y', ENNReal.ofReal (V_s (chamberJoin e (y', b)) *
              ‖(tr.trialWave j z y' : ℂ)‖ ^ 2) ∂μ_in) *
            ENNReal.ofReal (‖chamberColumn S e O (w.D.level k) z b‖ ^ 2) ∂μ_out := by
    unfold GibbsIntegratedWindowTrial.multDensity
    change ENNReal.ofReal (p j z) *
        (ENNReal.ofReal (windowMultiplicity e) *
          ∫⁻ y', ∫⁻ b, ENNReal.ofReal (V_s (chamberJoin e (y', b)) *
            (‖(tr.trialWave j z y' : ℂ)‖ ^ 2 *
              ‖chamberColumn S e O (w.D.level k) z b‖ ^ 2)) ∂μ_out ∂μ_in) = _
    rw [mul_left_comm (ENNReal.ofReal (p j z)) (ENNReal.ofReal (windowMultiplicity e))]
    congr 1
    have m_yb : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
        ENNReal.ofReal (V_s (chamberJoin e (q.1, q.2)) *
          (‖(tr.trialWave j z q.1 : ℂ)‖ ^ 2 *
            ‖chamberColumn S e O (w.D.level k) z q.2‖ ^ 2))) := by
      have m1 : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
          V_s (chamberJoin e (q.1, q.2)) * ‖(tr.trialWave j z q.1 : ℂ)‖ ^ 2) :=
        (mV_s.comp (chamberJoin e).measurable).mul
          (((Complex.continuous_ofReal.measurable.comp
            ((tr.measurable_trialWave j).comp
              (measurable_const.prodMk measurable_fst))).norm).pow_const 2)
      have m2 : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
          ‖chamberColumn S e O (w.D.level k) z q.2‖ ^ 2) :=
        (((measurable_chamberColumn S e O mO (w.D.level k)).comp
          (measurable_const.prodMk measurable_snd)).norm).pow_const 2
      have heq_yb : (fun q : SectorConfig (n + 2) × SectorConfig m =>
          ENNReal.ofReal (V_s (chamberJoin e (q.1, q.2)) *
            (‖(tr.trialWave j z q.1 : ℂ)‖ ^ 2 *
              ‖chamberColumn S e O (w.D.level k) z q.2‖ ^ 2))) =
        fun q => ENNReal.ofReal ((V_s (chamberJoin e (q.1, q.2)) *
          ‖(tr.trialWave j z q.1 : ℂ)‖ ^ 2) *
            ‖chamberColumn S e O (w.D.level k) z q.2‖ ^ 2) :=
        funext fun _ => by rw [mul_assoc]
      rw [heq_yb]
      exact (m1.mul m2).ennreal_ofReal
    rw [lintegral_lintegral_swap m_yb.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun b => ?_
    have hsplit (y' : SectorConfig (n + 2)) :
        ENNReal.ofReal (V_s (chamberJoin e (y', b)) *
          (‖(tr.trialWave j z y' : ℂ)‖ ^ 2 *
            ‖chamberColumn S e O (w.D.level k) z b‖ ^ 2)) =
        ENNReal.ofReal (V_s (chamberJoin e (y', b)) * ‖(tr.trialWave j z y' : ℂ)‖ ^ 2) *
          ENNReal.ofReal (‖chamberColumn S e O (w.D.level k) z b‖ ^ 2) := by
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
    rw [lintegral_congr hsplit, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_assoc]
  have htsum_j :
      (∑' j, ∫⁻ z, ENNReal.ofReal (p j z) * tr.multDensity w.D.cutoff w.D.cutoff_le V_s k j z ∂μ_in) =
      ENNReal.ofReal (windowMultiplicity e) *
        ∑' j, ∫⁻ z, ∫⁻ b, (ENNReal.ofReal (p j z) *
          ∫⁻ y', ENNReal.ofReal (V_s (chamberJoin e (y', b)) *
            ‖(tr.trialWave j z y' : ℂ)‖ ^ 2) ∂μ_in) *
          ENNReal.ofReal (‖chamberColumn S e O (w.D.level k) z b‖ ^ 2) ∂μ_out ∂μ_in := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [lintegral_congr (hterm_j j), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [htsum_j, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmult_pos.le),
    inv_mul_cancel₀ hmult_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [← lintegral_tsum fun j => (m_term_zb j).lintegral_prod_right'.aemeasurable]
  rw [← lintegral_indicator mE]
  refine lintegral_congr fun z => ?_
  have hm_b (j : WindowOutcome (n + 2)) :
      AEMeasurable
        (fun b => (ENNReal.ofReal (p j z) *
          ∫⁻ y', ENNReal.ofReal (V_s (chamberJoin e (y', b)) *
            ‖(tr.trialWave j z y' : ℂ)‖ ^ 2) ∂μ_in) *
          ENNReal.ofReal (‖chamberColumn S e O (w.D.level k) z b‖ ^ 2)) μ_out :=
    ((m_term_zb j).comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [← lintegral_tsum hm_b]
  by_cases hz : z ∈ E
  · rw [indicator_of_mem hz]
    refine lintegral_congr fun b => ?_
    rw [ENNReal.tsum_mul_right, ← w.ofReal_chartInsideRealPart I sgn z b,
      ← ENNReal.ofReal_mul (w.chartInsideRealPart_nonneg I sgn z b)]
  · rw [indicator_of_notMem hz]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun b => ?_)
    dsimp only [Pi.zero_apply]
    rw [ENNReal.tsum_mul_right, ← w.ofReal_chartInsideRealPart I sgn z b,
      w.chartInsideRealPart_eq_zero_of_notMem I sgn hz b, ENNReal.ofReal_zero, zero_mul]

/-- The positive and the negative part of the Coulomb energy of all trial vectors is the sum over
the Gibbs levels of `levelKetCoulombPart`, with the Gibbs weights. -/
theorem ketTrace_coulomb_parts_eq_levels (sgn : ℝ) :
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
        (max (sgn * coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2)
        ∂fermionConfigMeasure w.D.S w.D.N) =
      ∑' k, ENNReal.ofReal (canonicalGibbs w.D.B.levels k) * w.levelKetCoulombPart sgn k := by
  rw [w.ketTrace_coulomb_parts sgn]
  let S := w.D.S
  let O := torusBall S w.D.z w.D.t
  let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
  let V_s : SectorConfig w.D.N → ℝ := fun x => max (sgn * Ve x) 0
  have hchart (I : CrowdedLabels (M.q * w.D.l ^ 3) 2) :
      ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        (∑' k, ENNReal.ofReal (canonicalGibbs w.D.B.levels k) *
          ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose (w.banks (placementChart I) d.hu d.ub) j z) *
            (w.banks (placementChart I) d.hu d.ub).multDensity w.D.cutoff w.D.cutoff_le V_s k j z
            ∂fermionConfigMeasure S (innerCount I.val - 2 + 2)) =
      ∑' k, ENNReal.ofReal (canonicalGibbs w.D.B.levels k) *
        ∫⁻ z in directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2),
          ∫⁻ b, ENNReal.ofReal (w.chartInsideRealPart I sgn z b *
            ‖chamberColumn S (placementChart I) O (w.D.level k) z b‖ ^ 2)
            ∂fermionConfigMeasure S (outerCount I.val)
            ∂fermionConfigMeasure S (innerCount I.val - 2 + 2) := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹), mul_assoc]
    exact congrArg _ (w.multDensity_coulomb_part_eq I sgn k)
  rw [tsum_congr hchart, tsum_comm]
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_left]
  rfl

/-- The upper bound for the Coulomb energy of the trial at a configuration: the old energy, its
change `bumpCoulombChange`, and the remainder, formed with the even Borel representative of the
Green function. -/
def levelComparisonWeight (x : SectorConfig w.D.N) : ℝ :=
  let Ge := evenGreen w.D.B.green_eq
  coulomb M w.D.l w.D.hl Ge x +
    bumpCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x +
    calibratedCoulombConst d w.D.A w.D.r * w.D.K ^ (3 / 2 : ℝ)

theorem measurable_levelComparisonWeight : Measurable w.levelComparisonWeight :=
  ((GibbsNonvacuity.coulomb_measurable M w.D.l w.D.hl (evenGreen_measurable w.D.B.green_eq)).add
    w.measurable_bumpCoulombChange_even).add measurable_const

/-- On the support of the cutoff the averaged Coulomb energy of the trial is at most
`levelComparisonWeight`, stated with the positive and negative parts on separate sides. -/
theorem chartInsideRealPart_le_levelComparisonWeight
    (I : CrowdedLabels (M.q * w.D.l ^ 3) 2)
    (z : directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2))
    (b : SectorConfig (outerCount I.val))
    (hz : z.val ∈ chamberPositions (torusBall w.D.S w.D.z w.D.t))
    (hb : b ∈ chamberPositions (torusBall w.D.S w.D.z w.D.t)ᶜ)
    (hgate : w.D.cutoff (chamberJoin (placementChart I) (z.val, b)) ≠ 0) :
    let x := chamberJoin (placementChart I) (z.val, b)
    w.chartInsideRealPart I 1 z.val b + max (-w.levelComparisonWeight x) 0 ≤
      w.chartInsideRealPart I (-1) z.val b + max (w.levelComparisonWeight x) 0 := by
  intro x
  let e := placementChart I
  let Ge := evenGreen w.D.B.green_eq
  have h1 := w.chart_slater_coulomb_le I z b
  dsimp only at h1
  rw [← w.chartInsideRealPart_sub_eq I z b] at h1
  change w.chartInsideRealPart I 1 z.val b - w.chartInsideRealPart I (-1) z.val b ≤
    (w.banks e d.hu d.ub).interactionsRHS z b + exteriorCoulomb M w.D.l w.D.hl Ge b at h1
  have h2 := w.interactionsRHS_sub_insidePoint_eq I z b hz hb
  have h3 := coulomb_chamberJoin_eq M w.D.l w.D.hl (evenGreen_neg w.D.B.green_eq) e z.val b
  have hxI : x ∈ labelRegion I.val (torusBall w.D.S w.D.z w.D.t) := by
    rw [← placementChart_labels I]
    exact (chamberJoin_mem_labelChamber e (torusBall w.D.S w.D.z w.D.t) (z.val, b)).mpr
      ⟨hz, hb⟩
  have h4 := w.interactions_error_le I x hgate hxI
  rw [← calibratedCoulombConst_of_pos d w.D.hA.le w.D.r] at h4
  have hsplit : w.levelComparisonWeight x =
      max (w.levelComparisonWeight x) 0 - max (-w.levelComparisonWeight x) 0 :=
    (max_zero_sub_max_neg_zero_eq_self _).symm
  have hdef : w.levelComparisonWeight x =
      coulomb M w.D.l w.D.hl Ge x +
        bumpCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x +
        calibratedCoulombConst d w.D.A w.D.r * w.D.K ^ (3 / 2 : ℝ) := rfl
  linarith [h1, h2, h3, h4, hsplit, hdef]

/-- The comparison of the Coulomb energies at one Gibbs level, with the positive and negative
parts on separate sides. -/
theorem levelKetCoulombPart_add_le (k : ℕ) :
    w.levelKetCoulombPart 1 k +
      (∫⁻ x, ENNReal.ofReal (max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2)
        ∂fermionConfigMeasure w.D.S w.D.N) ≤
    w.levelKetCoulombPart (-1) k +
      (∫⁻ x, ENNReal.ofReal (max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2)
        ∂fermionConfigMeasure w.D.S w.D.N) := by
  let S := w.D.S
  let O := torusBall S w.D.z w.D.t
  have mO : MeasurableSet O := measurableSet_radialCoreBall S w.D.z w.D.t
  let Fplus : SectorConfig w.D.N → ℝ := fun x => max (w.levelComparisonWeight x) 0
  let Fminus : SectorConfig w.D.N → ℝ := fun x => max (-w.levelComparisonWeight x) 0
  have mFp : Measurable Fplus := w.measurable_levelComparisonWeight.max measurable_const
  have mFm : Measurable Fminus := w.measurable_levelComparisonWeight.neg.max measurable_const
  rw [← Crowding.CalibratedWindow.placement_lintegral w Fminus mFm k,
    ← Crowding.CalibratedWindow.placement_lintegral w Fplus mFp k]
  unfold levelKetCoulombPart
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun I => ?_
  let n := innerCount I.val - 2
  let m := outerCount I.val
  let e := placementChart I
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  have mE : MeasurableSet E :=
    measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let μ_in := fermionConfigMeasure S (n + 2)
  let μ_out := fermionConfigMeasure S m
  have m_col_sq : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
      ‖chamberColumn S e O (w.D.level k) q.1 q.2‖ ^ 2) :=
    ((measurable_chamberColumn S e O mO (w.D.level k)).norm).pow_const 2
  have m_fm_zb : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
      ENNReal.ofReal (Fminus (chamberJoin e q) *
        ‖chamberColumn S e O (w.D.level k) q.1 q.2‖ ^ 2)) :=
    ((mFm.comp (chamberJoin e).measurable).mul m_col_sq).ennreal_ofReal
  have m_fp_zb : Measurable (fun q : SectorConfig (n + 2) × SectorConfig m =>
      ENNReal.ofReal (Fplus (chamberJoin e q) *
        ‖chamberColumn S e O (w.D.level k) q.1 q.2‖ ^ 2)) :=
    ((mFp.comp (chamberJoin e).measurable).mul m_col_sq).ennreal_ofReal
  rw [← lintegral_add_right' _ m_fm_zb.lintegral_prod_right'.aemeasurable,
    ← lintegral_add_right' _ m_fp_zb.lintegral_prod_right'.aemeasurable]
  have hrep : ⇑(w.D.level k) =ᵐ[fermionConfigMeasure S w.D.N]
      fun x => (w.D.cutoff x : ℂ) * w.D.B.ψ k x := by
    unfold CountWindow.level GibbsCell.radialTruncatedEigenfunction
    exact MemLp.coeFn_toLp _
  have hprod : ∀ᵐ q : SectorConfig (n + 2) × SectorConfig m ∂μ_in.prod μ_out,
      w.D.level k (chamberJoin e q) =
        (w.D.cutoff (chamberJoin e q) : ℂ) * w.D.B.ψ k (chamberJoin e q) :=
    (chamberJoin_preserving S e).quasiMeasurePreserving.ae hrep
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hprod), ae_restrict_mem mE]
    with z hz hzE
  have hm_fm_b : AEMeasurable (fun y => ENNReal.ofReal
      (Fminus (chamberJoin e (z, y)) * ‖chamberColumn S e O (w.D.level k) z y‖ ^ 2)) μ_out :=
    (m_fm_zb.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hm_fp_b : AEMeasurable (fun y => ENNReal.ofReal
      (Fplus (chamberJoin e (z, y)) * ‖chamberColumn S e O (w.D.level k) z y‖ ^ 2)) μ_out :=
    (m_fp_zb.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [← lintegral_add_right' _ hm_fm_b, ← lintegral_add_right' _ hm_fp_b]
  refine lintegral_mono_ae (hz.mono fun b hb => ?_)
  let col_sq := ‖chamberColumn S e O (w.D.level k) z b‖ ^ 2
  have hcol_nn : 0 ≤ col_sq := sq_nonneg _
  rw [← ENNReal.ofReal_add
      (mul_nonneg (w.chartInsideRealPart_nonneg I 1 z b) hcol_nn)
      (mul_nonneg (le_max_right _ _) hcol_nn),
    ← ENNReal.ofReal_add
      (mul_nonneg (w.chartInsideRealPart_nonneg I (-1) z b) hcol_nn)
      (mul_nonneg (le_max_right _ _) hcol_nn),
    ← add_mul, ← add_mul]
  by_cases hch : (z, b) ∈ (chamberPositions O) ×ˢ (chamberPositions Oᶜ)
  · by_cases hg : w.D.cutoff (chamberJoin e (z, b)) = 0
    · have hcol0 : col_sq = 0 := by
        simp [col_sq, chamberColumn, hch, hb, hg]
      rw [hcol0, mul_zero, mul_zero]
    · exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (w.chartInsideRealPart_le_levelComparisonWeight I ⟨z, hzE⟩ b hch.1 hch.2 hg)
          hcol_nn)
  · have hcol0 : col_sq = 0 := by
      simp [col_sq, chamberColumn, hch]
    rw [hcol0, mul_zero, mul_zero]

/-- The expected change of the Coulomb energy is the sum over the Gibbs levels, with the Gibbs
weights. -/
theorem trial_coulomb_level_hasSum (iC : Integrable w.trial.coulomb w.D.ν) :
    let Δe := fun x => bumpCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
      (w.D.inside x) (w.trial.profile x) x
    (∀ k, Integrable (fun x => Δe x * ‖w.D.level k x‖ ^ 2)
      (fermionConfigMeasure w.D.S w.D.N)) ∧
    HasSum (fun k => canonicalGibbs w.D.B.levels k *
      ∫ x, Δe x * ‖w.D.level k x‖ ^ 2 ∂fermionConfigMeasure w.D.S w.D.N)
      (∫ x, w.trial.coulomb x ∂w.D.ν) := by
  intro Δe
  let μ_N := fermionConfigMeasure w.D.S w.D.N
  let g : SectorConfig w.D.N → ℝ := fun x => (w.D.cutoff x) ^ 2 * Δe x
  have hg_meas : Measurable g :=
    (w.D.cutoff.continuous.measurable.pow_const 2).mul w.measurable_bumpCoulombChange_even
  have hi_g : Integrable g w.D.B.configurationLaw :=
    iC.congr w.bumpCoulombChange_even_ae_eq.2.symm
  obtain ⟨hint_ψ, hsum_ψ⟩ := cc_configurationLaw_level_hasSum w.D.B hg_meas hi_g
  have hrep_level (k : ℕ) :
      (fun x => Δe x * ‖w.D.level k x‖ ^ 2) =ᵐ[μ_N]
        fun x => g x * ‖w.D.B.ψ k x‖ ^ 2 := by
    have hrep : ⇑(w.D.level k) =ᵐ[μ_N] fun x => (w.D.cutoff x : ℂ) * w.D.B.ψ k x := by
      unfold CountWindow.level GibbsCell.radialTruncatedEigenfunction
      exact MemLp.coeFn_toLp _
    refine hrep.mono fun x hx => ?_
    dsimp only [g]
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine ⟨fun k => (hint_ψ k).congr (hrep_level k).symm, ?_⟩
  have hgoal_eq : (∫ x, g x ∂w.D.B.configurationLaw) = ∫ x, w.trial.coulomb x ∂w.D.ν :=
    integral_congr_ae w.bumpCoulombChange_even_ae_eq.2
  rw [← hgoal_eq]
  exact hsum_ψ.congr_fun fun k =>
    congrArg (canonicalGibbs w.D.B.levels k * ·) (integral_congr_ae (hrep_level k))

/-- The comparison of the Coulomb energies at one Gibbs level in real numbers: the Coulomb energy
of the trial vectors made from the level is at most the old energy plus its classical change plus
the remainder. -/
theorem level_coulomb_le (k : ℕ) :
    (w.levelKetCoulombPart 1 k).toReal - (w.levelKetCoulombPart (-1) k).toReal ≤
      w.D.coulForm (w.D.level k) +
        (∫ x, bumpCoulombChange M w.D.l w.D.hl (evenGreen w.D.B.green_eq) (w.D.inside x)
          (w.trial.profile x) x * ‖w.D.level k x‖ ^ 2 ∂fermionConfigMeasure w.D.S w.D.N) +
        calibratedCoulombConst d w.D.A w.D.r * w.D.K^(3/2:ℝ) * ‖w.D.level k‖^2 := by
  have hfin : CalibratedKetCoulombFinite d M β := calibratedKetCoulombFinite
  have iC : Integrable w.trial.coulomb w.D.ν := (hfin w).1
  obtain ⟨fp, fn⟩ := (hfin w).2 ((calibrated_ket_kinetic d M β w).1)
  let S := w.D.S
  let μ_N := fermionConfigMeasure S w.D.N
  let c := canonicalGibbs w.D.B.levels
  let Ge := evenGreen w.D.B.green_eq
  let Ve := coulomb M w.D.l w.D.hl Ge
  let Δe := fun x => bumpCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x
  let CE_const := calibratedCoulombConst d w.D.A w.D.r * w.D.K ^ (3 / 2 : ℝ)
  have hpos_eq :
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N) =
        ∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart 1 k := by
    simpa only [one_mul] using w.ketTrace_coulomb_parts_eq_levels 1
  have hneg_eq :
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N) =
        ∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart (-1) k := by
    simpa only [neg_one_mul] using w.ketTrace_coulomb_parts_eq_levels (-1)
  have fp' : (∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart 1 k) ≠ ⊤ := hpos_eq ▸ fp
  have fn' : (∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart (-1) k) ≠ ⊤ := hneg_eq ▸ fn
  have hSk_pos := (gibbs_ennreal_sum (canonicalGibbs_pos w.D.B.levels) fp').1
  have hSk_neg := (gibbs_ennreal_sum (canonicalGibbs_pos w.D.B.levels) fn').1
  obtain ⟨hΔ_int, _⟩ := w.trial_coulomb_level_hasSum iC
  have hVe_ae :
      (fun x => coulomb M w.D.l w.D.hl w.D.B.green x * ‖w.D.level k x‖ ^ 2) =ᵐ[μ_N]
        fun x => Ve x * ‖w.D.level k x‖ ^ 2 :=
    (coulomb_congr_ae M w.D.l w.D.hl (evenGreen_ae w.D.B.green_eq).symm).mono fun x hx =>
      congrArg (· * ‖w.D.level k x‖ ^ 2) hx
  have hVe_int : Integrable (fun x => Ve x * ‖w.D.level k x‖ ^ 2) μ_N :=
    ((w.D.B.level_truncated_form w.D.cutoff w.J w.D.cutoff_le k).1).congr hVe_ae
  have hVe_val : (∫ x, Ve x * ‖w.D.level k x‖ ^ 2 ∂μ_N) = w.D.coulForm (w.D.level k) :=
    integral_congr_ae hVe_ae.symm
  have hCE_int : Integrable (fun x => CE_const * ‖w.D.level k x‖ ^ 2) μ_N :=
    (integrable_norm_sq_Lp (w.D.level k)).const_mul CE_const
  have hCE_val : (∫ x, CE_const * ‖w.D.level k x‖ ^ 2 ∂μ_N) =
      CE_const * ‖w.D.level k‖ ^ 2 := by
    rw [integral_const_mul, integral_norm_sq_Lp]
  have hF_int : Integrable (fun x => w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2) μ_N := by
    refine ((hVe_int.add (hΔ_int k)).add hCE_int).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply, CalibratedWindow.levelComparisonWeight, Ve, Δe, CE_const, Ge]
    ring
  have hF_val : (∫ x, w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2 ∂μ_N) =
      w.D.coulForm (w.D.level k) +
        (∫ x, Δe x * ‖w.D.level k x‖ ^ 2 ∂μ_N) +
        CE_const * ‖w.D.level k‖ ^ 2 := by
    have h12_int : Integrable
        (fun x => Ve x * ‖w.D.level k x‖ ^ 2 + Δe x * ‖w.D.level k x‖ ^ 2) μ_N :=
      hVe_int.add (hΔ_int k)
    have heq : (fun x => w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2) =
        fun x => (Ve x * ‖w.D.level k x‖ ^ 2 + Δe x * ‖w.D.level k x‖ ^ 2) +
          CE_const * ‖w.D.level k x‖ ^ 2 := by
      funext x
      dsimp only [CalibratedWindow.levelComparisonWeight, Ve, Δe, CE_const, Ge]
      ring
    rw [heq, integral_add h12_int hCE_int,
      integral_add hVe_int (hΔ_int k), hVe_val, hCE_val]
  have hFp_int :
      Integrable (fun x => max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) μ_N := by
    refine (hF_int.sup (integrable_zero _ _ _)).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.sup_apply, Pi.zero_apply]
    exact (max_zero_mul _ _ (sq_nonneg _)).symm
  have hFm_int :
      Integrable (fun x => max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) μ_N := by
    refine (hF_int.neg.sup (integrable_zero _ _ _)).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.sup_apply, Pi.neg_apply, Pi.zero_apply]
    rw [← neg_mul, ← max_zero_mul _ _ (sq_nonneg _)]
  have hFp_lin :
      (∫⁻ x, ENNReal.ofReal (max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N) =
        ENNReal.ofReal (∫ x, max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) :=
    (ofReal_integral_eq_lintegral_ofReal hFp_int
      (ae_of_all _ fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))).symm
  have hFm_lin :
      (∫⁻ x, ENNReal.ofReal (max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N) =
        ENNReal.ofReal (∫ x, max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) :=
    (ofReal_integral_eq_lintegral_ofReal hFm_int
      (ae_of_all _ fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))).symm
  have hineq := w.levelKetCoulombPart_add_le k
  change w.levelKetCoulombPart 1 k +
      (∫⁻ x, ENNReal.ofReal (max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N) ≤
    w.levelKetCoulombPart (-1) k +
      (∫⁻ x, ENNReal.ofReal (max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2) ∂μ_N)
    at hineq
  rw [hFm_lin, hFp_lin] at hineq
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hSk_neg k, ENNReal.ofReal_ne_top⟩) hineq
  rw [ENNReal.toReal_add (hSk_pos k) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (hSk_neg k) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal
      (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)),
    ENNReal.toReal_ofReal
      (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _))] at htoReal
  have hdiff :
      (∫ x, max (w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) -
        (∫ x, max (-w.levelComparisonWeight x) 0 * ‖w.D.level k x‖ ^ 2 ∂μ_N) =
      ∫ x, w.levelComparisonWeight x * ‖w.D.level k x‖ ^ 2 ∂μ_N := by
    rw [← integral_sub hFp_int hFm_int]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  linarith [htoReal, hdiff, hF_val]

end CalibratedWindow

/-- **The Coulomb energy of the trial vectors** is at most the old energy plus its expected
classical change plus the remainder. -/
theorem calibrated_ket_coulomb {Λ : Lattice} {W : ℝ} (d : CalibratedData W)
    (M : NeutralMotif Λ) (β : ℝ) :
    CalibratedKetCoulomb d M β (calibratedCoulombConst d) := by
  intro w
  have hfin : CalibratedKetCoulombFinite d M β := calibratedKetCoulombFinite
  have iC : Integrable w.trial.coulomb w.D.ν := (hfin w).1
  obtain ⟨fp, fn⟩ := (hfin w).2 (calibrated_ket_kinetic d M β w).1
  refine ⟨iC, fp, fn, ?_⟩
  let S := w.D.S
  let μ_N := fermionConfigMeasure S w.D.N
  let c := canonicalGibbs w.D.B.levels
  let Ge := evenGreen w.D.B.green_eq
  let Ve := coulomb M w.D.l w.D.hl Ge
  let Δe := fun x => bumpCoulombChange M w.D.l w.D.hl Ge (w.D.inside x) (w.trial.profile x) x
  let CE_const := calibratedCoulombConst d w.D.A w.D.r * w.D.K ^ (3 / 2 : ℝ)
  have hpos_eq :
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N) =
        ∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart 1 k := by
    simpa only [one_mul] using w.ketTrace_coulomb_parts_eq_levels 1
  have hneg_eq :
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
          (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N) =
        ∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart (-1) k := by
    simpa only [neg_one_mul] using w.ketTrace_coulomb_parts_eq_levels (-1)
  have fp' : (∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart 1 k) ≠ ⊤ := hpos_eq ▸ fp
  have fn' : (∑' k, ENNReal.ofReal (c k) * w.levelKetCoulombPart (-1) k) ≠ ⊤ := hneg_eq ▸ fn
  obtain ⟨-, hsum_pos, htoReal_pos⟩ :=
    gibbs_ennreal_sum (canonicalGibbs_pos w.D.B.levels) fp'
  obtain ⟨-, hsum_neg, htoReal_neg⟩ :=
    gibbs_ennreal_sum (canonicalGibbs_pos w.D.B.levels) fn'
  obtain ⟨-, hΔ_hasSum⟩ := w.trial_coulomb_level_hasSum iC
  have sc : Summable (fun k => c k * w.D.coulForm (w.D.level k)) :=
    (w.postEnergy_real.2.1.sub w.level_kinetic_summable).congr fun k => by ring
  have hCE_hasSum : HasSum (fun k => c k * (CE_const * ‖w.D.level k‖ ^ 2)) (CE_const * w.D.p) := by
    set pg := ((w.D.B.truncatedLaw w.D.cutoff) univ).toReal
    have pe : pg = w.D.p := w.D.B.cutoffMass_eq _ w.D.cutoff.continuous.measurable
    have finite : (w.D.B.truncatedLaw w.D.cutoff) univ ≠ ⊤ :=
      ((w.D.B.truncatedLaw_le w.D.cutoff_le univ).trans_lt (measure_lt_top _ _)).ne
    have ppos : 0 < pg := ENNReal.toReal_pos w.hp finite
    have trace := w.D.B.radialKetTrace w.D.cutoff w.D.cutoff.continuous.measurable w.D.cutoff_le w.hp
    have hmass : HasSum (fun k => c k * ‖w.D.level k‖ ^ 2) w.D.p := by
      have h := trace.mul_left pg
      rw [mul_one] at h
      have h' : HasSum (fun k => c k * ‖w.D.level k‖ ^ 2) pg := by
        refine h.congr_fun fun k => ?_
        change c k * ‖w.D.level k‖ ^ 2 = pg * (c k / pg * ‖w.D.level k‖ ^ 2)
        have hpg : pg ≠ 0 := ppos.ne'
        field_simp [hpg]
      rwa [pe] at h'
    exact (hmass.mul_left CE_const).congr_fun fun k => by ring
  have hRHS :
      HasSum
        (fun k => c k * (w.D.coulForm (w.D.level k) +
          (∫ x, Δe x * ‖w.D.level k x‖ ^ 2 ∂μ_N) +
          CE_const * ‖w.D.level k‖ ^ 2))
        ((∑' k, c k * w.D.coulForm (w.D.level k)) +
          (∫ x, w.trial.coulomb x ∂w.D.ν) +
          CE_const * w.D.p) :=
    ((sc.hasSum.add hΔ_hasSum).add hCE_hasSum).congr_fun fun k => by ring
  have hLHS :
      HasSum
        (fun k => c k * ((w.levelKetCoulombPart 1 k).toReal -
          (w.levelKetCoulombPart (-1) k).toReal))
        ((w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
            (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N)).toReal -
          (w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal
            (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖ ^ 2) ∂μ_N)).toReal) := by
    rw [hpos_eq, hneg_eq, htoReal_pos, htoReal_neg]
    exact (hsum_pos.hasSum.sub hsum_neg.hasSum).congr_fun fun k => by ring
  exact hasSum_le
    (fun k => mul_le_mul_of_nonneg_left (w.level_coulomb_le k) (canonicalGibbs_pos w.D.B.levels k).le)
    hLHS hRHS

end ThermalCrystals.Interacting
