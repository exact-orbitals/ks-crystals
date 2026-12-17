import ThermalCrystals.Ground.ColdCountPreparedCosts

/-! # Signed Coulomb readout for an individual prepared level

The trace runs over placements, replacement outcomes, and the measured
inside coordinates for one input ket. Removing the thermal summation
keeps the signed Coulomb comparison usable with ground probabilities. -/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.BlobBudget
open PhysicalBoundary PhysicalBoundary.TraceForm

section Chart
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1≤l}
  {B : GibbsCell M β l hl} {G : Cell → ℝ} {n m : ℕ}
  {e : Fin (n+2) ⊕ Fin m ≃ Fin (M.q*l^3)} {O : Set Phys} {E : Set (SectorConfig (n+2))}
  {u : Phys → ℝ} {U C : ℝ} {a : E → Fin (n+2) → ℝ} {y : E → Fin (n+2) → Phys}

theorem GibbsIntegratedWindowTrial.prepared_level_mult (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBlob u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O))
    (g : GateKinetic.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x)
    (V : SectorConfig (M.q*l^3) → ℝ) (mV : Measurable V) (V0 : ∀ x, 0 ≤ V x)
    (Vsym : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), V (x ∘ σ) = V x) (level : ℕ) :
    (∑' j, ∫⁻ z, ∫⁻ x, ENNReal.ofReal (V x * ‖h.ket g hg level j z x‖^2)
      ∂fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)
      ∂fermionConfigMeasure (Λ.supercell l hl) (n+2)) =
      ∑' j, ∫⁻ z, ENNReal.ofReal (Classical.choose h j z) * h.multDensity g hg V level j z
        ∂fermionConfigMeasure (Λ.supercell l hl) (n+2) := by
  classical
  let S := Λ.supercell l hl
  obtain ⟨mp,mF,range,prob,_,_⟩ := Classical.choose_spec (Classical.choose_spec h)
  have ctl := h.row_controls hu apos fit support
  let F := Classical.choose (Classical.choose_spec h)
  let f := fun (j : WindowOutcome (n+2)) z => maskRows j.2 (fun i => F j.1 i z)
  have mf (j : WindowOutcome (n+2)) (i : Fin (n+2)) :
      Measurable (fun z : SectorConfig (n+2) × Cell => f j z.1 i z.2) := by
    by_cases card : j.2.card=n+2
    · let enum := (Fintype.equivFinOfCardEq (show Fintype.card (↥j.2)=n+2 from (Fintype.card_coe _).trans card)).symm
      have eqn (z) : f j z i=F j.1 (enum i).val z := by simp only [f,maskRows,dite_eq_left card]; rfl
      simp_rw [eqn]
      exact mF j.1 (enum i).val
    · simpa only [f,maskRows,dite_eq_right card,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
  refine tsum_congr fun j => ?_
  have hV := B.trace.isPreparationSector S
  have hv := B.radialGatedKet_member g g.continuous.measurable hg symm level
  have fermion : B.radialGatedKet g g.continuous.measurable hg level ∈ FermionSpace S (M.q*l^3) := by
    cases ht : B.trace with
    | full => rw [ht] at hv; exact hv
    | fixed k => rw [ht] at hv; exact ((mem_spinSector _ _).mp hv).1
  obtain ⟨_, _, rep⟩ := weightedWindowKet_data_in S e _ hO hV _ hv _ (mp j) (range j) (f j) (mf j)
    (fun b hb => (ctl j b hb).1) (fun b hb => (ctl j b hb).2)
  have wt := weightedWindow_weighted S e _ hO _ fermion _ (fun z => (range j z).1) (f j)
    (fun b hb => (ctl j b hb).2)
  refine lintegral_congr_ae ?_
  filter_upwards [rep, wt] with z hz hw
  refine Eq.trans ?_ ((hw V mV V0 Vsym).trans rfl)
  refine lintegral_congr_ae ?_
  filter_upwards [hz.2.1] with x hx
  unfold GibbsIntegratedWindowTrial.ket
  rw [hx]

end Chart

private theorem readout_measurable_fixedSpinSlater {k : ℕ}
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
  exact (spin.comp words).mul (BlobBudget.cc_measurable_window_slater f mf)

/-- Joint measurability of `(z, y') ↦ h.trialWave j z y'` on
`SectorConfig (n + 2) × SectorConfig (n + 2)`. -/
private theorem GibbsIntegratedWindowTrial.readout_measurable_trialWave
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
  refine readout_measurable_fixedSpinSlater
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

end ThermalCrystals.BlobBudget


namespace ThermalCrystals.Ground
open PhysicalBoundary RadialCountGate BlobBudget TraceForm
variable {Λ : Lattice} {M : NeutralMotif Λ} {β W : ℝ} {d : CalibratedData W}

/-- The actual prepared kets at one input level, with the placement multiplicity. -/
def preparedLevelTrace (w : CalibratedWindow d M β) (n : ℕ) (F : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' I : CrowdedPlacement (M.q*w.D.l^3) 2, ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
    ∑' j, ∫⁻ z, F ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
      ∂fermionConfigMeasure w.D.S (innerCount I.val-2+2)

/-- The split signed Coulomb part on the actual replacement kets agrees
with the physical old-list expression in the per-level Coulomb comparison. -/
theorem preparedLevelTrace_coulombPart (w : CalibratedWindow d M β) (k : ℕ)
    (sgn : ℝ) :
    preparedLevelTrace w k (fun f => ∫⁻ x, ENNReal.ofReal
      (max (sgn * coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N) = w.levelKetCoulombPart sgn k := by
  let S := w.D.S
  let O := radialCoreBall S w.D.z w.D.t
  have mO : MeasurableSet O := measurableSet_radialCoreBall S w.D.z w.D.t
  let Ve := coulomb M w.D.l w.D.hl (evenGreen w.D.B.green_eq)
  let V_s : SectorConfig w.D.N → ℝ := fun x => max (sgn * Ve x) 0
  have mV_s : Measurable V_s :=
    ((coulomb_measurable_of M w.D.l w.D.hl (evenGreen_measurable w.D.B.green_eq)).const_mul sgn).max
      measurable_const
  have same : coulomb M w.D.l w.D.hl w.D.B.green =ᵐ[fermionConfigMeasure S w.D.N] Ve :=
    coulomb_congr_ae M w.D.l w.D.hl (evenGreen_ae w.D.B.green_eq).symm
  unfold preparedLevelTrace CalibratedWindow.levelKetCoulombPart
  refine tsum_congr fun I => ?_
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
  have lh : 0 < w.D.ℓ := (physical_collar_width w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
  let y := fun (v : E) (i : Fin (n+2)) => w.L (v.val i).1
  let aᵢ := fun (v : E) i => clippedRadius w.D.z w.D.t W w.D.r (y v i)
  have pos (v : E) i : 0 < aᵢ v i := (half_pos lh).trans_le (v.property.2.1 i)
  have small (v : E) i : aᵢ v i ≤ greenInjectivityRadius S := by
    have bound : aᵢ v i ≤ (w.D.t-‖y v i-w.D.z‖)/2 := min_le_left _ _
    have hfit : 2*((2*W+2)*w.D.r+3*w.D.r) < greenInjectivityRadius S := w.D.fit
    have ht2 : w.D.t ≤ (2*W+2)*w.D.r + w.D.r := w.D.ht.2
    have ha : 0 < (2*W+2)*w.D.r+3*w.D.r := w.D.ha
    linarith [w.D.hr, norm_nonneg (y v i-w.D.z)]
  have supp (v : E) i : tsupport (blobRoot d.u (aᵢ v i) (y v i)) ⊆ Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (pos v i)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (pos v i).le))
  have mo := measurableSet_radialCoreBall S w.D.z w.D.t
  have changeGreen (f : SpaceSpinL2 S w.D.N) :
      (∫⁻ x, ENNReal.ofReal (max (sgn*coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
        ∂fermionConfigMeasure S w.D.N) =
        ∫⁻ x, ENNReal.ofReal (V_s x * ‖f x‖^2) ∂fermionConfigMeasure S w.D.N :=
    lintegral_congr_ae (same.mono fun x hx => by simp only [hx]; rfl)
  change ENNReal.ofReal (windowMultiplicity e)⁻¹ * (∑' j, ∫⁻ z, ∫⁻ x, ENNReal.ofReal
    (max (sgn*coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖tr.ket w.D.gate w.D.gate_le k j z x‖^2)
    ∂fermionConfigMeasure S w.D.N ∂μ_in) = _
  simp_rw [changeGreen]
  have symm (x : SectorConfig w.D.N) (σ : Equiv.Perm (Fin w.D.N)) : V_s (x ∘ σ) = V_s x := by
    simp only [V_s, Ve, coulomb_perm_of_even M w.D.l w.D.hl (evenGreen_neg w.D.B.green_eq) σ x]
  rw [tr.prepared_level_mult d.hu pos small supp mo w.D.gate w.D.gate_le w.sym V_s mV_s
    (fun _ => le_max_right _ _) symm k]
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
        ((tr.readout_measurable_trialWave j).comp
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
      ENNReal.ofReal (p j z) * tr.multDensity w.D.gate w.D.gate_le V_s k j z =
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
            ((tr.readout_measurable_trialWave j).comp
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
      (∑' j, ∫⁻ z, ENNReal.ofReal (p j z) * tr.multDensity w.D.gate w.D.gate_le V_s k j z ∂μ_in) =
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

end ThermalCrystals.Ground
