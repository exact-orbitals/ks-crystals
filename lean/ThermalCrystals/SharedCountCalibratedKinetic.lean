import ThermalCrystals.SharedCountCalibratedForm
import ThermalCrystals.SharedCountCalibratedPlacement
import ThermalCrystals.SharedWedgeTranslateKinetic

/-!
# Ket-weighted and trial kinetic readout of `CalibratedWindow`

Closes the warm kinetic chain by proving the unconditional
kinetic readout `CalibratedKetKinetic d M β` (`calibrated_ket_kinetic`)
for every `CalibratedData W`, `NeutralMotif Λ`,
and `β : ℝ`:

1. **Measurability of per-ket `sectorKinENN`** (`aemeasurable_sectorKinENN_ket`):
   obtained directly from `AEStronglyMeasurable` of `GibbsIntegratedWindowTrial.ket`
   and the countable Fourier series defining `TraceForm.sectorKinENN`, avoiding any
   measurability obligation on `BlobBudget.windowAxis` when swapping `∑' j` and `∫⁻ z`.
2. **Chart-level occupied-row cap and vanishing above `r / ℓ`**
   (`chamberColumn_level_zero_of_exceed_cap`, `chart_level_ketKin_le`): when the
   chart inside count `n + 2` satisfies `(n + 2 : ℝ) ≤ w.D.r / w.D.ℓ`,
   `CalibratedWindow.hasSum_windowAxis_occupiedEnergy` and
   `integrated_chart_occupied_cost` bound the occupied-row energy by
   `w.occupiedBound`; when `(n + 2 : ℝ) > w.D.r / w.D.ℓ`, `w.lists` forces
   `w.D.gate (chamberJoin e (z, b)) = 0` on the chamber, so the exterior column
   norm of `w.D.level level` vanishes almost everywhere. Integrating over `z`
   via `acceptedColumn_mass` cancels `windowMultiplicity (placementChart I)`.
3. **Disjoint placement assembly and Gibbs-level summation**
   (`exterior_placement_pointwise_le`, `ketTrace_sectorKinENN_le`,
   `calibrated_ket_kinetic`): pairwise disjointness of `placementEvent` across
   `CrowdedPlacement (M.q * w.D.l ^ 3) 2` bounds the placement sum of level
   masses by `‖w.D.level level‖ ^ 2` and the placement sum of exterior cut
   gradients by `w.D.kinForm (w.D.level level) - inLevel level`. Summing over
   all Gibbs levels against `canonicalGibbs w.D.B.levels` yields finiteness and
   the exact `.toReal` bound of `CalibratedKetKinetic`.
-/

noncomputable section
open MeasureTheory Set Finset Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ThermalCrystals.PhysicalBoundary
open BlobBudget RadialCountGate

private theorem aemeasurable_sectorKinENN_comp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : ℕ} (S : Lattice) (ψ : X → SpaceSpinL2 S N)
    (hψ : AEStronglyMeasurable ψ μ) :
    AEMeasurable (fun z => TraceForm.sectorKinENN S (ψ z)) μ := by
  unfold TraceForm.sectorKinENN
  refine Finset.aemeasurable_fun_sum Finset.univ fun s _ => ?_
  refine AEMeasurable.tsum fun k => ?_
  have m_coeff : AEStronglyMeasurable (fun z => sectorCoeff S (ψ z) s k) μ :=
    aestronglyMeasurable_const.inner hψ
  exact (aemeasurable_const.mul (m_coeff.norm.pow 2).aemeasurable).ennreal_ofReal

private theorem chamberJoin_inl_apply {N n m : ℕ} (e : Fin n ⊕ Fin m ≃ Fin N)
    (z : SectorConfig n) (b : SectorConfig m) (i : Fin n) :
    chamberJoin e (z, b) (e (Sum.inl i)) = z i := by
  change MeasurableEquiv.piCongrLeft (fun _ : Fin N => Cell × Fin 2) e _ (e (Sum.inl i)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

private theorem integrable_chamberColumn_norm_sq {N n m : ℕ} (S : Lattice)
    (e : Fin n ⊕ Fin m ≃ Fin N) {U : Set Cell} (hU : MeasurableSet U)
    (v : SpaceSpinL2 S N) :
    Integrable
      (fun z => ∫ b, ‖chamberColumn S e U v z b‖ ^ 2 ∂fermionConfigMeasure S m)
      (fermionConfigMeasure S n) :=
  ((memLp_two_iff_integrable_sq_norm
    (measurable_chamberColumn S e U hU v).aestronglyMeasurable).1
    (chamberColumn_memLp S e U hU v)).integral_prod_left

theorem integrable_indicator_coord_mul_norm_sq {N : ℕ} (S : Lattice)
    {U : Set Cell} (hU : MeasurableSet U) (u : SpaceSpinL2 S N) (k : Fin N) :
    Integrable
      (fun x : SectorConfig N => U.indicator (fun _ => (1 : ℝ)) (x k).1 * ‖u x‖ ^ 2)
      (fermionConfigMeasure S N) := by
  have hm_ind : Measurable (fun x : SectorConfig N => U.indicator (fun _ => (1 : ℝ)) (x k).1) :=
    (measurable_const.indicator hU).comp (measurable_fst.comp (measurable_pi_apply k))
  refine (L2_integrable_norm_sq u).mono'
    (hm_ind.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable u).norm.pow 2))
    (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ U.indicator (fun _ => (1 : ℝ)) (x k).1 :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : U.indicator (fun _ => (1 : ℝ)) (x k).1 ≤ 1 :=
    Set.indicator_le_self' (fun _ _ => zero_le_one) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) h1

theorem placementEvent_pairwise_disjoint {N : ℕ} {K : ℝ}
    (U : Set Cell) (E_fam : ∀ n, Set (SectorConfig n)) :
    Pairwise fun I J : CrowdedPlacement N K =>
      Disjoint (placementEvent U E_fam I) (placementEvent U E_fam J) := by
  intro I J hne
  refine Set.disjoint_left.mpr fun x hxI hxJ => hne ?_
  have hI := ((placementEvent_iff U E_fam I x).1 hxI).1
  have hJ := ((placementEvent_iff U E_fam J x).1 hxJ).1
  apply Subtype.ext
  ext k
  exact (hI k).symm.trans (hJ k)

namespace CalibratedWindow

variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

private theorem occupiedBound_nonneg (a : Fin 3) : 0 ≤ w.occupiedBound a := by
  unfold occupiedBound
  have hint : 0 ≤ ∫ v, (fderiv ℝ d.u v (EuclideanSpace.single a 1)) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  positivity

private theorem coreRadius_le_injectivityRadius :
    w.D.t ≤ greenInjectivityRadius w.D.S := by
  have hfit : 2 * ((2 * W + 2) * w.D.r + 3 * w.D.r) < greenInjectivityRadius w.D.S := w.D.fit
  have ht2 : w.D.t ≤ (2 * W + 2) * w.D.r + w.D.r := w.D.ht.2
  have ha : 0 < (2 * W + 2) * w.D.r + 3 * w.D.r := w.D.ha
  linarith [w.D.hr]

/-- **`AEMeasurable` of per-ket `sectorKinENN`** on any chart of a `CalibratedWindow`. -/
theorem aemeasurable_sectorKinENN_ket {n m : ℕ}
    (e : Fin (n + 2) ⊕ Fin m ≃ Fin w.D.N) (level : ℕ) (j : WindowOutcome (n + 2)) :
    AEMeasurable
      (fun z => TraceForm.sectorKinENN w.D.S
        ((w.banks e d.hu d.ub).ket w.D.gate w.D.gate_le level j z))
      (fermionConfigMeasure w.D.S (n + 2)) := by
  let S := w.D.S
  have lh : 0 < w.D.ℓ := w.ell_pos
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let y := fun (v : E) (i : Fin (n + 2)) => w.L (v.val i).1
  let aᵢ := fun (v : E) i => clippedRadius w.D.z w.D.t W w.D.r (y v i)
  have pos (v : E) (i : Fin (n + 2)) : 0 < aᵢ v i :=
    (half_pos lh).trans_le (v.property.2.1 i)
  have small (v : E) (i : Fin (n + 2)) : aᵢ v i ≤ greenInjectivityRadius S := by
    have bound : aᵢ v i ≤ (w.D.t - ‖y v i - w.D.z‖) / 2 := min_le_left _ _
    have ht := w.coreRadius_le_injectivityRadius
    linarith [pos v i, norm_nonneg (y v i - w.D.z)]
  have supp (v : E) (i : Fin (n + 2)) :
      tsupport (blobRoot d.u (aᵢ v i) (y v i)) ⊆ Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (pos v i)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (pos v i).le))
  have mo := measurableSet_radialCoreBall S w.D.z w.D.t
  have me := measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  have hdata := (w.banks e d.hu d.ub).ket_data d.hu pos small supp mo me
    w.D.gate w.D.gate_le w.sym level
  exact aemeasurable_sectorKinENN_comp S _ (hdata.1 j).1

/-- **Vanishing exterior column mass above the inside count cap `r / ℓ`.**
When `(n + 2 : ℝ) > w.D.r / w.D.ℓ`, any configuration in
`(chamberPositions U) ×ˢ (chamberPositions Uᶜ)` has at least `n + 2` particles
in `U = radialCoreBall w.D.S w.D.z w.D.t`, so `w.lists` forces `w.D.gate = 0`
at the joined configuration and `chamberColumn` of `w.D.level level` vanishes
almost everywhere. -/
theorem chamberColumn_level_zero_of_exceed_cap {n m : ℕ}
    (e : Fin (n + 2) ⊕ Fin m ≃ Fin w.D.N) (level : ℕ)
    (hcap : ¬ (((n + 2 : ℕ) : ℝ) ≤ w.D.r / w.D.ℓ)) :
    let S := w.D.S
    let U := radialCoreBall S w.D.z w.D.t
    ∀ᵐ z ∂fermionConfigMeasure S (n + 2),
      (∫ b, ‖chamberColumn S e U (w.D.level level) z b‖ ^ 2
        ∂fermionConfigMeasure S m) = 0 := by
  intro S U
  have hrep : ⇑(w.D.level level) =ᵐ[fermionConfigMeasure S w.D.N]
      fun x => (w.D.gate x : ℂ) * w.D.B.ψ level x := by
    unfold CountWindow.level GibbsCell.radialGatedKet
    exact MemLp.coeFn_toLp _
  have hprod : ∀ᵐ q : SectorConfig (n + 2) × SectorConfig m
      ∂(fermionConfigMeasure S (n + 2)).prod (fermionConfigMeasure S m),
      w.D.level level (chamberJoin e q) =
        (w.D.gate (chamberJoin e q) : ℂ) * w.D.B.ψ level (chamberJoin e q) :=
    (chamberJoin_preserving S e).quasiMeasurePreserving.ae hrep
  let ι : Fin (n + 2) ↪ Fin w.D.N :=
    ⟨fun i => e (Sum.inl i), fun _ _ h => Sum.inl_injective (e.injective h)⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with z hz
  refine integral_eq_zero_of_ae ( hz.mono fun b hb => ?_ )
  by_cases hmem : (z, b) ∈ (chamberPositions U) ×ˢ (chamberPositions Uᶜ)
  · have hins : ∀ i : Fin (n + 2), (chamberJoin e (z, b) (ι i)).1 ∈ U := by
      intro i
      change (chamberJoin e (z, b) (e (Sum.inl i))).1 ∈ U
      rw [chamberJoin_inl_apply]
      exact hmem.1 i
    have hgate : w.D.gate (chamberJoin e (z, b)) = 0 := by
      by_contra hg
      exact hcap (w.lists (chamberJoin e (z, b)) hg ι hins).2.1
    simp [chamberColumn, hmem, hb, hgate]
  · simp [chamberColumn, hmem]

/-- **Per-`(I, level)` outcome-summed and `z`-integrated ket kinetic bound.**
Cancels `windowMultiplicity (placementChart I)` and bounds the `(I, level)`
contribution to `w.ketTrace (TraceForm.sectorKinENN w.D.S)` by the `occupiedBound`
mass on `placementEvent` plus the exterior cut gradient energy on `placementEvent`. -/
theorem chart_level_ketKin_le
    (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2) (level : ℕ) :
    let S := w.D.S
    let U := radialCoreBall S w.D.z w.D.t
    let E_fam := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ
    let e := placementChart I
    let tr := w.banks e d.hu d.ub
    ENNReal.ofReal (windowMultiplicity e)⁻¹ *
      (∑' j, ∫⁻ z, TraceForm.sectorKinENN S (tr.ket w.D.gate w.D.gate_le level j z)
        ∂fermionConfigMeasure S (innerCount I.val - 2 + 2)) ≤
      ENNReal.ofReal ((1 / 2) *
        ((∑ a : Fin 3, w.occupiedBound a) *
          (∫ x in placementEvent U E_fam I, ‖w.D.level level x‖ ^ 2
            ∂fermionConfigMeasure S w.D.N) +
         ∑ a : Fin 3, ∑ i : Fin (outerCount I.val),
          (∫ x in placementEvent U E_fam I,
            ‖hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a x‖ ^ 2
            ∂fermionConfigMeasure S w.D.N))) := by
  classical
  intro S U E_fam e tr
  let n := innerCount I.val - 2
  let m := outerCount I.val
  let μ_in := fermionConfigMeasure S (n + 2)
  let ν_ext := fermionConfigMeasure S m
  let E := E_fam (n + 2)
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have hE : MeasurableSet E :=
    measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ (n + 2)
  let p := Classical.choose tr
  let F := Classical.choose (Classical.choose_spec tr)
  obtain ⟨_, _, range, prob, _, _⟩ := Classical.choose_spec (Classical.choose_spec tr)
  let M_col : SectorConfig (n + 2) → ℝ :=
    fun z => ∫ b, ‖chamberColumn S e U (w.D.level level) z b‖ ^ 2 ∂ν_ext
  let G_ext : SectorConfig (n + 2) → ℝ :=
    fun z => ∑ i : Fin m, ∑ a : Fin 3,
      ∫ b, ‖chamberColumn S e U
        (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a) z b‖ ^ 2 ∂ν_ext
  let f_rhs : SectorConfig (n + 2) → ℝ :=
    E.indicator fun z =>
      (1 / 2) * windowMultiplicity e *
        ((∑ a : Fin 3, w.occupiedBound a) * M_col z + G_ext z)
  have hmult_pos : 0 < windowMultiplicity e := windowMultiplicity_pos e
  have hM_nn (z : SectorConfig (n + 2)) : 0 ≤ M_col z :=
    integral_nonneg fun _ => sq_nonneg _
  have hG_nn (z : SectorConfig (n + 2)) : 0 ≤ G_ext z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
  have hocc_cap : ∀ᵐ z ∂μ_in, ∀ hz : z ∈ E,
      M_col z * (∑ a : Fin 3, tr.occupiedEnergy ⟨z, hz⟩ a) ≤
        (∑ a : Fin 3, w.occupiedBound a) * M_col z := by
    by_cases hcap : ((n + 2 : ℕ) : ℝ) ≤ w.D.r / w.D.ℓ
    · refine ae_of_all _ fun z hz => ?_
      rw [mul_comm (∑ a : Fin 3, w.occupiedBound a) (M_col z)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (hM_nn z)
      exact integrated_chart_occupied_cost e d.hu w.ell_pos w.ell_le
        w.coreRadius_le_injectivityRadius hcap tr ⟨z, hz⟩ a
    · filter_upwards [w.chamberColumn_level_zero_of_exceed_cap e level hcap] with z hz0 _
      have hM0 : M_col z = 0 := hz0
      rw [hM0, zero_mul, mul_zero]
  have hae_le : ∀ᵐ z ∂μ_in,
      (∑' j : WindowOutcome (n + 2),
        TraceForm.sectorKinENN S (tr.ket w.D.gate w.D.gate_le level j z)) ≤
      ENNReal.ofReal (f_rhs z) := by
    filter_upwards [w.sectorKinENN_ket_ae e level, hocc_cap] with z hket hocc
    rw [tsum_congr fun j => hket j]
    let R_in (j : WindowOutcome (n + 2)) (a : Fin 3) : ℝ :=
      ∑ r : Fin (n + 2),
        ∫ θ, (windowAxis S (maskRows j.2 (fun k => F j.1 k z) r) a θ) ^ 2 ∂cellMeasure S
    let term (j : WindowOutcome (n + 2)) : ℝ :=
      (1 / 2) * p j z * windowMultiplicity e *
        (M_col z * (∑ a : Fin 3, R_in j a) + G_ext z)
    change (∑' j, ENNReal.ofReal (term j)) ≤ ENNReal.ofReal (f_rhs z)
    by_cases hz : z ∈ E
    · simp only [f_rhs, indicator_of_mem hz]
      have hR_nn (j : WindowOutcome (n + 2)) (a : Fin 3) : 0 ≤ R_in j a :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have haxis (a : Fin 3) :
          HasSum (fun j : WindowOutcome (n + 2) => p j z * R_in j a)
            (tr.occupiedEnergy ⟨z, hz⟩ a) := by
        have h : HasSum (fun j : WindowOutcome (n + 2) => p j z * R_in j a)
            (if h' : z ∈ E then tr.occupiedEnergy ⟨z, h'⟩ a else 0) :=
          w.hasSum_windowAxis_occupiedEnergy e z a
        simp only [hz, ↓reduceDIte] at h
        exact h
      have haxis_sum :
          HasSum (fun j : WindowOutcome (n + 2) => ∑ a : Fin 3, p j z * R_in j a)
            (∑ a : Fin 3, tr.occupiedEnergy ⟨z, hz⟩ a) :=
        hasSum_sum fun a _ => haxis a
      have hp_one : HasSum (fun j : WindowOutcome (n + 2) => p j z) 1 := by
        have h : HasSum (fun j => p j z) (E.indicator (fun _ => (1 : ℝ)) z) := prob z
        rwa [indicator_of_mem hz] at h
      have hterm_nn (j : WindowOutcome (n + 2)) : 0 ≤ term j :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (range j z).1) hmult_pos.le)
          (add_nonneg (mul_nonneg (hM_nn z) (Finset.sum_nonneg fun a _ => hR_nn j a)) (hG_nn z))
      have hterm_sum :
          HasSum term
            ((1 / 2) * windowMultiplicity e *
              (M_col z * (∑ a : Fin 3, tr.occupiedEnergy ⟨z, hz⟩ a) + G_ext z)) := by
        have hcomb := (haxis_sum.mul_left ((1 / 2) * windowMultiplicity e * M_col z)).add
          (hp_one.mul_left ((1 / 2) * windowMultiplicity e * G_ext z))
        convert hcomb using 1
        · funext j
          dsimp only [term]
          rw [← Finset.mul_sum]
          ring
        · ring
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_sum.summable, hterm_sum.tsum_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_left (add_le_add_left (hocc hz) (G_ext z))
        (mul_nonneg (by norm_num) hmult_pos.le)
    · have hp_zero : HasSum (fun j : WindowOutcome (n + 2) => p j z) 0 := by
        have h : HasSum (fun j => p j z) (E.indicator (fun _ => (1 : ℝ)) z) := prob z
        rwa [indicator_of_notMem hz] at h
      have hp0 (j : WindowOutcome (n + 2)) : p j z = 0 := by
        have hle := hp_zero.summable.le_tsum j fun i _ => (range i z).1
        rw [hp_zero.tsum_eq] at hle
        exact le_antisymm hle (range j z).1
      have hterm0 (j : WindowOutcome (n + 2)) : term j = 0 := by
        dsimp only [term]
        rw [hp0 j]
        ring
      simp only [hterm0, f_rhs, indicator_of_notMem hz, ENNReal.ofReal_zero, tsum_zero, le_rfl]
  have hswap :
      (∑' j, ∫⁻ z, TraceForm.sectorKinENN S (tr.ket w.D.gate w.D.gate_le level j z) ∂μ_in) =
      ∫⁻ z, (∑' j, TraceForm.sectorKinENN S (tr.ket w.D.gate w.D.gate_le level j z)) ∂μ_in :=
    (lintegral_tsum fun j => w.aemeasurable_sectorKinENN_ket e level j).symm
  have hM_int : Integrable M_col μ_in :=
    integrable_chamberColumn_norm_sq S e hU (w.D.level level)
  have hG_each (i : Fin m) (a : Fin 3) :
      Integrable
        (fun z => ∫ b, ‖chamberColumn S e U
          (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a) z b‖ ^ 2 ∂ν_ext)
        μ_in :=
    integrable_chamberColumn_norm_sq S e hU
      (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a)
  have hG_int : Integrable G_ext μ_in :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => hG_each i a
  have hf_int : Integrable f_rhs μ_in :=
    (((hM_int.const_mul (∑ a : Fin 3, w.occupiedBound a)).add hG_int).const_mul
      ((1 / 2) * windowMultiplicity e)).indicator hE
  have hf_nn : 0 ≤ᵐ[μ_in] f_rhs :=
    ae_of_all _ fun z => Set.indicator_nonneg (fun z' _ =>
      mul_nonneg (mul_nonneg (by norm_num) hmult_pos.le)
        (add_nonneg (mul_nonneg (Finset.sum_nonneg fun a _ => w.occupiedBound_nonneg a)
          (hM_nn z')) (hG_nn z'))) z
  have hlin : (∫⁻ z, ENNReal.ofReal (f_rhs z) ∂μ_in) = ENNReal.ofReal (∫ z, f_rhs z ∂μ_in) :=
    (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).symm
  have hint_eval :
      (∫ z, f_rhs z ∂μ_in) =
        (1 / 2) * windowMultiplicity e *
          ((∑ a : Fin 3, w.occupiedBound a) *
            (∫ x in placementEvent U E_fam I, ‖w.D.level level x‖ ^ 2
              ∂fermionConfigMeasure S w.D.N) +
           ∑ a : Fin 3, ∑ i : Fin m,
            (∫ x in placementEvent U E_fam I,
              ‖hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a x‖ ^ 2
              ∂fermionConfigMeasure S w.D.N)) := by
    dsimp only [f_rhs]
    rw [integral_indicator hE, integral_const_mul]
    congr 1
    have hM_on : Integrable M_col (μ_in.restrict E) := hM_int.integrableOn
    have hG_on : Integrable G_ext (μ_in.restrict E) := hG_int.integrableOn
    rw [integral_add (hM_on.const_mul _) hG_on, integral_const_mul]
    congr 1
    · congr 1
      exact acceptedColumn_mass S e hU hE (w.D.level level)
    · dsimp only [G_ext]
      rw [integral_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun a _ => (hG_each i a).integrableOn]
      simp_rw [integral_finsetSum _ fun a _ => (hG_each _ a).integrableOn]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
      exact acceptedColumn_mass S e hU hE
        (hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a)
  calc
    ENNReal.ofReal (windowMultiplicity e)⁻¹ *
        (∑' j, ∫⁻ z, TraceForm.sectorKinENN S (tr.ket w.D.gate w.D.gate_le level j z) ∂μ_in)
      ≤ ENNReal.ofReal (windowMultiplicity e)⁻¹ * ∫⁻ z, ENNReal.ofReal (f_rhs z) ∂μ_in := by
        rw [hswap]
        exact mul_le_mul_right (lintegral_mono_ae hae_le) _
    _ = ENNReal.ofReal ((windowMultiplicity e)⁻¹ * ∫ z, f_rhs z ∂μ_in) := by
        rw [hlin, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmult_pos.le)]
    _ = _ := by
        congr 1
        rw [hint_eval]
        have hcancel : (windowMultiplicity e)⁻¹ * windowMultiplicity e = 1 :=
          inv_mul_cancel₀ hmult_pos.ne'
        linear_combination (1 / 2) *
          ((∑ a : Fin 3, w.occupiedBound a) *
            (∫ x in placementEvent U E_fam I, ‖w.D.level level x‖ ^ 2
              ∂fermionConfigMeasure S w.D.N) +
           ∑ a : Fin 3, ∑ i : Fin m,
            (∫ x in placementEvent U E_fam I,
              ‖hardySectorGradient S (w.D.level level) (e (Sum.inr i)) a x‖ ^ 2
              ∂fermionConfigMeasure S w.D.N)) * hcancel

/-- **Pointwise exterior gradient partition across `CrowdedPlacement`.**
Because `placementEvent U E_fam I` are pairwise disjoint across
`I : CrowdedPlacement (M.q * w.D.l ^ 3) 2` and on `placementEvent U E_fam I₀`
the exterior indices `placementChart I₀ (Sum.inr i)` enumerate precisely the
particles outside `U`, the placement sum is bounded pointwise at every
configuration `x : SectorConfig w.D.N` by the full `(1 - U.indicator 1)`-weighted
particle gradient sum. -/
theorem exterior_placement_pointwise_le
    [Fintype (CrowdedPlacement (M.q * w.D.l ^ 3) 2)]
    (level : ℕ) (axis : Fin 3) (x : SectorConfig w.D.N) :
    let S := w.D.S
    let U := radialCoreBall S w.D.z w.D.t
    let E_fam := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ
    (∑ I : CrowdedPlacement (M.q * w.D.l ^ 3) 2,
      (placementEvent U E_fam I).indicator
        (fun x => ∑ i : Fin (outerCount I.val),
          ‖hardySectorGradient S (w.D.level level)
            (placementChart I (Sum.inr i)) axis x‖ ^ 2) x) ≤
      ∑ k : Fin w.D.N,
        (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
          ‖hardySectorGradient S (w.D.level level) k axis x‖ ^ 2 := by
  classical
  intro S U E_fam
  let g (k : Fin w.D.N) : ℝ := ‖hardySectorGradient S (w.D.level level) k axis x‖ ^ 2
  have hdis := placementEvent_pairwise_disjoint (N := M.q * w.D.l ^ 3) (K := 2) U E_fam
  by_cases hex : ∃ J : CrowdedPlacement (M.q * w.D.l ^ 3) 2, x ∈ placementEvent U E_fam J
  · obtain ⟨J, hxJ⟩ := hex
    have hlhs :
        (∑ I : CrowdedPlacement (M.q * w.D.l ^ 3) 2,
          (placementEvent U E_fam I).indicator
            (fun _ => ∑ i : Fin (outerCount I.val), g (placementChart I (Sum.inr i))) x) =
        ∑ i : Fin (outerCount J.val), g (placementChart J (Sum.inr i)) := by
      rw [Finset.sum_eq_single J]
      · exact indicator_of_mem hxJ _
      · intro I _ hne
        have hnot : x ∉ placementEvent U E_fam I :=
          fun hxI => Set.disjoint_left.1 (hdis hne) hxI hxJ
        exact indicator_of_notMem hnot _
      · intro hmem
        exact (hmem (Finset.mem_univ J)).elim
    have hchamber := ((placementEvent_iff U E_fam J x).1 hxJ).1
    have hrhs :
        (∑ k : Fin w.D.N, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) * g k) =
        ∑ i : Fin (outerCount J.val), g (placementChart J (Sum.inr i)) := by
      rw [← (placementChart J).sum_comp, Fintype.sum_sum_type]
      have hinl :
          (∑ i : Fin (innerCount J.val - 2 + 2),
            (1 - U.indicator (fun _ => (1 : ℝ)) (x (placementChart J (Sum.inl i))).1) *
              g (placementChart J (Sum.inl i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hmem_in : placementChart J (Sum.inl i) ∈ insideLabels (placementChart J) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        rw [placementChart_labels] at hmem_in
        have hxU : (x (placementChart J (Sum.inl i))).1 ∈ U := (hchamber _).2 hmem_in
        simp [indicator_of_mem hxU]
      have hinr :
          (∑ i : Fin (outerCount J.val),
            (1 - U.indicator (fun _ => (1 : ℝ)) (x (placementChart J (Sum.inr i))).1) *
              g (placementChart J (Sum.inr i))) =
          ∑ i : Fin (outerCount J.val), g (placementChart J (Sum.inr i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hnot_in : placementChart J (Sum.inr i) ∉ J.val := by
          intro hbad
          have hbad' : placementChart J (Sum.inr i) ∈ insideLabels (placementChart J) := by
            rwa [placementChart_labels J]
          obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hbad'
          cases (placementChart J).injective hl
        have hxU : (x (placementChart J (Sum.inr i))).1 ∉ U :=
          fun hU => hnot_in ((hchamber _).1 hU)
        simp [indicator_of_notMem hxU]
      rw [hinl, hinr, zero_add]
    change (∑ I, (placementEvent U E_fam I).indicator
      (fun _ => ∑ i, g (placementChart I (Sum.inr i))) x) ≤
      ∑ k, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) * g k
    rw [hlhs, hrhs]
  · have hlhs :
        (∑ I : CrowdedPlacement (M.q * w.D.l ^ 3) 2,
          (placementEvent U E_fam I).indicator
            (fun x => ∑ i : Fin (outerCount I.val),
              ‖hardySectorGradient S (w.D.level level)
                (placementChart I (Sum.inr i)) axis x‖ ^ 2) x) = 0 :=
      Finset.sum_eq_zero fun I _ => indicator_of_notMem (fun hxI => hex ⟨I, hxI⟩) _
    rw [hlhs]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
    have h1 : U.indicator (fun _ => (1 : ℝ)) (x k).1 ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) _
    linarith

theorem placement_level_mass_sum_le
    [Fintype (CrowdedPlacement (M.q * w.D.l ^ 3) 2)] (level : ℕ) :
    let S := w.D.S
    let U := radialCoreBall S w.D.z w.D.t
    let E_fam := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ
    (∑ I : CrowdedPlacement (M.q * w.D.l ^ 3) 2,
      ∫ x in placementEvent U E_fam I, ‖w.D.level level x‖ ^ 2
        ∂fermionConfigMeasure S w.D.N) ≤ ‖w.D.level level‖ ^ 2 := by
  classical
  intro S U E_fam
  let μ := fermionConfigMeasure S w.D.N
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have hE : ∀ k, MeasurableSet (E_fam k) :=
    measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ
  have hmI (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2) :
      MeasurableSet (placementEvent U E_fam I) :=
    measurableSet_acceptedChamber _ hU (hE _)
  have hintI (I : CrowdedPlacement (M.q * w.D.l ^ 3) 2) :
      Integrable ((placementEvent U E_fam I).indicator fun x => ‖w.D.level level x‖ ^ 2) μ :=
    (L2_integrable_norm_sq (w.D.level level)).indicator (hmI I)
  have hdis := placementEvent_pairwise_disjoint (N := M.q * w.D.l ^ 3) (K := 2) U E_fam
  simp_rw [← integral_indicator (hmI _)]
  rw [← integral_finsetSum _ fun I _ => hintI I, ← L2_integral_norm_sq (w.D.level level)]
  refine integral_mono (integrable_finsetSum _ fun I _ => hintI I)
    (L2_integrable_norm_sq (w.D.level level)) fun x => ?_
  by_cases hex : ∃ J : CrowdedPlacement (M.q * w.D.l ^ 3) 2, x ∈ placementEvent U E_fam J
  · obtain ⟨J, hxJ⟩ := hex
    rw [Finset.sum_eq_single J]
    · rw [indicator_of_mem hxJ]
    · intro I _ hne
      exact indicator_of_notMem (fun hxI => Set.disjoint_left.1 (hdis hne) hxI hxJ) _
    · intro hmem
      exact (hmem (Finset.mem_univ J)).elim
  · rw [Finset.sum_eq_zero fun I _ => indicator_of_notMem (fun hxI => hex ⟨I, hxI⟩) _]
    exact sq_nonneg _

theorem exterior_level_kinetic_eq (n : ℕ) :
    let S := w.D.S
    let U := radialCoreBall S w.D.z w.D.t
    (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ k : Fin w.D.N,
      (∫ x, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
        ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2
        ∂fermionConfigMeasure S w.D.N) =
      w.D.kinForm (w.D.level n) -
        ((1 / 2 : ℝ) * ∑ k : Fin w.D.N, ∑ a : Fin 3,
          ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k).1 *
            ‖sectorGradient S (w.D.level n) k a x‖ ^ 2
            ∂fermionConfigMeasure S w.D.N) := by
  intro S U
  let μ := fermionConfigMeasure S w.D.N
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have hH1 := w.gatedKet_memH1 n
  have heach (k : Fin w.D.N) (a : Fin 3) :
      (∫ x, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
        ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2 ∂μ) =
        ‖hardySectorGradient S (w.D.level n) k a‖ ^ 2 -
          ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k).1 *
            ‖sectorGradient S (w.D.level n) k a x‖ ^ 2 ∂μ := by
    simp_rw [sub_mul, one_mul]
    rw [integral_sub
        (L2_integrable_norm_sq (hardySectorGradient S (w.D.level n) k a))
        (integrable_indicator_coord_mul_norm_sq S hU
          (hardySectorGradient S (w.D.level n) k a) k),
      L2_integral_norm_sq (hardySectorGradient S (w.D.level n) k a),
      sectorGradient_eq_hardySectorGradient S (w.D.level n) hH1 k a]
  have hsum_eq :
      (∑ k : Fin w.D.N, ∑ a : Fin 3,
        ∫ x, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
          ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2
          ∂fermionConfigMeasure S w.D.N) =
      (∑ k : Fin w.D.N, ∑ a : Fin 3, ‖hardySectorGradient S (w.D.level n) k a‖ ^ 2) -
        ∑ k : Fin w.D.N, ∑ a : Fin 3,
          ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k).1 *
            ‖sectorGradient S (w.D.level n) k a x‖ ^ 2
            ∂fermionConfigMeasure S w.D.N := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => heach k a
  rw [Finset.sum_comm, hsum_eq]
  have htot : (∑ k : Fin w.D.N, ∑ a : Fin 3,
      ‖hardySectorGradient S (w.D.level n) k a‖ ^ 2) = 2 * w.D.kinForm (w.D.level n) := by
    rw [CountWindow.kinForm]
    exact hardySectorGradient_total S (w.D.level n) hH1
  rw [htot]
  ring

/-- **`[0, ∞]` ket-weighted kinetic energy bound on a `CalibratedWindow`.**
Simultaneously gives finiteness (`≠ ⊤`) and the real readout inequality of
`CalibratedKetKinetic`. -/
theorem ketTrace_sectorKinENN_le :
    0 ≤ (∑' n, canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) -
      w.D.insideKinetic + w.trial.blobKinetic ∧
    w.ketTrace (TraceForm.sectorKinENN w.D.S) ≤
      ENNReal.ofReal
        ((∑' n, canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) -
          w.D.insideKinetic + w.trial.blobKinetic) := by
  classical
  let S := w.D.S
  let μ := fermionConfigMeasure S w.D.N
  let U := radialCoreBall S w.D.z w.D.t
  let E_fam := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ
  let Inside := CrowdedPlacement (M.q * w.D.l ^ 3) 2
  have : Fintype Inside := Fintype.ofFinite _
  have hU : MeasurableSet U := measurableSet_radialCoreBall S w.D.z w.D.t
  have hE : ∀ k, MeasurableSet (E_fam k) :=
    measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ
  have hmI (I : Inside) : MeasurableSet (placementEvent U E_fam I) :=
    measurableSet_acceptedChamber _ hU (hE _)
  let c := canonicalGibbs w.D.B.levels
  let inLevel (n : ℕ) : ℝ :=
    (1 / 2 : ℝ) * ∑ k : Fin w.D.N, ∑ a : Fin 3,
      ∫ x, U.indicator (fun _ => (1 : ℝ)) (x k).1 *
        ‖sectorGradient S (w.D.level n) k a x‖ ^ 2 ∂μ
  let B_occ : ℝ := (1 / 2 : ℝ) * ∑ a : Fin 3, w.occupiedBound a
  have hB_nn : 0 ≤ B_occ :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => w.occupiedBound_nonneg a)
  let term_n (n : ℕ) : ℝ :=
    c n * ((w.D.kinForm (w.D.level n) - inLevel n) + B_occ * ‖w.D.level n‖ ^ 2)
  have hext_nn (n : ℕ) : 0 ≤ w.D.kinForm (w.D.level n) - inLevel n := by
    rw [← w.exterior_level_kinetic_eq n]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => ?_)
    refine integral_nonneg fun x => mul_nonneg ?_ (sq_nonneg _)
    have h1 : U.indicator (fun _ => (1 : ℝ)) (x k).1 ≤ 1 :=
      Set.indicator_le_self' (fun _ _ => zero_le_one) _
    linarith
  have hterm_nn (n : ℕ) : 0 ≤ term_n n :=
    mul_nonneg (canonicalGibbs_pos w.D.B.levels n).le
      (add_nonneg (hext_nn n) (mul_nonneg hB_nn (sq_nonneg _)))
  have hlevel_le (n : ℕ) :
      (∑ I : Inside,
        ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
          (ENNReal.ofReal (c n) *
            ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
              ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
              ∂fermionConfigMeasure S (innerCount I.val - 2 + 2))) ≤
      ENNReal.ofReal (term_n n) := by
    have hpull :
        (∑ I : Inside,
          ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
            (ENNReal.ofReal (c n) *
              ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
                ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
                ∂fermionConfigMeasure S (innerCount I.val - 2 + 2))) =
        ENNReal.ofReal (c n) *
          ∑ I : Inside,
            ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
              ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
                ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
                ∂fermionConfigMeasure S (innerCount I.val - 2 + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => mul_left_comm _ _ _
    rw [hpull]
    let rI (I : Inside) : ℝ :=
      (1 / 2) *
        ((∑ a : Fin 3, w.occupiedBound a) *
          (∫ x in placementEvent U E_fam I, ‖w.D.level n x‖ ^ 2 ∂μ) +
         ∑ a : Fin 3, ∑ i : Fin (outerCount I.val),
          (∫ x in placementEvent U E_fam I,
            ‖hardySectorGradient S (w.D.level n) (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ))
    have hrI_nn (I : Inside) : 0 ≤ rI I :=
      mul_nonneg (by norm_num)
        (add_nonneg
          (mul_nonneg (Finset.sum_nonneg fun a _ => w.occupiedBound_nonneg a)
            (integral_nonneg fun _ => sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            integral_nonneg fun _ => sq_nonneg _))
    have hsum_I :
        (∑ I : Inside,
          ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
            ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
              ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
              ∂fermionConfigMeasure S (innerCount I.val - 2 + 2)) ≤
        ENNReal.ofReal (∑ I : Inside, rI I) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun I _ => hrI_nn I]
      exact Finset.sum_le_sum fun I _ => w.chart_level_ketKin_le I n
    have hext_axis (a : Fin 3) :
        (∑ I : Inside, ∑ i : Fin (outerCount I.val),
          ∫ x in placementEvent U E_fam I,
            ‖hardySectorGradient S (w.D.level n) (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ) ≤
        ∑ k : Fin w.D.N,
          ∫ x, (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
            ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2 ∂μ := by
      have hint_lhs (I : Inside) :
          Integrable
            ((placementEvent U E_fam I).indicator fun x =>
              ∑ i : Fin (outerCount I.val),
                ‖hardySectorGradient S (w.D.level n)
                  (placementChart I (Sum.inr i)) a x‖ ^ 2) μ := by
        refine (integrable_finsetSum _ fun i _ =>
          L2_integrable_norm_sq
            (hardySectorGradient S (w.D.level n) (placementChart I (Sum.inr i)) a)).indicator
          (hmI I)
      have hint_rhs (k : Fin w.D.N) :
          Integrable
            (fun x : SectorConfig w.D.N =>
              (1 - U.indicator (fun _ => (1 : ℝ)) (x k).1) *
                ‖hardySectorGradient S (w.D.level n) k a x‖ ^ 2) μ := by
        let D := hardySectorGradient S (w.D.level n) k a
        refine ((L2_integrable_norm_sq D).sub
          (integrable_indicator_coord_mul_norm_sq S hU D k)).congr (ae_of_all _ fun x => ?_)
        simp only [Pi.sub_apply, D]
        ring
      have hrewrite_I (I : Inside) :
          (∑ i : Fin (outerCount I.val),
            ∫ x in placementEvent U E_fam I,
              ‖hardySectorGradient S (w.D.level n)
                (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ) =
          ∫ x, (placementEvent U E_fam I).indicator
            (fun x => ∑ i : Fin (outerCount I.val),
              ‖hardySectorGradient S (w.D.level n)
                (placementChart I (Sum.inr i)) a x‖ ^ 2) x ∂μ := by
        rw [integral_indicator (hmI I),
          integral_finsetSum _ fun i _ =>
            (L2_integrable_norm_sq
              (hardySectorGradient S (w.D.level n)
                (placementChart I (Sum.inr i)) a)).integrableOn]
      simp_rw [hrewrite_I]
      rw [← integral_finsetSum _ fun I _ => hint_lhs I,
        ← integral_finsetSum _ fun k _ => hint_rhs k]
      refine integral_mono
        (integrable_finsetSum _ fun I _ => hint_lhs I)
        (integrable_finsetSum _ fun k _ => hint_rhs k) fun x =>
          w.exterior_placement_pointwise_le n a x
    have hrI_sum_le :
        (∑ I : Inside, rI I) ≤
          (w.D.kinForm (w.D.level n) - inLevel n) + B_occ * ‖w.D.level n‖ ^ 2 := by
      have hexpand :
          (∑ I : Inside, rI I) =
            B_occ * (∑ I : Inside, ∫ x in placementEvent U E_fam I, ‖w.D.level n x‖ ^ 2 ∂μ) +
            (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ I : Inside, ∑ i : Fin (outerCount I.val),
              ∫ x in placementEvent U E_fam I,
                ‖hardySectorGradient S (w.D.level n)
                  (placementChart I (Sum.inr i)) a x‖ ^ 2 ∂μ := by
        dsimp only [rI, B_occ]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_comm (f := fun (I : Inside) (a : Fin 3) => _)]
        ring
      rw [hexpand, ← w.exterior_level_kinetic_eq n, add_comm]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left (w.placement_level_mass_sum_le n) hB_nn)
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hext_axis a) (by norm_num)
    refine (mul_le_mul_right hsum_I _).trans ?_
    rw [← ENNReal.ofReal_mul (canonicalGibbs_pos w.D.B.levels n).le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hrI_sum_le (canonicalGibbs_pos w.D.B.levels n).le)
  have h1 : HasSum (fun n => c n * w.D.kinForm (w.D.level n))
      (∑' n, c n * w.D.kinForm (w.D.level n)) :=
    w.level_kinetic_summable.hasSum
  have h2 : HasSum (fun n => c n * inLevel n) w.D.insideKinetic := by
    have hs : Summable (fun n => c n * inLevel n) := by
      refine (w.insideKinetic_summable.mul_left 2).congr fun n => ?_
      dsimp only [c, inLevel, CountWindow.level, CalibratedWindow.gatedKet, S, U, μ]
      ring
    exact hs.hasSum
  have h3 : HasSum (fun n => c n * (B_occ * ‖w.D.level n‖ ^ 2)) w.trial.blobKinetic := by
    set pg := ((w.D.B.radialGateLaw w.D.gate) univ).toReal
    have pe : pg = w.D.p := w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
    have finite : (w.D.B.radialGateLaw w.D.gate) univ ≠ ⊤ :=
      ((w.D.B.radialGateLaw_le w.D.gate_le univ).trans_lt (measure_lt_top _ _)).ne
    have ppos : 0 < pg := ENNReal.toReal_pos w.hp finite
    have trace := w.D.B.radialKetTrace w.D.gate w.D.gate.continuous.measurable w.D.gate_le w.hp
    have hmass : HasSum (fun n => c n * ‖w.D.level n‖ ^ 2) w.D.p := by
      have h := trace.mul_left pg
      rw [mul_one] at h
      have h' : HasSum (fun n => c n * ‖w.D.level n‖ ^ 2) pg := by
        refine h.congr_fun fun n => ?_
        change c n * ‖w.D.level n‖ ^ 2 = pg * (c n / pg * ‖w.D.level n‖ ^ 2)
        have hpg : pg ≠ 0 := ppos.ne'
        field_simp [hpg]
      rwa [pe] at h'
    have hblob := hmass.mul_left B_occ
    change HasSum _ (B_occ * w.D.p) at hblob
    exact hblob.congr_fun fun n => by ring
  have hterm_hasSum :
      HasSum term_n
        ((∑' n, c n * w.D.kinForm (w.D.level n)) - w.D.insideKinetic + w.trial.blobKinetic) :=
    ((h1.sub h2).add h3).congr_fun fun n => by dsimp only [term_n]; ring
  refine ⟨hterm_hasSum.nonneg hterm_nn, ?_⟩
  have hketTrace_swap :
      w.ketTrace (TraceForm.sectorKinENN S) =
        ∑' n : ℕ, ∑ I : Inside,
          ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
            (ENNReal.ofReal (c n) *
              ∑' j, ∫⁻ z, TraceForm.sectorKinENN S
                ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le n j z)
                ∂fermionConfigMeasure S (innerCount I.val - 2 + 2)) := by
    unfold ketTrace GibbsIntegratedWindowTrial.ketTrace
    rw [tsum_fintype]
    simp_rw [← ENNReal.tsum_mul_left]
    exact (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable).symm
  rw [hketTrace_swap, ← hterm_hasSum.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg hterm_nn hterm_hasSum.summable]
  exact tsum_le_tsum hlevel_le

end CalibratedWindow

/-- **Unconditional ket-weighted kinetic readout.** At every
`CalibratedWindow`, the ket-weighted kinetic energy of the concrete prepared
kets is finite and at most the old gated kinetic energy minus its collar-ball
inside part plus the blob kinetic envelope. -/
theorem calibrated_ket_kinetic {Λ : Lattice} {W : ℝ} (d : CalibratedData W)
    (M : NeutralMotif Λ) (β : ℝ) : CalibratedKetKinetic d M β := by
  intro w
  obtain ⟨hR0, hle⟩ := w.ketTrace_sectorKinENN_le
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle,
    ENNReal.toReal_le_of_le_ofReal hR0 hle⟩

end ThermalCrystals.PhysicalBoundary
