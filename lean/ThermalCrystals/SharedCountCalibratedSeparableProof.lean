import ThermalCrystals.SharedCountCalibratedSeparableTrial
import ThermalCrystals.SharedCountCalibratedBlockSlice

/-!
# Proof of the separable form and of the exterior marginal

This file proves the two statements of `SharedCountCalibratedSeparableTrial` for every
`BlockAPI` that satisfies `RegionBlockSpec`, and assembles the `SeparableTrial`.

* `Column`: the exterior column of an antisymmetric vector in block coordinates. Its overlap
  with an exterior vector is, up to a sign, the partial inner product (`slice`) of the block
  restriction (`inner_cut_columnKet`), and integrating over the accepted old lists gives the
  squared norm of that slice (`lintegral_inner_columnKet`).
* `CalibratedWindow.tMarginal`: the exterior marginal.
* `CalibratedWindow.opForm`: the separable form.
* `CalibratedWindow.separableTrial`: the `SeparableTrial` of the calibrated window.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport ExteriorMarginal RadialCountGate TraceForm

/-! ### The exterior column in block coordinates -/

section Column
variable (S : Lattice) {U : Set Cell} {N a b : ℕ}

local instance (J : Finset (Fin N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

theorem chamberPositions_eq_pi (U : Set Cell) (n : ℕ) :
    chamberPositions (n := n) U = Set.univ.pi fun _ => spinRegion U := by
  ext x
  simp [chamberPositions, spinRegion]

theorem norm_sign_cast {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

/-- The squared modulus of the coefficient of a prepared ket in block coordinates. -/
theorem norm_ket_coeff_sq {n : ℕ} (p : ℝ) (hp : 0 ≤ p) (k : ℕ) (π : Equiv.Perm (Fin n)) (z : ℂ) :
    ‖conj ((Real.sqrt p : ℂ) * (k : ℂ)⁻¹) * (Fintype.card (Equiv.Perm (Fin n)) : ℂ) *
        (((Equiv.Perm.sign π : ℤ) : ℂ) * z)‖ ^ 2 =
      p * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / k) ^ 2 * ‖z‖ ^ 2 := by
  have h1 : ‖conj ((Real.sqrt p : ℂ) * (k : ℂ)⁻¹)‖ = Real.sqrt p * (k : ℝ)⁻¹ := by
    rw [RCLike.norm_conj, norm_mul, norm_inv, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, norm_mul, norm_mul, h1, Complex.norm_natCast, norm_sign_cast, one_mul, mul_pow,
    mul_pow, mul_pow, Real.sq_sqrt hp]
  ring

theorem preparedKet_zero (n : ℕ) : preparedKet S (fun _ : SectorConfig n => (0 : ℂ)) = 0 :=
  preparedKet_eq_of_ae S (Lp.coeFn_zero ℂ 2 (fermionConfigMeasure S n))

theorem chamberColumn_of_not_mem (e : Fin a ⊕ Fin b ≃ Fin N) (v : SpaceSpinL2 S N)
    {y : SectorConfig a} (hy : y ∉ chamberPositions U) (z : SectorConfig b) :
    chamberColumn S e U v y z = 0 := by
  unfold chamberColumn
  exact Set.indicator_of_notMem
    (show (y, z) ∉ chamberPositions U ×ˢ chamberPositions Uᶜ from fun h => hy h.1) _

theorem chamberColumn_of_mem (e : Fin a ⊕ Fin b ≃ Fin N) (v : SpaceSpinL2 S N)
    {y : SectorConfig a} {z : SectorConfig b} (hy : y ∈ chamberPositions U)
    (hz : z ∈ chamberPositions Uᶜ) :
    chamberColumn S e U v y z = v (chamberJoin e (y, z)) := by
  unfold chamberColumn
  exact Set.indicator_of_mem
    (show (y, z) ∈ chamberPositions U ×ˢ chamberPositions Uᶜ from Set.mk_mem_prod hy hz) _

/-- The exterior column vanishes off the old lists inside the region. -/
theorem columnKet_of_not_mem (e : Fin a ⊕ Fin b ≃ Fin N) (v : SpaceSpinL2 S N)
    {y : SectorConfig a} (hy : y ∉ chamberPositions U) :
    preparedKet S (chamberColumn S e U v y) = 0 := by
  have h : chamberColumn S e U v y = fun _ => 0 :=
    funext fun z => chamberColumn_of_not_mem S e v hy z
  rw [h, preparedKet_zero]

/-- Almost every exterior column is square integrable. -/
theorem chamberColumn_memLp_ae (hU : MeasurableSet U) (e : Fin a ⊕ Fin b ≃ Fin N)
    (v : SpaceSpinL2 S N) :
    ∀ᵐ y ∂fermionConfigMeasure S a,
      MemLp (chamberColumn S e U v y) 2 (fermionConfigMeasure S b) := by
  have hm := measurable_chamberColumn S e U hU v
  have sq := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1
    (chamberColumn_memLp S e U hU v)
  filter_upwards [sq.prod_right_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).2 hy

/-- The exterior column is a measurable family of `L²` vectors. -/
theorem aestronglyMeasurable_columnKet (hU : MeasurableSet U) (e : Fin a ⊕ Fin b ≃ Fin N)
    (v : SpaceSpinL2 S N) :
    AEStronglyMeasurable (fun y => preparedKet S (chamberColumn S e U v y))
      (fermionConfigMeasure S a) :=
  preparedKet_measurable _ S _ (measurable_chamberColumn S e U hU v)
    (chamberColumn_memLp_ae S hU e v)

/-- The exterior columns carry at most the mass of the vector. -/
theorem lintegral_columnKet_le (hU : MeasurableSet U) (e : Fin a ⊕ Fin b ≃ Fin N)
    (v : SpaceSpinL2 S N) :
    ∫⁻ y, ENNReal.ofReal (‖preparedKet S (chamberColumn S e U v y)‖ ^ 2)
      ∂fermionConfigMeasure S a ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  have hm := measurable_chamberColumn S e U hU v
  have hfib : ∀ᵐ y ∂fermionConfigMeasure S a,
      ENNReal.ofReal (‖preparedKet S (chamberColumn S e U v y)‖ ^ 2) =
        ∫⁻ z, ENNReal.ofReal (‖chamberColumn S e U v y z‖ ^ 2) ∂fermionConfigMeasure S b := by
    filter_upwards [chamberColumn_memLp_ae S hU e v] with y hy
    rw [preparedKet_eq_of_ae S hy.coeFn_toLp, ofReal_L2_norm_sq]
    apply lintegral_congr_ae
    filter_upwards [hy.coeFn_toLp] with z hz
    rw [hz]
  rw [lintegral_congr_ae hfib,
    ← lintegral_prod (fun q : SectorConfig a × SectorConfig b =>
      ENNReal.ofReal (‖chamberColumn S e U v q.1 q.2‖ ^ 2))
      (ENNReal.measurable_ofReal.comp (hm.norm.pow_const 2)).aemeasurable,
    ofReal_L2_norm_sq, ← (chamberJoin_preserving S e).lintegral_comp_emb
      (chamberJoin e).measurableEmbedding]
  refine lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  unfold chamberColumn
  exact norm_indicator_le_norm_self _ _

variable {S}

/-- **The exterior column in block coordinates.** At relabelled block coordinates the
exterior column of an antisymmetric vector is, up to the sign of `relabelPerm`, its block
restriction. -/
theorem chamberColumn_block (hU : MeasurableSet U) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J) {v : SpaceSpinL2 S N}
    (hv : v ∈ FermionSpace S N) :
    ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) (spinRegion U) J).prod
        (outMeasure (spaceSpinMeasure S) (spinRegion U) J),
      chamberColumn S e U v (u.1 ∘ ρ) (u.2 ∘ σ) =
        ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) *
          blockRestrict (spaceSpinMeasure S) (measurableSet_spinRegion hU) J v u := by
  have hO := measurableSet_spinRegion hU
  have h1 : ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) (spinRegion U) J).prod
      (outMeasure (spaceSpinMeasure S) (spinRegion U) J), ∀ i, u.1 i ∈ spinRegion U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_pi_restrict_mem (spaceSpinMeasure S) _ hO)
  have h2 : ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) (spinRegion U) J).prod
      (outMeasure (spaceSpinMeasure S) (spinRegion U) J), ∀ i, u.2 i ∈ (spinRegion U)ᶜ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_pi_restrict_mem (spaceSpinMeasure S) _ hO.compl)
  filter_upwards [fermion_chart_block S hO e J ρ σ hv, h1, h2] with u hu h1 h2
  rw [chamberColumn_of_mem S e v (y := u.1 ∘ ρ) (z := u.2 ∘ σ) (fun i => h1 (ρ i))
    (fun i => h2 (σ i)), hu]

/-- **The overlap of the exterior column with an exterior vector** is, up to the sign of
`relabelPerm`, the partial inner product of the block restriction. -/
theorem inner_cut_columnKet (hU : MeasurableSet U) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J) {v : SpaceSpinL2 S N}
    (hv : v ∈ FermionSpace S N)
    (g : Lp ℂ 2 (outMeasure (spaceSpinMeasure S) (spinRegion U) J)) :
    ∀ᵐ u ∂insMeasure (spaceSpinMeasure S) (spinRegion U) J,
      inner ℂ g (cutPull (spaceSpinMeasure S) (spinRegion U)ᶜ σ
          (preparedKet S (chamberColumn S e U v (u ∘ ρ)))) =
        ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) *
          slice g (blockRestrict (spaceSpinMeasure S) (measurableSet_spinRegion hU) J v) u := by
  have hmem := (cut_quasi (spaceSpinMeasure S) (spinRegion U) ρ).ae
    (chamberColumn_memLp_ae S hU e v)
  filter_upwards [hmem, Measure.ae_ae_of_ae_prod (chamberColumn_block hU e J ρ σ hv)]
    with u hu hblock
  rw [preparedKet_eq_of_ae S hu.coeFn_toLp, L2.inner_def]
  unfold slice
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [cutPull_ae (spaceSpinMeasure S) (spinRegion U)ᶜ σ (hu.toLp _),
    (cut_quasi (spaceSpinMeasure S) (spinRegion U)ᶜ σ).ae hu.coeFn_toLp, hblock] with z h₁ h₂ h₃
  rw [RCLike.inner_apply', h₁, h₂, h₃]
  ring

/-- **The exterior marginal of one placement.** If the vector vanishes where the inside
list is in the region but not accepted, then integrating the squared overlap of the
exterior column with an exterior vector over the accepted old lists gives the squared norm
of the partial inner product of the block restriction. -/
theorem lintegral_inner_columnKet (hU : MeasurableSet U) (e : Fin a ⊕ Fin b ≃ Fin N)
    (J : Finset (Fin N)) (ρ : Fin a ≃ Ins J) (σ : Fin b ≃ Out J) {v : SpaceSpinL2 S N}
    (hv : v ∈ FermionSpace S N)
    (g : Lp ℂ 2 (outMeasure (spaceSpinMeasure S) (spinRegion U) J))
    {E : Set (SectorConfig a)} (hE : MeasurableSet E)
    (hvE : ∀ᵐ x ∂fermionConfigMeasure S N, (fun i => x (e (Sum.inl i))) ∈ chamberPositions U →
      (fun i => x (e (Sum.inl i))) ∉ E → v x = 0) :
    ∫⁻ y in E, ENNReal.ofReal (‖inner ℂ (cutPull (spaceSpinMeasure S) (spinRegion U)ᶜ σ
        (preparedKet S (chamberColumn S e U v y))) g‖ ^ 2) ∂fermionConfigMeasure S a =
      ∫⁻ u, ENNReal.ofReal (‖slice g
        (blockRestrict (spaceSpinMeasure S) (measurableSet_spinRegion hU) J v) u‖ ^ 2)
        ∂insMeasure (spaceSpinMeasure S) (spinRegion U) J := by
  have hO := measurableSet_spinRegion hU
  set G := blockRestrict (spaceSpinMeasure S) hO J v with hG
  set r : SectorConfig a → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (‖inner ℂ (cutPull (spaceSpinMeasure S) (spinRegion U)ᶜ σ
      (preparedKet S (chamberColumn S e U v y))) g‖ ^ 2) with hr
  have hr0 : ∀ y, y ∉ chamberPositions U → r y = 0 := by
    intro y hy
    simp only [hr]
    rw [columnKet_of_not_mem S e v hy, map_zero, inner_zero_left]
    simp
  have hsupp : (E.indicator r).support ⊆ Set.univ.pi fun _ : Fin a => spinRegion U := by
    intro y hy
    by_contra hn
    rw [← chamberPositions_eq_pi] at hn
    apply hy
    by_cases hyE : y ∈ E
    · rw [Set.indicator_of_mem hyE, hr0 y hn]
    · exact Set.indicator_of_notMem hyE _
  have hs : ((Equiv.Perm.sign (relabelPerm e J ρ σ) : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Units.ne_zero _)
  have h1 : ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) (spinRegion U) J).prod
      (outMeasure (spaceSpinMeasure S) (spinRegion U) J), ∀ i, u.1 i ∈ spinRegion U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_pi_restrict_mem (spaceSpinMeasure S) _ hO)
  have hG0 : ∀ᵐ u ∂(insMeasure (spaceSpinMeasure S) (spinRegion U) J).prod
      (outMeasure (spaceSpinMeasure S) (spinRegion U) J), u.1 ∘ ρ ∉ E → G u = 0 := by
    filter_upwards [(chartBlock_quasi S (spinRegion U) e J ρ σ).ae hvE, h1,
      fermion_chart_block S hO e J ρ σ hv] with u hq h1 hfb hE'
    have hin : (fun i => chamberJoin e (u.1 ∘ ρ, u.2 ∘ σ) (e (Sum.inl i))) = u.1 ∘ ρ := by
      funext i
      rw [chamberJoin_apply]
      rfl
    have hv0 := hq (by rw [hin]; exact fun i => h1 (ρ i)) (by rw [hin]; exact hE')
    rw [hv0] at hfb
    exact (mul_eq_zero.mp hfb.symm).resolve_left hs
  have hzero : ∀ᵐ u ∂insMeasure (spaceSpinMeasure S) (spinRegion U) J,
      u ∘ ρ ∉ E → slice g G u = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hG0] with u hu hE'
    unfold slice
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu] with z hz
    rw [hz hE', mul_zero]
    rfl
  rw [← lintegral_indicator hE, ← setLIntegral_eq_of_support_subset hsupp,
    ← (cut_preserving (spaceSpinMeasure S) (spinRegion U) ρ).lintegral_comp_emb (cut_embedding ρ)]
  apply lintegral_congr_ae
  filter_upwards [inner_cut_columnKet hU e J ρ σ hv g, hzero] with u hu hz
  by_cases hE' : u ∘ ρ ∈ E
  · rw [Set.indicator_of_mem hE']
    simp only [hr]
    rw [← norm_inner_symm, hu, norm_mul, norm_sign_cast, one_mul]
  · rw [Set.indicator_of_notMem hE', hz hE']
    simp

end Column

theorem measurableSet_block_pi {ι α : Type*} [Fintype ι] [MeasurableSpace α] {O : Set α}
    (hO : MeasurableSet O) (J : Finset ι) : MeasurableSet (block O J) := by
  classical
  have h : block O J = Set.univ.pi fun i => if i ∈ J then O else Oᶜ := by
    ext x
    simp only [block, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ J <;> simp [hi]
  rw [h]
  exact MeasurableSet.univ_pi fun i => by
    by_cases hi : i ∈ J
    · simpa [hi] using hO
    · simpa [hi] using hO.compl

theorem overlapForm_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x u : H) :
    overlapForm (fun _ : Unit => x) u = ENNReal.ofReal (‖inner ℂ x u‖ ^ 2) := by
  unfold overlapForm
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

theorem overlapTrace_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H)
    (T : H →L[ℂ] H) :
    overlapTrace (fun _ : Unit => x) T = ENNReal.ofReal (inner ℂ x (T x)).re := by
  unfold overlapTrace
  rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-! ### Facts of the chart banks -/

/-- The accepted inside lists of the placement `I`. -/
abbrev insideLists (I : w.Placement) : Set (SectorConfig (innerCount I.val - 2 + 2)) :=
  directInsideLists w.D.S w.L w.D.z w.D.t W w.D.r w.D.ℓ (innerCount I.val - 2 + 2)

theorem measurableSet_insideLists (I : w.Placement) : MeasurableSet (w.insideLists I) :=
  measurableSet_directInsideLists w.D.S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ _

theorem measurableSet_core : MeasurableSet w.core :=
  measurableSet_radialCoreBall w.D.S w.D.z w.D.t

/-- The outcome probabilities are measurable, lie in `[0, 1]` and sum to the indicator of
the accepted lists. -/
theorem outcomeWeight_spec (I : w.Placement) :
    (∀ j, Measurable (w.outcomeWeight I j)) ∧ (∀ j y, w.outcomeWeight I j y ∈ Icc (0 : ℝ) 1) ∧
      ∀ y, HasSum (fun j => w.outcomeWeight I j y)
        ((w.insideLists I).indicator (fun _ => (1 : ℝ)) y) := by
  obtain ⟨mp, _, range, prob, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (w.banks (placementChart I) d.hu d.ub))
  exact ⟨mp, range, prob⟩

theorem measurableSet_activeLists (I : w.Placement)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) : MeasurableSet (w.activeLists I j) :=
  measurableSet_lt measurable_const ((w.outcomeWeight_spec I).1 j)

theorem outcomeWeight_of_not_active (I : w.Placement)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) {y : SectorConfig (innerCount I.val - 2 + 2)}
    (hy : y ∉ w.activeLists I j) : w.outcomeWeight I j y = 0 :=
  le_antisymm (not_lt.mp hy) ((w.outcomeWeight_spec I).2.1 j y).1

/-- The occupied rows are jointly measurable in the old list and the position. -/
theorem measurable_outcomeRows (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (i : Fin (innerCount I.val - 2 + 2)) :
    Measurable (fun z : SectorConfig (innerCount I.val - 2 + 2) × Cell =>
      w.outcomeRows I j z.1 i z.2) := by
  obtain ⟨_, mF, _, _, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (w.banks (placementChart I) d.hu d.ub))
  by_cases card : j.2.card = innerCount I.val - 2 + 2
  · let enum := (Fintype.equivFinOfCardEq
      (show Fintype.card (↥j.2) = innerCount I.val - 2 + 2 from
        (Fintype.card_coe _).trans card)).symm
    have eqn (z : SectorConfig (innerCount I.val - 2 + 2)) : w.outcomeRows I j z i =
        Classical.choose (Classical.choose_spec (w.banks (placementChart I) d.hu d.ub)) j.1
          (enum i).val z := by
      simp only [outcomeRows, maskRows, card, ↓reduceDIte]
      rfl
    simp_rw [eqn]
    exact mF j.1 (enum i).val
  · simpa only [outcomeRows, maskRows, card, ↓reduceDIte, ContinuousMap.zero_apply] using
      (measurable_const (a := (0 : ℝ)))

/-- The rows of an outcome of positive probability are orthonormal and vanish off the core. -/
theorem outcomeRows_spec (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) (hp : 0 < w.outcomeWeight I j y) :
    (∀ i i', (∫ θ, w.outcomeRows I j y i θ * w.outcomeRows I j y i' θ ∂cellMeasure w.D.S) =
      if i = i' then 1 else 0) ∧
    ∀ i θ, θ ∉ w.core → w.outcomeRows I j y i θ = 0 := by
  have lh : 0 < w.D.ℓ := (physical_collar_width w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
  let n := innerCount I.val - 2
  let S := w.D.S
  let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n+2)
  let y' := fun (v : E) (i : Fin (n+2)) => w.L (v.val i).1
  let aᵢ := fun (v : E) i => clippedRadius w.D.z w.D.t W w.D.r (y' v i)
  have pos (v : E) i : 0 < aᵢ v i := (half_pos lh).trans_le (v.property.2.1 i)
  have small (v : E) i : aᵢ v i ≤ greenInjectivityRadius S := by
    have bound : aᵢ v i ≤ (w.D.t-‖y' v i-w.D.z‖)/2 := min_le_left _ _
    have hfit : 2*((2*W+2)*w.D.r+3*w.D.r) < greenInjectivityRadius S := w.D.fit
    have ht2 : w.D.t ≤ (2*W+2)*w.D.r + w.D.r := w.D.ht.2
    have ha : 0 < (2*W+2)*w.D.r+3*w.D.r := w.D.ha
    linarith [w.D.hr, norm_nonneg (y' v i-w.D.z)]
  have supp (v : E) i : tsupport (blobRoot d.u (aᵢ v i) (y' v i)) ⊆ Metric.closedBall w.D.z w.D.t :=
    (clippedRoot_support d.hu (pos v i)).trans
      (Metric.closedBall_subset_closedBall (sub_le_self _ (pos v i).le))
  exact (w.banks (placementChart I) d.hu d.ub).row_controls d.hu pos small supp j y hp

/-- The inside determinant of an active old list is supported in the core region. -/
theorem insideWave_support (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) (hp : 0 < w.outcomeWeight I j y)
    (z : SectorConfig (innerCount I.val - 2 + 2))
    (hz : z ∉ Set.univ.pi fun _ : Fin (innerCount I.val - 2 + 2) => spinRegion w.core) :
    w.insideWave I j y z = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, (z k).1 ∉ w.core := by
    by_contra hcon
    refine hz fun i _ => ?_
    by_contra hni
    exact hcon ⟨i, hni⟩
  have h0 := boxSlater_eq_zero_outside (fun i => ⇑(w.outcomeRows I j y i)) w.core
    (fun i θ hθ => (w.outcomeRows_spec I j y hp).2 i θ hθ) (fun i => (z i).1) k hk
  unfold insideWave fixedSpinTrial
  rw [h0, mul_zero, Complex.ofReal_zero]

/-- The inside determinant of an active old list has unit mass. -/
theorem insideWave_mass (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) (hp : 0 < w.outcomeWeight I j y) :
    ∫ z, ‖w.insideWave I j y z‖ ^ 2 ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) = 1 := by
  have h (z : SectorConfig (innerCount I.val - 2 + 2)) : ‖w.insideWave I j y z‖ ^ 2 =
      (fixedSpinTrial (fun i => (y i).2) (boxSlater fun i => ⇑(w.outcomeRows I j y i)) z) ^ 2 := by
    unfold insideWave
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [h]
  rw [fixedSpinTrial_mass]
  exact boxSlater_normalized (cellMeasure w.D.S) _
    (fun i => (w.outcomeRows I j y i).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    (w.outcomeRows_spec I j y hp).1

/-- The inside determinant is jointly measurable in the old list and the configuration. -/
theorem measurable_insideWave (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    Measurable (fun q : SectorConfig (innerCount I.val - 2 + 2) ×
      SectorConfig (innerCount I.val - 2 + 2) => w.insideWave I j q.1 q.2) := by
  classical
  have entry (i k : Fin (innerCount I.val - 2 + 2)) :
      Measurable (fun q : SectorConfig (innerCount I.val - 2 + 2) ×
        SectorConfig (innerCount I.val - 2 + 2) => w.outcomeRows I j q.1 i (q.2 k).1) :=
    (w.measurable_outcomeRows I j i).comp
      (measurable_fst.prodMk (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)))
  have slater : Measurable (fun q : SectorConfig (innerCount I.val - 2 + 2) ×
      SectorConfig (innerCount I.val - 2 + 2) =>
      boxSlater (fun i => ⇑(w.outcomeRows I j q.1 i)) (fun i => (q.2 i).1)) := by
    simp only [boxSlater, Matrix.det_apply', Matrix.of_apply]
    exact (Finset.measurable_sum Finset.univ fun σ _ =>
      (Finset.measurable_prod Finset.univ fun i _ => entry (σ i) i).const_mul _).const_mul _
  let word := fun z : SectorConfig (innerCount I.val - 2 + 2) => fun i => (z i).2
  have mw : Measurable word :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  have words : Measurable (fun q : SectorConfig (innerCount I.val - 2 + 2) ×
      SectorConfig (innerCount I.val - 2 + 2) => (word q.1, word q.2)) :=
    (mw.comp measurable_fst).prodMk (mw.comp measurable_snd)
  have spin : Measurable (fun t : (Fin (innerCount I.val - 2 + 2) → Fin 2) ×
      (Fin (innerCount I.val - 2 + 2) → Fin 2) => symmetricSpin t.1 t.2) :=
    measurable_of_countable _
  exact Complex.continuous_ofReal.measurable.comp ((spin.comp words).mul slater)

/-- The inside determinant is a measurable family of `L²` vectors. -/
theorem aestronglyMeasurable_insideKet (I : w.Placement)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    AEStronglyMeasurable (w.insideKet I j)
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) :=
  preparedKet_measurable _ w.D.S _ (w.measurable_insideWave I j)
    (ae_of_all _ fun y => w.insideWave_memLp I j y)

/-- Summing the outcome probabilities over the outcomes gives the accepted lists. -/
theorem tsum_lintegral_active (I : w.Placement)
    (f : SectorConfig (innerCount I.val - 2 + 2) → ℝ≥0∞)
    (hf : AEMeasurable f (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2))) :
    ∑' j, ∫⁻ y in w.activeLists I j, ENNReal.ofReal (w.outcomeWeight I j y) * f y
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) =
      ∫⁻ y in w.insideLists I, f y ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  obtain ⟨mp, range, prob⟩ := w.outcomeWeight_spec I
  have hset (j : WindowOutcome (innerCount I.val - 2 + 2)) :
      ∫⁻ y in w.activeLists I j, ENNReal.ofReal (w.outcomeWeight I j y) * f y
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) =
      ∫⁻ y, ENNReal.ofReal (w.outcomeWeight I j y) * f y
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
    apply setLIntegral_eq_of_support_subset
    intro y hy
    by_contra hn
    apply hy
    simp [w.outcomeWeight_of_not_active I j hn]
  simp_rw [hset]
  rw [← lintegral_tsum (f := fun j y => ENNReal.ofReal (w.outcomeWeight I j y) * f y)
      fun j => ((ENNReal.measurable_ofReal.comp (mp j)).aemeasurable.mul hf),
    ← lintegral_indicator (w.measurableSet_insideLists I)]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.tsum_mul_right,
    ← ENNReal.ofReal_tsum_of_nonneg (fun j => (range j y).1) (prob y).summable, (prob y).tsum_eq]
  by_cases hy : y ∈ w.insideLists I
  · simp [Set.indicator_of_mem hy]
  · simp [Set.indicator_of_notMem hy]

/-- The gated levels vanish where the inside list of a chart is in the core but not
accepted (`w.lists`). -/
theorem gatedKet_lists (I : w.Placement) (m : ℕ) :
    ∀ᵐ x ∂fermionConfigMeasure w.D.S w.D.N,
      (fun i => x (placementChart I (Sum.inl i))) ∈ chamberPositions w.core →
      (fun i => x (placementChart I (Sum.inl i))) ∉ w.insideLists I → w.gatedKet m x = 0 := by
  have coeff : ⇑(w.gatedKet m) =ᵐ[fermionConfigMeasure w.D.S w.D.N]
      fun x => (w.D.gate x : ℂ) * w.D.B.ψ m x := MemLp.coeFn_toLp _
  filter_upwards [coeff] with x hx hin hE
  rw [hx]
  have hg : w.D.gate x = 0 := by
    by_contra hg
    let ι : Fin (innerCount I.val - 2 + 2) ↪ Fin w.D.N :=
      ⟨fun i => placementChart I (Sum.inl i),
        fun i i' h => Sum.inl_injective ((placementChart I).injective h)⟩
    exact hE (w.lists x hg ι hin).2.2
  simp [hg]

/-- The gated levels vanish on every block with fewer than two inside labels. -/
theorem blockRestrict_gatedKet_of_lt (J : Finset (Fin w.D.N)) (hJ2 : J.card < 2) (m : ℕ) :
    blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core) J
      (w.gatedKet m) = 0 := by
  have hO := measurableSet_spinRegion w.measurableSet_core
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_blockRestrict_sq]
  refine integral_eq_zero_of_ae ?_
  have coeff : ⇑(w.gatedKet m) =ᵐ[fermionConfigMeasure w.D.S w.D.N]
      fun x => (w.D.gate x : ℂ) * w.D.B.ψ m x := MemLp.coeFn_toLp _
  filter_upwards [ae_restrict_of_ae coeff, ae_restrict_mem (measurableSet_block_pi hO J)]
    with x hx hxb
  have hcount : taggedCount w.core x = J.card := by
    classical
    unfold taggedCount regionTagCount
    congr 2
    ext i
    simpa [spinRegion] using hxb i
  have hg : w.D.gate x = 0 := by
    have h2 : ¬ (2 ≤ taggedCount w.core x) := by
      rw [hcount, not_le]
      exact_mod_cast hJ2
    rw [w.val x]
    simp only [h2, ↓reduceIte]
  rw [hx, hg]
  simp

theorem innerCount_eq_card {N : ℕ} (I : Finset (Fin N)) : innerCount I = I.card :=
  Fintype.card_coe I

/-- No crowded placement has fewer than two inside labels. -/
theorem isEmpty_count_of_lt (n : Fin (w.D.N + 1)) (hn : (n : ℕ) < 2) :
    IsEmpty {I : w.Placement // w.count I = n} := by
  refine ⟨fun I => ?_⟩
  have h1 : (w.count I.1 : ℕ) = innerCount I.1.val := rfl
  have h2 := I.1.property.1
  rw [I.2] at h1
  omega

/-- The crowded placements with `n ≥ 2` inside labels are the `n`-subsets of the labels. -/
theorem tsum_count_const (n : Fin (w.D.N + 1)) (hn : 2 ≤ (n : ℕ)) (Z : ℝ≥0∞) :
    ∑' _ : {I : w.Placement // w.count I = n}, Z = (w.D.N.choose n : ℝ≥0∞) * Z := by
  classical
  let e : {I : w.Placement // w.count I = n} ≃ {s : Finset (Fin w.D.N) // s.card = n} :=
    { toFun := fun I => ⟨I.1.val, by rw [← w.count_val, I.2]⟩
      invFun := fun s => ⟨⟨s.1, by
          have h : innerCount s.1 = n := (innerCount_eq_card s.1).trans s.2
          rw [h]
          exact ⟨hn, by exact_mod_cast hn⟩⟩,
        Fin.ext (by rw [w.count_val]; exact s.2)⟩
      left_inv := fun I => Subtype.ext (Subtype.ext rfl)
      right_inv := fun s => Subtype.ext rfl }
  rw [← e.symm.tsum_eq (fun _ => Z), tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul]

/-- Integration over the mixing measure: the sum over the placements of the count, the
levels and the outcomes of the integrals over the active old lists. -/
theorem lintegral_trialMeasure (n : Fin (w.D.N + 1))
    (F : ∀ (I : {I : w.Placement // w.count I = n}), ℕ →
      ∀ (_ : WindowOutcome (innerCount I.1.val - 2 + 2)),
        SectorConfig (innerCount I.1.val - 2 + 2) → ℝ≥0∞) :
    ∫⁻ t, F t.1.1 t.1.2.1 t.1.2.2 t.2.1 ∂w.trialMeasure n =
      ∑' I : {I : w.Placement // w.count I = n}, ∑' level, ∑' j,
        ∫⁻ y in w.activeLists I.1 j, F I level j y
          ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2) := by
  have h := lintegral_sigmaSum_subtype
    (fun i : w.TrialIndex n => fermionConfigMeasure w.D.S (innerCount i.1.1.val - 2 + 2))
    (fun i => w.activeLists i.1.1 i.2.2) (fun i => w.measurableSet_activeLists i.1.1 i.2.2)
    (fun i y => F i.1 i.2.1 i.2.2 y)
  refine h.trans ?_
  rw [tsum_sigma' (f := fun i : w.TrialIndex n => ∫⁻ y in w.activeLists i.1.1 i.2.2,
    F i.1 i.2.1 i.2.2 y ∂fermionConfigMeasure w.D.S (innerCount i.1.1.val - 2 + 2))]
  refine tsum_congr fun I => ?_
  exact tsum_prod (f := fun level j => ∫⁻ y in w.activeLists I.1 j, F I level j y
    ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2))

end CalibratedWindow

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

local instance (J : Finset (Fin w.D.N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin w.D.N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-! ### The exterior marginal -/

theorem summable_gibbs_overlap (f : SpaceSpinL2 w.D.S w.D.N) :
    Summable fun m => ‖inner ℂ (w.gatedKet m) f‖ ^ 2 * canonicalGibbs w.D.B.levels m := by
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (sq_nonneg _) (canonicalGibbs_pos _ m).le) (fun m => ?_)
    ((canonicalGibbs_summable w.D.B.levels).mul_left (‖f‖ ^ 2))
  refine mul_le_mul_of_nonneg_right ?_ (canonicalGibbs_pos _ m).le
  have h1 : ‖inner ℂ (w.gatedKet m) f‖ ≤ ‖f‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (w.D.B.radialGatedKet_norm_le _ _ w.D.gate_le m))
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The quadratic form of the postselected operator, in `[0, ∞]`. -/
theorem ofReal_T_form (f : SpaceSpinL2 w.D.S w.D.N) :
    ENNReal.ofReal (inner ℂ f (w.D.T f)).re =
      ENNReal.ofReal w.D.p⁻¹ * ∑' m, ENNReal.ofReal (canonicalGibbs w.D.B.levels m) *
        ENNReal.ofReal (‖inner ℂ (w.gatedKet m) f‖ ^ 2) := by
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  have data := w.D.B.radialSelectedOperator_data w.D.gate w.D.gate.continuous.measurable
    w.D.gate_le w.hp
  rw [show w.D.T = w.D.B.radialSelectedOperator w.D.gate w.D.gate.continuous.measurable
      w.D.gate_le from rfl, data.2.2 f, Complex.ofReal_re, pe, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr w.p_pos.le),
    ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (sq_nonneg _) (canonicalGibbs_pos _ m).le) (w.summable_gibbs_overlap f)]
  congr 1
  refine tsum_congr fun m => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_comm]

variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

/-- The exterior column of a level, cut off the core and relabelled to the block `Jn n`. -/
def colVec {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) (level : ℕ)
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
      (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ) :=
  cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)ᶜ (w.relabelOut Jn hJ I h)
    (w.columnKet I level y)

theorem aestronglyMeasurable_colVec {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (level : ℕ) :
    AEStronglyMeasurable (w.colVec Jn hJ I h level)
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) :=
  (cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)ᶜ
    (w.relabelOut Jn hJ I h)).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_columnKet w.D.S w.measurableSet_core (placementChart I)
      (w.gatedKet level))

/-- **The exterior marginal of the postselected operator**, for every
block API that satisfies `RegionBlockSpec`. -/
theorem tMarginal {api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn)
      (BlockOut w.D.S w.core Jn) (BlockProd w.D.S w.core Jn)}
    (spec : RegionBlockSpec w.D.S w.core Jn (measurableSet_spinRegion w.measurableSet_core) api) :
    w.TMarginalStatement Jn hJ api := by
  intro n κ _ ψ g
  have hO := measurableSet_spinRegion w.measurableSet_core
  obtain ⟨G, hG⟩ : ∃ G : ℕ → BlockProd w.D.S w.core Jn n, ∀ m, G m =
      blockRestrict (spaceSpinMeasure w.D.S) hO (Jn n) (w.gatedKet m) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ≥0∞, ∀ m, Y m = ∑' k, ENNReal.ofReal (‖inner ℂ
      (ProductHilbertBasis.prodLp
        ((ψ k : BlockIn w.D.S w.core Jn n) : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
          (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)))
        (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
          (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))) (G m)‖ ^ 2) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ≥0∞, Z = ∑' m, ENNReal.ofReal (canonicalGibbs w.D.B.levels m) * Y m :=
    ⟨_, rfl⟩
  -- the left side
  have hL : (∑' k, ENNReal.ofReal (inner ℂ (api.B n (api.tens n (ψ k) g))
      (w.D.T (api.B n (api.tens n (ψ k) g)))).re) =
      ENNReal.ofReal w.D.p⁻¹ * (ENNReal.ofReal (w.D.N.choose (Jn n).card : ℝ) * Z) := by
    have term (k : κ) (m : ℕ) : ENNReal.ofReal (‖inner ℂ (w.gatedKet m)
        (api.B n (api.tens n (ψ k) g))‖ ^ 2) =
        ENNReal.ofReal (w.D.N.choose (Jn n).card : ℝ) * ENNReal.ofReal (‖inner ℂ
          (ProductHilbertBasis.prodLp
            ((ψ k : BlockIn w.D.S w.core Jn n) : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
              (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)))
            (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
              (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))) (G m)‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      rw [← norm_inner_symm, api.adj n _ _ (w.gatedKet_mem_fermion m), spec.tens, spec.R,
        inner_smul_right, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_fin, hG]
    simp_rw [w.ofReal_T_form, term]
    calc (∑' k, ENNReal.ofReal w.D.p⁻¹ * ∑' m, ENNReal.ofReal (canonicalGibbs w.D.B.levels m) *
          (ENNReal.ofReal (w.D.N.choose (Jn n).card : ℝ) * ENNReal.ofReal (‖inner ℂ
            (ProductHilbertBasis.prodLp
              ((ψ k : BlockIn w.D.S w.core Jn n) : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
                (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)))
              (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
                (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))) (G m)‖ ^ 2)))
        = ENNReal.ofReal w.D.p⁻¹ * ∑' m, ∑' k, ENNReal.ofReal (canonicalGibbs w.D.B.levels m) *
          (ENNReal.ofReal (w.D.N.choose (Jn n).card : ℝ) * ENNReal.ofReal (‖inner ℂ
            (ProductHilbertBasis.prodLp
              ((ψ k : BlockIn w.D.S w.core Jn n) : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
                (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)))
              (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
                (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))) (G m)‖ ^ 2)) := by
          rw [ENNReal.tsum_mul_left, tsum_comm]
      _ = ENNReal.ofReal w.D.p⁻¹ * ∑' m, ENNReal.ofReal (w.D.N.choose (Jn n).card : ℝ) *
          (ENNReal.ofReal (canonicalGibbs w.D.B.levels m) * Y m) := by
          congr 1
          refine tsum_congr fun m => ?_
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, hY, mul_left_comm]
      _ = _ := by rw [ENNReal.tsum_mul_left, hZ]
  -- the right side
  have hR : ∫⁻ t, ENNReal.ofReal (‖inner ℂ (w.trialOut Jn hJ n t) g‖ ^ 2) ∂w.trialMeasure n =
      ∑' _ : {I : w.Placement // w.count I = n}, Z := by
    rw [show (∫⁻ t, ENNReal.ofReal (‖inner ℂ (w.trialOut Jn hJ n t) g‖ ^ 2) ∂w.trialMeasure n) = _
      from w.lintegral_trialMeasure n (fun I level j y => ENNReal.ofReal (‖inner ℂ
        ((Real.sqrt (canonicalGibbs w.D.B.levels level * w.outcomeWeight I.1 j y) : ℂ) •
          (asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict
            (spinRegion w.core)ᶜ)).orthogonalProjectionOnto
            (w.colVec Jn hJ I.1 I.2 level y)) g‖ ^ 2)), hZ]
    refine tsum_congr fun I => ?_
    refine tsum_congr fun m => ?_
    obtain ⟨_, range, _⟩ := w.outcomeWeight_spec I.1
    have hc := (canonicalGibbs_pos w.D.B.levels m).le
    have hint (j : WindowOutcome (innerCount I.1.val - 2 + 2))
        (y : SectorConfig (innerCount I.1.val - 2 + 2)) : ENNReal.ofReal (‖inner ℂ
        ((Real.sqrt (canonicalGibbs w.D.B.levels m * w.outcomeWeight I.1 j y) : ℂ) •
          (asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict
            (spinRegion w.core)ᶜ)).orthogonalProjectionOnto
            (w.colVec Jn hJ I.1 I.2 m y)) g‖ ^ 2) =
        ENNReal.ofReal (w.outcomeWeight I.1 j y) *
          (ENNReal.ofReal (canonicalGibbs w.D.B.levels m) * ENNReal.ofReal (‖inner ℂ
            (w.colVec Jn hJ I.1 I.2 m y) (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
              (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))‖ ^ 2)) := by
      rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (range j y).1]
      congr 1
      rw [inner_smul_left, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, norm_mul,
        mul_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (mul_nonneg hc (range j y).1)]
      ring
    simp_rw [hint]
    have hcont : Continuous fun v : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
        (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ) =>
        ‖inner ℂ v (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
          (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))‖ ^ 2 :=
      (continuous_id.inner continuous_const).norm.pow 2
    have hsm : AEStronglyMeasurable (fun y => ‖inner ℂ (w.colVec Jn hJ I.1 I.2 m y)
          (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
            (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))‖ ^ 2)
        (fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2)) :=
      hcont.comp_aestronglyMeasurable (w.aestronglyMeasurable_colVec Jn hJ I.1 I.2 m)
    have haem : AEMeasurable (fun y => ENNReal.ofReal (canonicalGibbs w.D.B.levels m) *
        ENNReal.ofReal (‖inner ℂ (w.colVec Jn hJ I.1 I.2 m y)
          (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
            (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))‖ ^ 2))
        (fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2)) :=
      hsm.aemeasurable.ennreal_ofReal.const_mul _
    rw [w.tsum_lintegral_active I.1 _ haem, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hcol := lintegral_inner_columnKet w.measurableSet_core (placementChart I.1) (Jn n)
      (w.relabelIn Jn hJ I.1 I.2) (w.relabelOut Jn hJ I.1 I.2) (w.gatedKet_mem_fermion m)
      (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
        (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))
      (w.measurableSet_insideLists I.1) (w.gatedKet_lists I.1 m)
    refine hcol.trans ?_
    rw [hY, hG]
    exact (tsum_inner_prodLp_basis
      (asymL2 (Ins (Jn n)) ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core))) ψ
      (g : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
        (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ)) _
      (slice_mem_asymL2 (spaceSpinMeasure w.D.S) (Jn n) _ _
        (blockRestrict_mem_blockAsym (spaceSpinMeasure w.D.S) hO (Jn n)
          (fermion_mem_asymL2 w.D.S (w.gatedKet_mem_fermion m))))).symm
  rw [hL, hR]
  congr 1
  by_cases hn : (n : ℕ) < 2
  · have := w.isEmpty_count_of_lt n hn
    rw [tsum_empty]
    have hG0 (m : ℕ) : G m = 0 := by
      rw [hG]
      exact w.blockRestrict_gatedKet_of_lt (Jn n) (by rw [hJ]; exact hn) m
    have hZ0 : Z = 0 := by
      rw [hZ]
      simp [hY, hG0]
    rw [hZ0, mul_zero]
  · rw [w.tsum_count_const n (not_lt.mp hn) Z, hJ, ENNReal.ofReal_natCast]

/-! ### The separable form -/

/-- The inside vector of a placement, an outcome and an old list. -/
def inVec {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) (y : SectorConfig (innerCount I.val - 2 + 2)) :
    BlockIn w.D.S w.core Jn n :=
  ⟨cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core) (w.relabelIn Jn hJ I h) (w.insideKet I j y),
    cutPull_mem_asymL2 _ _ _ (w.insideKet_mem_asym _ _ _)⟩

/-- The exterior vector of a placement, a level, an outcome and an old list. -/
def outVec {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) (level : ℕ)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) (y : SectorConfig (innerCount I.val - 2 + 2)) :
    BlockOut w.D.S w.core Jn n :=
  (Real.sqrt (canonicalGibbs w.D.B.levels level * w.outcomeWeight I j y) : ℂ) •
    (asymL2 (Out (Jn n))
      ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ)).orthogonalProjectionOnto
      (w.colVec Jn hJ I h level y)

/-- For almost every old list the exterior column is square integrable and its cut is
antisymmetric. -/
theorem colVec_mem_asym_ae {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (level : ℕ) :
    ∀ᵐ y ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2),
      MemLp (chamberColumn w.D.S (placementChart I) w.core (w.gatedKet level) y) 2
          (fermionConfigMeasure w.D.S (outerCount I.val)) ∧
        w.colVec Jn hJ I h level y ∈
          asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ) := by
  filter_upwards [chamberColumn_memLp_ae w.D.S w.measurableSet_core (placementChart I)
      (w.gatedKet level),
    chamberColumn_exterior_antisymmetric w.D.S (placementChart I) w.core (w.gatedKet level)
      (w.gatedKet_mem_fermion level)] with y hy hanti
  refine ⟨hy, ?_⟩
  unfold colVec columnKet
  rw [preparedKet_eq_of_ae w.D.S hy.coeFn_toLp]
  exact cutPull_mem_asymL2 _ _ _ (toLp_mem_asymL2_ae (spaceSpinMeasure w.D.S) hy hanti)

include hJ in
/-- The window multiplicity of a placement of count `n` is `C(N, n)`. -/
theorem windowMultiplicity_placement {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) :
    windowMultiplicity (placementChart I) = (w.D.N.choose (Jn n).card : ℝ) := by
  rw [windowMultiplicity_eq_choose, placementChart_labels, ← w.count_val, h, hJ]

/-- **The bank ket of an active old list in block coordinates.** -/
theorem norm_inner_bank_ket {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (level : ℕ) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) (hp : 0 < w.outcomeWeight I j y)
    (hcol : MemLp (chamberColumn w.D.S (placementChart I) w.core (w.gatedKet level) y) 2
      (fermionConfigMeasure w.D.S (outerCount I.val)))
    {x : SpaceSpinL2 w.D.S w.D.N} (hx : x ∈ FermionSpace w.D.S w.D.N) :
    ‖inner ℂ ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le level j y) x‖ ^ 2 =
      w.outcomeWeight I j y * windowMultiplicity (placementChart I) ^ 2 *
        ‖inner ℂ (ProductHilbertBasis.prodLp
          ((w.inVec Jn hJ I h j y : BlockIn w.D.S w.core Jn n) :
            Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
              (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)))
          (w.colVec Jn hJ I h level y))
          (blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core)
            (Jn n) x)‖ ^ 2 := by
  have hO := measurableSet_spinRegion w.measurableSet_core
  have hψO : ∀ z, z ∉ Set.univ.pi (fun _ : Fin (outerCount I.val) => (spinRegion w.core)ᶜ) →
      chamberColumn w.D.S (placementChart I) w.core (w.gatedKet level) y z = 0 := by
    intro z hz
    unfold chamberColumn
    refine Set.indicator_of_notMem (fun hmem => hz fun i _ => ?_) _
    exact (show z ∈ chamberPositions w.coreᶜ from hmem.2) i
  have key := inner_preparedKet_block w.D.S hO (placementChart I) (Jn n) (w.relabelIn Jn hJ I h)
    (w.relabelOut Jn hJ I h) (w.insideWave_memLp I j y) hcol (w.insideWave_support I j y hp) hψO
    ((Real.sqrt (w.outcomeWeight I j y) : ℂ) *
      ((chamberStabilizer (insideLabels (placementChart I))).card : ℂ)⁻¹) hx
  have hket : (w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le level j y =
      preparedKet w.D.S (fun z => ((Real.sqrt (w.outcomeWeight I j y) : ℂ) *
        ((chamberStabilizer (insideLabels (placementChart I))).card : ℂ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin w.D.N), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (w.insideWave I j y ((chamberJoin (placementChart I)).symm (z ∘ τ)).1 *
            chamberColumn w.D.S (placementChart I) w.core (w.gatedKet level) y
              ((chamberJoin (placementChart I)).symm (z ∘ τ)).2)) := by
    rw [w.bank_ket]
    congr 1
    funext z
    unfold chamberWaveExtension
    rw [mul_assoc]
  have hin : ((w.inVec Jn hJ I h j y : BlockIn w.D.S w.core Jn n) :
      Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
        (spaceSpinMeasure w.D.S).restrict (spinRegion w.core))) =
      cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core) (w.relabelIn Jn hJ I h)
        ((w.insideWave_memLp I j y).toLp _) := by
    rw [← w.insideKet_eq]
    rfl
  have hout : w.colVec Jn hJ I h level y =
      cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)ᶜ (w.relabelOut Jn hJ I h)
        (hcol.toLp _) := by
    unfold colVec columnKet
    rw [preparedKet_eq_of_ae w.D.S hcol.coeFn_toLp]
  rw [hket, key, hin, hout]
  exact norm_ket_coeff_sq _ hp.le _ _ _

/-- **The product vector against the block image**, for an antisymmetric exterior factor. -/
theorem norm_inner_tens_sq {api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn)
      (BlockOut w.D.S w.core Jn) (BlockProd w.D.S w.core Jn)}
    (spec : RegionBlockSpec w.D.S w.core Jn (measurableSet_spinRegion w.measurableSet_core) api)
    (n : Fin (w.D.N + 1)) (a : BlockIn w.D.S w.core Jn n)
    (v : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) =>
      (spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))
    (hv : v ∈ asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))
    (s : ℝ) (hs : 0 ≤ s) (x : SpaceSpinL2 w.D.S w.D.N) :
    ‖inner ℂ (api.tens n a ((Real.sqrt s : ℂ) •
        (asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict
          (spinRegion w.core)ᶜ)).orthogonalProjectionOnto v)) (api.R n x)‖ ^ 2 =
      s * (w.D.N.choose (Jn n).card : ℝ) *
        ‖inner ℂ (ProductHilbertBasis.prodLp
          (a : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) =>
            (spaceSpinMeasure w.D.S).restrict (spinRegion w.core))) v)
          (blockRestrict (spaceSpinMeasure w.D.S) (measurableSet_spinRegion w.measurableSet_core)
            (Jn n) x)‖ ^ 2 := by
  have hP : (asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict
      (spinRegion w.core)ᶜ)).orthogonalProjectionOnto v = ⟨v, hv⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨v, hv⟩ : asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ))
  rw [hP, map_smul, inner_smul_left, spec.tens, spec.R, inner_smul_right, norm_mul, norm_mul,
    mul_pow, mul_pow, RCLike.norm_conj, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hs, Real.sq_sqrt (Nat.cast_nonneg _),
    Fintype.card_fin]
  ring

/-- **One outcome of one level of one placement**: the weighted ket integral of the trace
identity is the integral of the separable overlap over the active old lists. -/
theorem lintegral_ket_eq {api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn)
      (BlockOut w.D.S w.core Jn) (BlockProd w.D.S w.core Jn)}
    (spec : RegionBlockSpec w.D.S w.core Jn (measurableSet_spinRegion w.measurableSet_core) api)
    {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) (level : ℕ)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) {x : SpaceSpinL2 w.D.S w.D.N}
    (hx : x ∈ FermionSpace w.D.S w.D.N) :
    ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
        (ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
          ∫⁻ y, ENNReal.ofReal (‖inner ℂ x
            ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le level j y)‖ ^ 2)
            ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) =
      ∫⁻ y in w.activeLists I j, ENNReal.ofReal (‖inner ℂ
        (api.tens n (w.inVec Jn hJ I h j y) (w.outVec Jn hJ I h level j y)) (api.R n x)‖ ^ 2)
        ∂fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2) := by
  have hc := (canonicalGibbs_pos w.D.B.levels level).le
  have hm := windowMultiplicity_pos (placementChart I)
  have hsupp : (fun y => ENNReal.ofReal (‖inner ℂ x
      ((w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le level j y)‖ ^ 2)).support ⊆
      w.activeLists I j := by
    intro y hy
    by_contra hn
    apply hy
    have hk : (w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le level j y = 0 := by
      rw [w.bank_ket, w.outcomeWeight_of_not_active I j hn]
      simp only [Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
      exact preparedKet_zero w.D.S _
    simp [hk]
  rw [← setLIntegral_eq_of_support_subset hsupp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (w.measurableSet_activeLists I j),
    ae_restrict_of_ae (w.colVec_mem_asym_ae Jn hJ I h level)] with y hy hcol
  have hp : 0 < w.outcomeWeight I j y := hy
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le)]
  congr 1
  rw [← norm_inner_symm, w.norm_inner_bank_ket Jn hJ I h level j y hp hcol.1 hx]
  unfold outVec
  rw [w.norm_inner_tens_sq Jn spec n _ _ hcol.2 _ (mul_nonneg hc hp.le) x,
    ← w.windowMultiplicity_placement Jn hJ I h]
  have hm0 := hm.ne'
  field_simp

/-- The sum over the counts of the sums over the placements of each count. -/
theorem sum_count (f : w.Placement → ℝ≥0∞) :
    ∑ n, ∑' I : {I : w.Placement // w.count I = n}, f I.1 = ∑' I, f I := by
  calc ∑ n, ∑' I : {I : w.Placement // w.count I = n}, f I.1
      = ∑' n, ∑' I : {I : w.Placement // w.count I = n}, f I.1 := (tsum_fintype _).symm
    _ = ∑' p : Σ n, {I : w.Placement // w.count I = n}, f p.2.1 :=
        (tsum_sigma' (f := fun p : Σ n, {I : w.Placement // w.count I = n} => f p.2.1)).symm
    _ = ∑' I, f I := (Equiv.sigmaFiberEquiv w.count).tsum_eq f

/-- **The separable form of the trial operator**, for every block API that satisfies
`RegionBlockSpec`. -/
theorem opForm {api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn)
      (BlockOut w.D.S w.core Jn) (BlockProd w.D.S w.core Jn)}
    (spec : RegionBlockSpec w.D.S w.core Jn (measurableSet_spinRegion w.measurableSet_core) api) :
    w.OpFormStatement Jn hJ api := by
  intro x hx
  rw [← overlapTrace_unit x w.op, w.overlapTrace_op (fun _ : Unit => x)]
  refine (w.sum_count (fun I => ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
    (w.banks (placementChart I) d.hu d.ub).ketTrace w.D.gate w.D.gate_le
      (overlapForm fun _ : Unit => x))).symm.trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [show (∫⁻ t, ENNReal.ofReal (‖inner ℂ (api.tens n (w.trialIn Jn hJ n t)
      (w.trialOut Jn hJ n t)) (api.R n x)‖ ^ 2) ∂w.trialMeasure n) = _
    from w.lintegral_trialMeasure n (fun I level j y => ENNReal.ofReal (‖inner ℂ
      (api.tens n (w.inVec Jn hJ I.1 I.2 j y) (w.outVec Jn hJ I.1 I.2 level j y))
      (api.R n x)‖ ^ 2))]
  refine tsum_congr fun I => ?_
  unfold GibbsIntegratedWindowTrial.ketTrace
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun level => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp_rw [overlapForm_unit]
  exact w.lintegral_ket_eq Jn hJ spec I.1 I.2 level j hx

/-! ### The remaining fields and the separable trial -/

/-- The inside vectors are unit vectors. -/
theorem norm_trialIn (n : Fin (w.D.N + 1)) (t : w.TrialPoint n) : ‖w.trialIn Jn hJ n t‖ = 1 := by
  have hp : 0 < w.outcomeWeight t.1.1.1 t.1.2.2 t.2.1 := t.2.2
  have h2 : ‖w.trialIn Jn hJ n t‖ ^ 2 = 1 := by
    rw [show ‖w.trialIn Jn hJ n t‖ = ‖cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)
        (w.relabelIn Jn hJ t.1.1.1 t.1.1.2) (w.insideKet t.1.1.1 t.1.2.2 t.2.1)‖ from rfl,
      norm_cutPull_sq, w.insideKet_eq]
    have hcut : (∫ z in Set.univ.pi fun _ : Fin (innerCount t.1.1.1.val - 2 + 2) =>
          spinRegion w.core, ‖w.insideWave t.1.1.1 t.1.2.2 t.2.1 z‖ ^ 2
          ∂fermionConfigMeasure w.D.S (innerCount t.1.1.1.val - 2 + 2)) =
        ∫ z, ‖w.insideWave t.1.1.1 t.1.2.2 t.2.1 z‖ ^ 2
          ∂fermionConfigMeasure w.D.S (innerCount t.1.1.1.val - 2 + 2) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [w.insideWave_support _ _ _ hp z hz]; simp)
    refine Eq.trans (integral_congr_ae (ae_restrict_of_ae ?_))
      (hcut.trans (w.insideWave_mass t.1.1.1 t.1.2.2 t.2.1 hp))
    filter_upwards [(w.insideWave_memLp t.1.1.1 t.1.2.2 t.2.1).coeFn_toLp] with z hz
    rw [hz]
  rw [← Real.sqrt_sq (norm_nonneg (w.trialIn Jn hJ n t)), h2, Real.sqrt_one]

theorem aestronglyMeasurable_inVec {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    AEStronglyMeasurable (w.inVec Jn hJ I h j)
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) := by
  have hc := ((asymL2 (Ins (Jn n)) ((spaceSpinMeasure w.D.S).restrict
      (spinRegion w.core))).orthogonalProjectionOnto.continuous.comp
    (cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)
      (w.relabelIn Jn hJ I h)).continuous).comp_aestronglyMeasurable
    (w.aestronglyMeasurable_insideKet I j)
  refine hc.congr (ae_of_all _ fun y => ?_)
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (w.inVec Jn hJ I h j y)

theorem aestronglyMeasurable_outVec {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (level : ℕ) (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    AEStronglyMeasurable (w.outVec Jn hJ I h level j)
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) := by
  have hs : AEStronglyMeasurable (fun y =>
      (Real.sqrt (canonicalGibbs w.D.B.levels level * w.outcomeWeight I j y) : ℂ))
      (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
      (((w.outcomeWeight_spec I).1 j).const_mul _))).aestronglyMeasurable
  exact hs.smul ((asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict
    (spinRegion w.core)ᶜ)).orthogonalProjectionOnto.continuous.comp_aestronglyMeasurable
    (w.aestronglyMeasurable_colVec Jn hJ I h level))

/-- The inside vectors are a measurable family. -/
theorem aestronglyMeasurable_trialIn (n : Fin (w.D.N + 1)) :
    AEStronglyMeasurable (w.trialIn Jn hJ n) (w.trialMeasure n) :=
  aestronglyMeasurable_sigmaSum_subtype _ _ (fun i => w.measurableSet_activeLists i.1.1 i.2.2)
    (fun i y => w.inVec Jn hJ i.1.1 i.1.2 i.2.2 y) (fun _ _ => rfl)
    (fun i => (w.aestronglyMeasurable_inVec Jn hJ i.1.1 i.1.2 i.2.2).restrict)

/-- The exterior vectors are a measurable family. -/
theorem aestronglyMeasurable_trialOut (n : Fin (w.D.N + 1)) :
    AEStronglyMeasurable (w.trialOut Jn hJ n) (w.trialMeasure n) :=
  aestronglyMeasurable_sigmaSum_subtype _ _ (fun i => w.measurableSet_activeLists i.1.1 i.2.2)
    (fun i y => w.outVec Jn hJ i.1.1 i.1.2 i.2.1 i.2.2 y) (fun _ _ => rfl)
    (fun i => (w.aestronglyMeasurable_outVec Jn hJ i.1.1 i.1.2 i.2.1 i.2.2).restrict)

theorem norm_outVec_sq_le {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n)
    (level : ℕ) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    ‖w.outVec Jn hJ I h level j y‖ ^ 2 ≤ w.outcomeWeight I j y *
      (canonicalGibbs w.D.B.levels level * ‖w.columnKet I level y‖ ^ 2) := by
  obtain ⟨_, range, _⟩ := w.outcomeWeight_spec I
  have hc := (canonicalGibbs_pos w.D.B.levels level).le
  have h1 : ‖(asymL2 (Out (Jn n)) ((spaceSpinMeasure w.D.S).restrict
      (spinRegion w.core)ᶜ)).orthogonalProjectionOnto (w.colVec Jn hJ I h level y)‖ ≤
      ‖w.columnKet I level y‖ :=
    (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans (norm_cutPull_le _ _ _ _)
  unfold outVec
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (mul_nonneg hc (range j y).1), mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h1 2) hc) (range j y).1

/-- The squared norms of the exterior vectors are integrable. -/
theorem integrable_trialOut_sq (n : Fin (w.D.N + 1)) :
    Integrable (fun t => ‖w.trialOut Jn hJ n t‖ ^ 2) (w.trialMeasure n) := by
  refine ⟨((w.aestronglyMeasurable_trialOut Jn hJ n).norm.aemeasurable.pow_const
    2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => sq_nonneg _),
    show (∫⁻ t, ENNReal.ofReal (‖w.trialOut Jn hJ n t‖ ^ 2) ∂w.trialMeasure n) = _ from
      w.lintegral_trialMeasure n (fun I level j y =>
        ENNReal.ofReal (‖w.outVec Jn hJ I.1 I.2 level j y‖ ^ 2))]
  have hI (I : {I : w.Placement // w.count I = n}) : (∑' level, ∑' j,
      ∫⁻ y in w.activeLists I.1 j, ENNReal.ofReal (‖w.outVec Jn hJ I.1 I.2 level j y‖ ^ 2)
        ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2)) ≤ 1 := by
    obtain ⟨_, range, _⟩ := w.outcomeWeight_spec I.1
    have hlevel (level : ℕ) : (∑' j, ∫⁻ y in w.activeLists I.1 j,
        ENNReal.ofReal (‖w.outVec Jn hJ I.1 I.2 level j y‖ ^ 2)
          ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2)) ≤
        ENNReal.ofReal (canonicalGibbs w.D.B.levels level) := by
      have hc := (canonicalGibbs_pos w.D.B.levels level).le
      have haem : AEMeasurable (fun y => ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
          ENNReal.ofReal (‖w.columnKet I.1 level y‖ ^ 2))
          (fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2)) :=
        (((aestronglyMeasurable_columnKet w.D.S w.measurableSet_core (placementChart I.1)
          (w.gatedKet level)).norm.aemeasurable.pow_const 2).ennreal_ofReal).const_mul _
      have hv : ENNReal.ofReal (‖w.gatedKet level‖ ^ 2) ≤ 1 :=
        ENNReal.ofReal_le_one.mpr (pow_le_one₀ (norm_nonneg _)
          (w.D.B.radialGatedKet_norm_le _ _ w.D.gate_le level))
      calc (∑' j, ∫⁻ y in w.activeLists I.1 j,
            ENNReal.ofReal (‖w.outVec Jn hJ I.1 I.2 level j y‖ ^ 2)
              ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2))
          ≤ ∑' j, ∫⁻ y in w.activeLists I.1 j, ENNReal.ofReal (w.outcomeWeight I.1 j y) *
              (ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
                ENNReal.ofReal (‖w.columnKet I.1 level y‖ ^ 2))
              ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2) := by
            refine tsum_le_tsum fun j => lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul (range j y).1]
            exact ENNReal.ofReal_le_ofReal (w.norm_outVec_sq_le Jn hJ I.1 I.2 level j y)
        _ = ∫⁻ y in w.insideLists I.1, ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
              ENNReal.ofReal (‖w.columnKet I.1 level y‖ ^ 2)
              ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2) :=
            w.tsum_lintegral_active I.1 _ haem
        _ ≤ ∫⁻ y, ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
              ENNReal.ofReal (‖w.columnKet I.1 level y‖ ^ 2)
              ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2) :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (canonicalGibbs w.D.B.levels level) *
              ∫⁻ y, ENNReal.ofReal (‖w.columnKet I.1 level y‖ ^ 2)
                ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (canonicalGibbs w.D.B.levels level) * 1 :=
            mul_le_mul_right ((lintegral_columnKet_le w.D.S w.measurableSet_core
              (placementChart I.1) (w.gatedKet level)).trans hv) _
        _ = ENNReal.ofReal (canonicalGibbs w.D.B.levels level) := mul_one _
    calc (∑' level, ∑' j, ∫⁻ y in w.activeLists I.1 j,
          ENNReal.ofReal (‖w.outVec Jn hJ I.1 I.2 level j y‖ ^ 2)
            ∂fermionConfigMeasure w.D.S (innerCount I.1.val - 2 + 2))
        ≤ ∑' level, ENNReal.ofReal (canonicalGibbs w.D.B.levels level) := tsum_le_tsum hlevel
      _ = 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (canonicalGibbs_pos w.D.B.levels m).le)
            (canonicalGibbs_summable w.D.B.levels), canonicalGibbs_sum_one, ENNReal.ofReal_one]
  have := Fintype.ofFinite {I : w.Placement // w.count I = n}
  rw [tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun I _ => (hI I).trans_lt ENNReal.one_lt_top

/-- **The calibrated window as a separable trial**, in the block coordinates of any block
API that satisfies `RegionBlockSpec`: the data of `SharedCountCalibratedSeparableTrial` with `op_form`
and `T_marginal`. -/
def separableTrial {api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn)
      (BlockOut w.D.S w.core Jn) (BlockProd w.D.S w.core Jn)}
    (spec : RegionBlockSpec w.D.S w.core Jn (measurableSet_spinRegion w.measurableSet_core) api) :
    SeparableTrial (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn) api w.op w.D.T w.D.p w.TrialPoint where
  τ := w.trialMeasure
  a := w.trialIn Jn hJ
  b := w.trialOut Jn hJ
  a_norm := w.norm_trialIn Jn hJ
  a_meas := w.aestronglyMeasurable_trialIn Jn hJ
  b_meas := w.aestronglyMeasurable_trialOut Jn hJ
  b_sq := w.integrable_trialOut_sq Jn hJ
  op_form := w.opForm Jn hJ spec
  T_marginal := w.tMarginal Jn hJ spec

end CalibratedWindow

end ThermalCrystals.PhysicalBoundary
