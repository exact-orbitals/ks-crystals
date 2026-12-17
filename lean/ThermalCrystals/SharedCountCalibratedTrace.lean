import ThermalCrystals.SharedCountCalibratedReadout
import ThermalCrystals.SharedTraceForm

/-!
# The trace identity for the calibrated trial

The calibrated trial operator is a finite placement sum of Gibbs-level sums
of outcome sums of ensemble operators `∫ |w⟩⟨w| dz` over the concrete
prepared kets `w`. For every nonnegative overlap form `Q`
(`TraceForm.overlapForm`) the eigen-weighted form of the trial equals the
ket-weighted form:

`Σ_i p q_i Q(e_i) = Σ_I m_I⁻¹ Σ_n c_n Σ_j ∫ Q(w_{I,n,j}(z)) dz`

(`CalibratedWindow.trace_identity`, in `[0, ∞]`). The kinetic form, the H²
weight and the positive and negative parts of the Coulomb multiplication
form are overlap forms, so the three trial statements of the readout reduce
to statements about the prepared kets.
-/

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

/-- The prepared ket of a chart trial at a Gibbs level, an outcome and an old
inside list: exactly the ket whose ensemble enters `GibbsIntegratedWindowTrial.operator`. -/
def GibbsIntegratedWindowTrial.ket (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (g : GateKinetic.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1) (level : ℕ) (j : WindowOutcome (n+2))
    (z : SectorConfig (n+2)) : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) :=
  preparedKet (Λ.supercell l hl) (weightedWindowExtension (Λ.supercell l hl) e
    (greenProjection (Λ.supercell l hl) '' O) (B.radialGatedKet g g.continuous.measurable hg level)
    (Classical.choose h j) (fun x => maskRows j.2 (fun i => Classical.choose (Classical.choose_spec h) j.1 i x)) z)

/-- The ket-weighted form of a chart trial: `Σ_n c_n Σ_j ∫ Q(w_{n,j}(z)) dz`. -/
def GibbsIntegratedWindowTrial.ketTrace (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (g : GateKinetic.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1)
    (Q : SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' level, ENNReal.ofReal (canonicalGibbs B.levels level) *
    ∑' j, ∫⁻ z, Q (h.ket g hg level j z) ∂fermionConfigMeasure (Λ.supercell l hl) (n+2)

/-- The rows of every outcome of positive probability are orthonormal and
vanish off the gate (as in `GibbsIntegratedWindowTrial.exterior`). -/
theorem GibbsIntegratedWindowTrial.row_controls (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBlob u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O) :
    let S := Λ.supercell l hl
    let p := Classical.choose h
    let F := Classical.choose (Classical.choose_spec h)
    let f := fun (j : WindowOutcome (n+2)) b => maskRows j.2 (fun i => F j.1 i b)
    ∀ j b, 0 < p j b →
      (∀ i i', (∫ θ, f j b i θ*f j b i' θ ∂cellMeasure S)=if i=i' then 1 else 0) ∧
      ∀ i θ, θ ∉ greenProjection S '' O → f j b i θ=0 := by
  classical
  intro S p F f
  obtain ⟨mp,mF,range,prob,law,_⟩ := Classical.choose_spec (Classical.choose_spec h)
  let alloc := fun z => blobModeCount (max 1 (64*U^2)) (fun i => (a z i)^(-(6/5):ℝ))
  intro j b hp
  have inside : b∈E := by
    by_contra no
    have ub := (prob b).summable.le_tsum j (fun i _ => (range i b).1)
    rw [(prob b).tsum_eq,indicator_of_notMem no] at ub
    exact (not_le_of_gt hp) ub
  let z : E := ⟨b,inside⟩
  obtain ⟨_,P,eqn,_,orth,_⟩ := (law z).1
  have act : ∑ I, p ⟨alloc z,I⟩ b=1 := by
    calc
      _ = ∑ I, P.prob I := Finset.sum_congr rfl fun I _ => (eqn I).symm
      _ = 1 := by simpa [CanonicalOccupations.moment] using P.mass
  have one : HasSum (fun i => p i b) 1 := by simpa only [indicator_of_mem inside] using prob b
  obtain ⟨t,I⟩ := j
  have eq := BlobBudget.positive_allocation (alloc z) (fun i => p i b) (fun i => (range i b).1) one act ⟨t,I⟩ hp
  change t=alloc z at eq
  subst t
  have positive : 0<P.prob I := by rwa [eqn]
  obtain ⟨card,oi⟩ := orth I positive
  let enum := (Fintype.equivFinOfCardEq (show Fintype.card (↥I)=n+2 from (Fintype.card_coe I).trans card)).symm
  have read (i) : f ⟨alloc z,I⟩ b i=F (alloc z) (enum i).val b := by
    simp only [f,maskRows,dif_pos card]; rfl
  refine ⟨?_,?_⟩
  · intro i i'
    simp_rw [read]
    simpa using oi (enum i) (enum i')
  · intro i θ out
    rw [read]
    exact (law z).1.outside_physical_gate hu (a z) (apos z) (fit z) (y z) O (support z) hp (enum i).property out

/-- The ket data of one Gibbs level: each outcome ensemble is measurable with
integrable squared norm and is positive, and the outcome sum converges in norm
to a positive operator. -/
theorem GibbsIntegratedWindowTrial.ket_data (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBlob u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O)) (hE : MeasurableSet E)
    (g : GateKinetic.Rep (M.q*l^3)) (hg : ∀ x, |g x|≤1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x) (level : ℕ) :
    let μ := fermionConfigMeasure (Λ.supercell l hl) (n+2)
    (∀ j, AEStronglyMeasurable (h.ket g hg level j) μ ∧
      Integrable (fun z => ‖h.ket g hg level j z‖^2) μ ∧
      (ensembleOperator μ (h.ket g hg level j)).IsPositive) ∧
    HasSum (fun j => ensembleOperator μ (h.ket g hg level j))
      (∑' j, ensembleOperator μ (h.ket g hg level j)) ∧
    (∑' j, ensembleOperator μ (h.ket g hg level j)).IsPositive := by
  classical
  intro μ
  let S := Λ.supercell l hl
  obtain ⟨mp,mF,range,prob,_,_⟩ := Classical.choose_spec (Classical.choose_spec h)
  have ctl := h.row_controls hu apos fit support
  let F := Classical.choose (Classical.choose_spec h)
  let f := fun (j : WindowOutcome (n+2)) z => maskRows j.2 (fun i => F j.1 i z)
  have mf (j : WindowOutcome (n+2)) (i : Fin (n+2)) :
      Measurable (fun z : SectorConfig (n+2) × Cell => f j z.1 i z.2) := by
    by_cases card : j.2.card=n+2
    · let enum := (Fintype.equivFinOfCardEq (show Fintype.card (↥j.2)=n+2 from (Fintype.card_coe _).trans card)).symm
      have eqn (z) : f j z i=F j.1 (enum i).val z := by simp only [f,maskRows,dif_pos card]; rfl
      simp_rw [eqn]
      exact mF j.1 (enum i).val
    · simpa only [f,maskRows,dif_neg card,ContinuousMap.zero_apply] using (measurable_const (a:=(0:ℝ)))
  have hV := B.trace.isPreparationSector S
  have hv := B.radialGatedKet_member g g.continuous.measurable hg symm level
  have sum := window_event_operator_in S e _ hO hV _ hv E hE _ mp range prob f mf
    (fun j b hb => (ctl j b hb).1) (fun j b hb => (ctl j b hb).2)
  refine ⟨fun j => ?_, sum.1, sum.2.1⟩
  obtain ⟨hm, hi, _⟩ := weightedWindowKet_data_in S e _ hO hV _ hv _ (mp j) (range j) (f j) (mf j)
    (fun b hb => (ctl j b hb).1) (fun b hb => (ctl j b hb).2)
  exact ⟨hm, hi, (weightedWindow_outcome_operator_in S e _ hO hV _ hv _ (mp j) (range j) (f j) (mf j)
    (fun b hb => (ctl j b hb).1) (fun b hb => (ctl j b hb).2)).1⟩

/-- **Trace identity for one chart trial.** The form trace of the chart
operator is its ket-weighted form. -/
theorem GibbsIntegratedWindowTrial.overlapTrace_operator (h : GibbsIntegratedWindowTrial B G e O E u U a y C)
    (hu : UnitBlob u) (apos : ∀ z i, 0<a z i) (fit : ∀ z i, a z i≤greenInjectivityRadius (Λ.supercell l hl))
    (support : ∀ z i, tsupport (blobRoot u (a z i) (y z i)) ⊆ O)
    (hO : MeasurableSet (greenProjection (Λ.supercell l hl) '' O)) (hE : MeasurableSet E)
    (g : GateKinetic.Rep (M.q*l^3)) (D : GateKinetic.Derivatives (Λ.supercell l hl) g) (hg : ∀ x, |g x|≤1)
    (symm : ∀ x (σ : Equiv.Perm (Fin (M.q*l^3))), g (x ∘ σ)=g x) (hp : (B.radialGateLaw g) univ ≠ 0)
    {κ : Type*} [Countable κ] (φ : κ → SpaceSpinL2 (Λ.supercell l hl) (M.q*l^3)) :
    overlapTrace φ (h.operator g hg) = h.ketTrace g hg (overlapForm φ) := by
  obtain ⟨_,_,_,_,_,ops⟩ := Classical.choose_spec (Classical.choose_spec h)
  obtain ⟨_, _, hA, _, _⟩ := ops g D hg symm hp
  have data := h.ket_data hu apos fit support hO hE g hg symm
  let μ := fermionConfigMeasure (Λ.supercell l hl) (n+2)
  let R := fun level => ∑' j, ensembleOperator μ (h.ket g hg level j)
  have hA' : HasSum (fun level => (canonicalGibbs B.levels level : ℂ) • R level) (h.operator g hg) := hA
  have pos level : ((canonicalGibbs B.levels level : ℂ) • R level).IsPositive :=
    (data level).2.2.smul_of_nonneg (by exact_mod_cast (canonicalGibbs_pos _ level).le)
  rw [overlapTrace_hasSum φ _ hA' pos]
  unfold GibbsIntegratedWindowTrial.ketTrace
  refine tsum_congr fun level => ?_
  rw [overlapTrace_smul φ _ (canonicalGibbs_pos _ level).le,
    overlapTrace_hasSum φ _ (data level).2.1 (fun j => ((data level).1 j).2.2)]
  congr 1
  refine tsum_congr fun j => ?_
  exact overlapTrace_ensemble φ μ _ ((data level).1 j).1 ((data level).1 j).2.1

end Chart
end ThermalCrystals.BlobBudget

namespace ThermalCrystals.PhysicalBoundary
open BlobBudget RadialCountGate TraceForm

/-! ### Measurability of the Coulomb energy (as in `SharedTaggedHessianRelocSplit`) -/

private theorem trace_tag_shift (S' : Lattice) (c : Cell) :
    QuasiMeasurePreserving (fun x : Cell × Fin 2 => x.1 - c) (spaceSpinMeasure S') μcell := by
  have h : MeasurePreserving (fun p : Cell => p + -c) μcell μcell := by
    unfold μcell
    exact measurePreserving_add_right _ _
  have hp : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S') (cellMeasure S') :=
    Measure.quasiMeasurePreserving_fst
  have p : QuasiMeasurePreserving Prod.fst (spaceSpinMeasure S') μcell :=
    ⟨measurable_fst.aemeasurable, hp.absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  simpa only [sub_eq_add_neg, Function.comp_def] using h.quasiMeasurePreserving.comp p

private theorem trace_tag_difference (S' : Lattice) {n : ℕ} (i j : Fin n) (hne : j ≠ i) :
    QuasiMeasurePreserving (fun x : Fin n → Cell × Fin 2 => (x i).1 - (x j).1)
      (fermionConfigMeasure S' n) μcell := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hne
    let f := fun t : (Cell × Fin 2) × (Fin n → Cell × Fin 2) => t.1.1 - (t.2 k).1
    have hf : QuasiMeasurePreserving f ((spaceSpinMeasure S').prod (fermionConfigMeasure S' n)) μcell :=
      QuasiMeasurePreserving.prod_of_left (by fun_prop) (ae_of_all _ fun y => trace_tag_shift S' (y k).1)
    exact hf.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => spaceSpinMeasure S') i).quasiMeasurePreserving

/-- The Coulomb energy of any a.e.-measurable kernel is a.e.-measurable on
configuration space. -/
theorem coulomb_aesm_of {Λ : Lattice} (M : NeutralMotif Λ) (l : ℕ) (hl : 1 ≤ l) {G : Cell → ℝ}
    (hG : AEStronglyMeasurable G μcell) :
    AEStronglyMeasurable (coulomb M l hl G) (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
  classical
  let _ := M.fintypeSite
  have e : coulomb M l hl G = fun x => (∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1)) -
      ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
        M.charge b * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))) := by
    funext x; rfl
  rw [e]
  have h1 : AEStronglyMeasurable (fun x : SectorConfig (M.q*l^3) => ∑ i, ∑ j ∈ Finset.Iio i, G ((x i).1 - (x j).1))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
    exact hG.comp_quasiMeasurePreserving (trace_tag_difference _ i j (Finset.mem_Iio.mp hj).ne)
  have h2 : AEStronglyMeasurable (fun x : SectorConfig (M.q*l^3) => ∑ i, ∑ j : Fin 3 → Fin l, ∑ b : M.Site,
        M.charge b * G ((x i).1 - toCell (toCoord (Λ.supercell l hl) (M.nuclearPosition l j b))))
      (fermionConfigMeasure (Λ.supercell l hl) (M.q*l^3)) := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_
    refine Finset.aestronglyMeasurable_fun_sum _ fun b _ => ?_
    exact aestronglyMeasurable_const.mul (hG.comp_quasiMeasurePreserving ((trace_tag_shift _ _).comp
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (M.q*l^3) => spaceSpinMeasure (Λ.supercell l hl)) i)))
  exact h1.sub h2

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ} (w : CalibratedWindow d M β)

/-- **The ket-weighted form of the calibrated trial**:
`Σ_I m_I⁻¹ Σ_n c_n Σ_j ∫ Q(w_{I,n,j}(z)) dz` over the crowded placements `I`,
the Gibbs levels `n`, the outcomes `j` and the old inside lists `z`, with the
concrete prepared kets `w` of the chart banks. -/
def ketTrace (Q : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' I : CrowdedPlacement (M.q*w.D.l^3) 2, ENNReal.ofReal (windowMultiplicity (placementChart I))⁻¹ *
    (w.banks (placementChart I) d.hu d.ub).ketTrace w.D.gate w.D.gate_le Q

/-- The form trace of the calibrated trial operator is its ket-weighted form. -/
theorem overlapTrace_op {κ : Type*} [Countable κ] (φ : κ → SpaceSpinL2 w.D.S w.D.N) :
    overlapTrace φ w.op = w.ketTrace (overlapForm φ) := by
  have lh : 0 < w.D.ℓ := (physical_collar_width w.D.hr (mul_pos w.D.hA (by linarith [w.D.hK]))).1
  have chart (I : CrowdedPlacement (M.q*w.D.l^3) 2) :
      overlapTrace φ ((w.banks (placementChart I) d.hu d.ub).operator w.D.gate w.D.gate_le) =
        (w.banks (placementChart I) d.hu d.ub).ketTrace w.D.gate w.D.gate_le (overlapForm φ) := by
    let n := innerCount I.val - 2
    let S := w.D.S
    let E := directInsideLists S w.L w.D.z w.D.t W w.D.r w.D.ℓ (n+2)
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
    have me := measurableSet_directInsideLists S w.L w.mL w.D.z w.D.t W w.D.r w.D.ℓ (n+2)
    exact (w.banks (placementChart I) d.hu d.ub).overlapTrace_operator d.hu pos small supp mo me
      w.D.gate w.J w.D.gate_le w.sym w.hp φ
  have pos (I : CrowdedPlacement (M.q*w.D.l^3) 2) :
      ((((windowMultiplicity (placementChart I))⁻¹ : ℝ) : ℂ) •
        (w.banks (placementChart I) d.hu d.ub).operator w.D.gate w.D.gate_le).IsPositive :=
    ((w.banks (placementChart I) d.hu d.ub).operator_trace w.D.gate w.J w.D.gate_le w.sym w.hp).positive.smul_of_nonneg
      (by exact_mod_cast (inv_nonneg.mpr (windowMultiplicity_pos (placementChart I)).le))
  unfold op
  rw [overlapTrace_hasSum φ _ (Summable.of_finite).hasSum pos]
  unfold ketTrace
  refine tsum_congr fun I => ?_
  rw [overlapTrace_smul φ _ (inv_nonneg.mpr (windowMultiplicity_pos (placementChart I)).le), chart I]

/-- **The trace identity of the calibrated trial.** For every nonnegative
overlap form `Q`, the eigen-weighted form of the trial equals its
ket-weighted form: `Σ_i p q_i Q(e_i) = Σ_I m_I⁻¹ Σ_n c_n Σ_j ∫ Q(w)`, in `[0, ∞]`. -/
theorem trace_identity {κ : Type*} [Countable κ] (φ : κ → SpaceSpinL2 w.D.S w.D.N) :
    ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) * overlapForm φ (w.trial.e i) =
      w.ketTrace (overlapForm φ) := by
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  have eig := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.spectrum_exists))).2.2.1
  rw [← w.overlapTrace_op φ]
  refine (overlapTrace_eigen φ w.op w.trace.positive w.trial.e (fun i => w.D.p * w.trial.q i)
    (fun i => mul_nonneg ?_ (w.trial.range i).1) (fun i => ?_)).symm
  · rw [← pe]; exact ENNReal.toReal_nonneg
  · rw [← pe]; exact eig i

/-- The trace identity for any form that is an overlap form. -/
theorem trace_identity_of {κ : Type*} [Countable κ] (Q : SpaceSpinL2 w.D.S w.D.N → ℝ≥0∞)
    (φ : κ → SpaceSpinL2 w.D.S w.D.N) (hQ : ∀ u, Q u = overlapForm φ u) :
    ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) * Q (w.trial.e i) = w.ketTrace Q := by
  have e : Q = overlapForm φ := funext hQ
  subst e
  exact w.trace_identity φ

/-- **The trace identity for a nonnegative multiplication form** `∫ W |u|²`. -/
theorem trace_identity_mult (W' : SectorConfig w.D.N → ℝ)
    (hW : AEStronglyMeasurable W' (fermionConfigMeasure w.D.S w.D.N)) (nn : ∀ x, 0 ≤ W' x) :
    ∑' i, ENNReal.ofReal (w.D.p * w.trial.q i) *
        (∫⁻ x, ENNReal.ofReal (W' x * ‖w.trial.e i x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) =
      w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (W' x * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N) := by
  obtain ⟨φ, hφ⟩ := mult_overlap_ae (X := SectorConfig w.D.N) (μ := fermionConfigMeasure w.D.S w.D.N)
    (fun a : SectorSpin w.D.N × SectorFreq w.D.N => sectorMode w.D.S a.1 a.2)
    (sector_parseval_norm w.D.S) W' hW nn
  exact w.trace_identity_of
    (fun f : SpaceSpinL2 w.D.S w.D.N => ∫⁻ x, ENNReal.ofReal (W' x * ‖f x‖^2) ∂fermionConfigMeasure w.D.S w.D.N)
    φ hφ

theorem p_pos : 0 < w.D.p := by
  have pe : ((w.D.B.radialGateLaw w.D.gate) univ).toReal = w.D.p :=
    w.D.B.gateMass_eq _ w.D.gate.continuous.measurable
  exact pe ▸ w.mass_pos

theorem coulomb_aesm :
    AEStronglyMeasurable (coulomb M w.D.l w.D.hl w.D.B.green) (fermionConfigMeasure w.D.S w.D.N) :=
  coulomb_aesm_of M w.D.l w.D.hl w.D.B.green_eq.1.aestronglyMeasurable

end CalibratedWindow

/-! ### The three trial statements from statements about the prepared kets -/

section Kets
variable {Λ : Lattice} {W : ℝ} (d : CalibratedData W) (M : NeutralMotif Λ) (β : ℝ)

/-- **Kinetic readout of the prepared kets (open).** At every calibrated
window, the ket-weighted kinetic energy `Σ_I m_I⁻¹ Σ_n c_n Σ_j ∫ T(w)` of the
concrete prepared kets is finite and at most the old gated kinetic energy
minus its part inside the collar sphere plus the blob kinetic envelope. -/
def CalibratedKetKinetic : Prop :=
  ∀ w : CalibratedWindow d M β,
    w.ketTrace (sectorKinENN w.D.S) ≠ ⊤ ∧
    (w.ketTrace (sectorKinENN w.D.S)).toReal ≤
      (∑' n, canonicalGibbs w.D.B.levels n * w.D.kinForm (w.D.level n)) -
        w.D.insideKinetic + w.trial.blobKinetic

/-- **Coulomb readout of the prepared kets (open).** At every calibrated
window, the gated classical Coulomb change is integrable, the ket-weighted
positive and negative parts of the Ewald energy `∫ V |w|²` of the concrete
prepared kets are finite, and their difference is at most the old gated
Coulomb energy plus the integrated classical change plus `CE(A,r) K^{3/2} p`. -/
def CalibratedKetCoulomb (CE : ℝ → ℝ → ℝ) : Prop :=
  ∀ w : CalibratedWindow d M β,
    Integrable w.trial.coulomb w.D.ν ∧
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ ∧
    w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N) ≠ ⊤ ∧
    (w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N)).toReal -
    (w.ketTrace (fun f => ∫⁻ x, ENNReal.ofReal (max (-coulomb M w.D.l w.D.hl w.D.B.green x) 0 * ‖f x‖^2)
      ∂fermionConfigMeasure w.D.S w.D.N)).toReal ≤
      (∑' n, canonicalGibbs w.D.B.levels n * w.D.coulForm (w.D.level n)) +
        (∫ x, w.trial.coulomb x ∂w.D.ν) + CE w.D.A w.D.r * w.D.K^(3/2:ℝ) * w.D.p

variable {d M β}

/-- **`CalibratedTrialKinetic` from the kinetic readout of the kets.** -/
theorem calibrated_trial_kinetic_of_kets (h : CalibratedKetKinetic d M β) : CalibratedTrialKinetic d M β := by
  intro w
  obtain ⟨fin, le⟩ := h w
  have nq : ∀ i, 0 ≤ w.trial.q i := fun i => (w.trial.range i).1
  have id := w.trace_identity_of _ _ (sectorKinENN_overlap w.D.S)
  rw [← id] at fin le
  obtain ⟨occ, sm, eq⟩ := weighted_readout w.p_pos _ nq _ fin
  have term (i) : w.trial.q i * w.D.kinForm (w.trial.e i) =
      w.trial.q i * (sectorKinENN w.D.S (w.trial.e i)).toReal := by
    rcases (nq i).eq_or_lt with h0 | hi
    · simp [← h0]
    · rw [CountWindow.kinForm, sectorKin_re_eq _ _ (occ i hi)]
  simp_rw [term]
  exact ⟨sm, eq ▸ le⟩

/-- **`CalibratedTrialCoulomb` from the Coulomb readout of the kets.** -/
theorem calibrated_trial_coulomb_of_kets {CE : ℝ → ℝ → ℝ} (h : CalibratedKetCoulomb d M β CE) :
    CalibratedTrialCoulomb d M β CE := by
  intro w
  obtain ⟨int, fp, fn, le⟩ := h w
  set V := coulomb M w.D.l w.D.hl w.D.B.green
  have hV := w.coulomb_aesm
  have nq : ∀ i, 0 ≤ w.trial.q i := fun i => (w.trial.range i).1
  have idp := w.trace_identity_mult (fun x => max (V x) 0) (hV.sup aestronglyMeasurable_const)
    (fun x => le_max_right _ _)
  have idn := w.trace_identity_mult (fun x => max (-V x) 0) (hV.neg.sup aestronglyMeasurable_const)
    (fun x => le_max_right _ _)
  rw [← idp] at fp le
  rw [← idn] at fn le
  obtain ⟨occp, smp, eqp⟩ := weighted_readout w.p_pos _ nq _ fp
  obtain ⟨occn, smn, eqn⟩ := weighted_readout w.p_pos _ nq _ fn
  have term (i) : w.trial.q i * w.D.coulForm (w.trial.e i) =
      w.trial.q i * (∫⁻ x, ENNReal.ofReal (max (V x) 0 * ‖w.trial.e i x‖^2)
        ∂fermionConfigMeasure w.D.S w.D.N).toReal -
      w.trial.q i * (∫⁻ x, ENNReal.ofReal (max (-V x) 0 * ‖w.trial.e i x‖^2)
        ∂fermionConfigMeasure w.D.S w.D.N).toReal := by
    rcases (nq i).eq_or_lt with h0 | hi
    · simp [← h0]
    · rw [CountWindow.coulForm, (integral_mul_of_parts V hV (w.trial.e i) (occp i hi) (occn i hi)).2, mul_sub]
  simp_rw [term]
  refine ⟨int, smp.sub smn, ?_⟩
  rw [smp.tsum_sub smn, mul_sub, eqp, eqn]
  exact le

end Kets

end ThermalCrystals.PhysicalBoundary
