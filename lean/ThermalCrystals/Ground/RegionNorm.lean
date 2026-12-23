module

public import ThermalCrystals.Ground.JetEnergyStep

/-! # Square norms on a region

`SquareBound Q B f` says that the square norm of `f` over the region `Q` is at most `B`. A cutoff
passes between these bounds and the norms of localized columns.
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

variable {n : ℕ} {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {U Q Q' : Set (Euclid n)} {f g : Euclid n → H} {B B' : ℝ}

/-- `f` is square integrable over `Q`, with norm at most `B`. -/
def SquareBound (Q : Set (Euclid n)) (B : ℝ) (f : Euclid n → H) : Prop :=
  0 ≤ B ∧ eLpNorm f 2 (volume.restrict Q) ≤ ENNReal.ofReal B

namespace SquareBound

theorem mono (h : SquareBound Q B f) (sub : Q' ⊆ Q) (le : B ≤ B') : SquareBound Q' B' f :=
  ⟨h.1.trans le, (eLpNorm_mono_measure f (Measure.restrict_mono sub le_rfl)).trans
    (h.2.trans (ENNReal.ofReal_le_ofReal le))⟩

/-- A pointwise bound with a constant. -/
theorem of_norm_le {f : Euclid n → V} (h : SquareBound Q B g) {c : ℝ} (hc : 0 ≤ c)
    (meas : AEStronglyMeasurable f (volume.restrict Q))
    (le : ∀ᵐ z ∂(volume.restrict Q), ‖f z‖ ≤ c * ‖g z‖) : SquareBound Q (c * B) f := by
  refine ⟨mul_nonneg hc h.1, (eLpNorm_le_mul_eLpNorm_of_ae_le_mul meas le 2).trans ?_⟩
  rw [ENNReal.ofReal_mul hc]
  exact mul_le_mul_right h.2 _

theorem aestronglyMeasurable (h : SquareBound Q B f) :
    AEStronglyMeasurable f (volume.restrict Q) :=
  aestronglyMeasurable_of_eLpNorm_ne_top (h.2.trans_lt ENNReal.ofReal_lt_top).ne

theorem memLp (h : SquareBound Q B f) : MemLp f 2 (volume.restrict Q) :=
  h.2.trans_lt ENNReal.ofReal_lt_top

theorem congr (h : SquareBound Q B f) (same : ∀ᵐ z ∂(volume.restrict Q), g z = f z) :
    SquareBound Q B g := ⟨h.1, (eLpNorm_congr_ae same).trans_le h.2⟩

theorem add (h : SquareBound Q B f) (h' : SquareBound Q B' g) :
    SquareBound Q (B + B') fun z => f z + g z := by
  refine ⟨add_nonneg h.1 h'.1, (eLpNorm_add_le (by norm_num)).trans ?_⟩
  rw [ENNReal.ofReal_add h.1 h'.1]
  exact add_le_add h.2 h'.2

/-- The image under a bounded operator of the fibre. -/
theorem fibre (h : SquareBound Q B f) (K : H →L[ℝ] V) {c : ℝ} (hc : 0 ≤ c) (hK : ‖K‖ ≤ c) :
    SquareBound Q (c * B) fun z => K (f z) :=
  h.of_norm_le hc (K.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (.of_forall fun z => K.le_of_opNorm_le hK (f z))

theorem zero : SquareBound Q 0 fun _ => (0 : H) := ⟨le_rfl, by simp⟩

theorem multisetSum {ι : Type*} (s : Multiset ι) {u : ι → Euclid n → H} {b : ι → ℝ}
    (h : ∀ p ∈ s, SquareBound Q (b p) (u p)) :
    SquareBound Q (s.map b).sum fun z => (s.map fun p => u p z).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using zero
  | cons p s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h p (Multiset.mem_cons_self p s)).add
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

/-- The norm of a localized function. -/
theorem norm_cutFunction_le (h : SquareBound Q B f) {φ : Cutoff n} (hφ : tsupport (⇑φ) ⊆ Q)
    {M : ℝ} (hM : 0 ≤ M) (le : ∀ z, |φ z| ≤ M) : ‖cutFunction φ f‖ ≤ M * B := by
  rw [cutFunction, jetColumn]
  split_ifs with mem
  · rw [Lp.norm_toLp]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM h.1) ?_
    have supp : Function.support (fun z => φ z • f z) ⊆ Q := fun z hz =>
      hφ (subset_tsupport _ (left_ne_zero_of_smul hz))
    rw [← eLpNorm_restrict_eq_of_support_subset mem.aestronglyMeasurable supp]
    refine (h.of_norm_le (f := fun z => φ z • f z) hM mem.aestronglyMeasurable.restrict
      (.of_forall fun z => ?_)).2
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le z) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg hM h.1

/-- A localized function controls the function where the cutoff is one. -/
theorem of_cutFunction (hf : LocallyL2 U f) {φ : Cutoff n} (hφ : tsupport (⇑φ) ⊆ U)
    (mQ : MeasurableSet Q) (one : ∀ z ∈ Q, φ z = 1) (le : ‖cutFunction φ f‖ ≤ B) :
    SquareBound Q B f := by
  refine ⟨(norm_nonneg _).trans le, ?_⟩
  have same : f =ᵐ[volume.restrict Q] cutFunction φ f := by
    filter_upwards [ae_restrict_mem mQ, ae_restrict_of_ae (cutFunction_ae hf hφ)] with z hz h
    rw [h, one z hz, one_smul]
  rw [eLpNorm_congr_ae same]
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (cutFunction φ f)), ← Lp.norm_def]
  exact ENNReal.ofReal_le_ofReal le

end SquareBound

theorem LocallyL2.aestronglyMeasurable (openU : IsOpen U) (h : LocallyL2 U f) :
    AEStronglyMeasurable f (volume.restrict U) :=
  (h.locallyIntegrableOn openU).aestronglyMeasurable

/-- A square integrable function on a region is locally square integrable. -/
theorem SquareBound.locallyL2 (h : SquareBound Q B f) (mQ : MeasurableSet Q) :
    LocallyL2 Q f := by
  intro φ hφ
  obtain ⟨M, hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have cut : MemLp (fun z => φ z • f z) 2 (volume.restrict Q) :=
    h.memLp.of_le_mul (c := M) (φ.continuous.aestronglyMeasurable.smul h.aestronglyMeasurable)
      (.of_forall fun z => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _))
  have supp : Function.support (fun z => φ z • f z) ⊆ Q := fun z hz =>
    hφ (subset_tsupport _ (left_ne_zero_of_smul hz))
  exact ((memLp_indicator_iff_restrict mQ.nullMeasurableSet).mpr cut).ae_eq (.of_forall fun z => by
    rw [indicator_eq_self.mpr supp])

/-- Subadditivity of localized norms. -/
theorem norm_cutFunction_add_le (hf : LocallyL2 U f) (hg : LocallyL2 U g) {φ : Cutoff n}
    (hφ : tsupport (⇑φ) ⊆ U) :
    ‖cutFunction φ (fun z => f z + g z)‖ ≤ ‖cutFunction φ f‖ + ‖cutFunction φ g‖ := by
  have eq : cutFunction φ (fun z => f z + g z) = cutFunction φ f + cutFunction φ g := by
    apply Lp.ext
    filter_upwards [cutFunction_ae (hf.add hg) hφ, cutFunction_ae hf hφ, cutFunction_ae hg hφ,
      Lp.coeFn_add (cutFunction φ f) (cutFunction φ g)] with z h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃, smul_add]
  rw [eq]
  exact norm_add_le _ _

/-- A pointwise bound with a constant, for localized norms. -/
theorem norm_cutFunction_le_mul {f : Euclid n → V} (hf : LocallyL2 U f) (hg : LocallyL2 U g)
    {φ : Cutoff n} (hφ : tsupport (⇑φ) ⊆ U) {c : ℝ}
    (le : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → ‖f z‖ ≤ c * ‖g z‖) :
    ‖cutFunction φ f‖ ≤ c * ‖cutFunction φ g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [cutFunction_ae hf hφ, cutFunction_ae hg hφ, le] with z h₁ h₂ h₃
  rw [h₁, h₂, norm_smul, norm_smul]
  by_cases hz : z ∈ tsupport (⇑φ)
  · nlinarith [h₃ (hφ hz), norm_nonneg (φ z)]
  · rw [image_eq_zero_of_notMem_tsupport hz]
    simp

/-- A measurable function dominated by a locally square integrable one. -/
theorem LocallyL2.of_norm_le {f : Euclid n → V} (openU : IsOpen U) (hg : LocallyL2 U g)
    (meas : AEStronglyMeasurable f (volume.restrict U)) {c : ℝ}
    (le : ∀ᵐ z ∂(volume : Measure (Euclid n)), z ∈ U → ‖f z‖ ≤ c * ‖g z‖) : LocallyL2 U f := by
  intro φ hφ
  have supp : Function.support (fun z => φ z • f z) ⊆ U := fun z hz =>
    hφ (subset_tsupport _ (left_ne_zero_of_smul hz))
  have cut : AEStronglyMeasurable (fun z => φ z • f z) volume := by
    have := (aestronglyMeasurable_indicator_iff openU.measurableSet).mpr
      (φ.continuous.aestronglyMeasurable.smul meas)
    exact this.congr (.of_forall fun z => by
      exact congrFun (indicator_eq_self.mpr supp) z)
  refine (hg φ hφ).of_le_mul (c := c) cut ?_
  filter_upwards [le] with z h
  rw [norm_smul, norm_smul]
  by_cases hz : z ∈ tsupport (⇑φ)
  · nlinarith [h (hφ hz), norm_nonneg (φ z)]
  · rw [image_eq_zero_of_notMem_tsupport hz]
    simp

theorem norm_cutFunction_multisetSum_le {ι : Type*} (s : Multiset ι) {u : ι → Euclid n → H}
    (h : ∀ p ∈ s, LocallyL2 U (u p)) {ψ : Cutoff n} (hψ : tsupport (⇑ψ) ⊆ U) {M : ℝ}
    (le : ∀ p ∈ s, ‖cutFunction ψ (u p)‖ ≤ M) :
    ‖cutFunction ψ fun z => (s.map fun p => u p z).sum‖ ≤ s.card * M := by
  induction s using Multiset.induction_on with
  | empty =>
    have zero := norm_cutFunction_le_mul (c := 0) (locallyL2_zero (U := U) (H := H))
      (locallyL2_zero (H := H)) hψ (.of_forall fun z _ => by simp)
    simpa using zero
  | cons p s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h' := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    refine (norm_cutFunction_add_le (h p (Multiset.mem_cons_self p s)) (.multisetSum s h')
      hψ).trans ?_
    have := ih h' fun q hq => le q (Multiset.mem_cons_of_mem hq)
    have := le p (Multiset.mem_cons_self p s)
    push_cast
    linarith

end ThermalCrystals.Ground.LiftRegularity
