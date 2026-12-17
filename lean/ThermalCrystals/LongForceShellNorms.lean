import ThermalCrystals.Defs

/-!
# Neutral long-force shell norms

This is a tagged-measure estimate. The configuration law
remains unnormalized after the square gate. A second tag index records the
actual multiplicity of the tagged patch. The spatial density is the first
marginal of the resulting joint measure.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace ThermalCrystals

variable {Ω X V : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {n : ℕ}

/-- Finite physical tag positions and the configurations in which each tag contributes. -/
structure LongForceTags (Ω X : Type*) [MeasurableSpace Ω] [MeasurableSpace X] (n : ℕ) where
  position : Fin (n + 1) → Ω → X
  active : Fin (n + 1) → Set Ω
  position_measurable : ∀ i, Measurable (position i)
  active_measurable : ∀ i, MeasurableSet (active i)

/-- The configuration law multiplied by the square gate, with its original mass. -/
def longForceGatedLaw (μ : Measure Ω) (G : Ω → ℝ≥0) : Measure Ω :=
  μ.withDensity fun ω => ((G ω : ℝ≥0∞) ^ 2)

theorem longForceGatedLaw_le (μ : Measure Ω) {G : Ω → ℝ≥0} (hG : ∀ ω, G ω ≤ 1) :
    longForceGatedLaw μ G ≤ μ := by
  calc
    _ ≤ μ.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun ω => by
      simpa using pow_le_pow_left' (show (G ω : ℝ≥0∞) ≤ 1 by exact_mod_cast hG ω) 2)
    _ = μ := withDensity_one

namespace LongForceTags

variable (T : LongForceTags Ω X n)

private def graph (i : Fin (n + 1)) (ω : Ω) : X × (Ω × Fin (n + 1)) :=
  (T.position i ω, (ω, i))

private theorem graph_measurable (i : Fin (n + 1)) : Measurable (T.graph i) :=
  (T.position_measurable i).prodMk (measurable_id.prodMk measurable_const)

/-- The physical joint measure on position, configuration and contributing tag. -/
def joint (γ : Measure Ω) : Measure (X × (Ω × Fin (n + 1))) :=
  Measure.sum fun i => (γ.restrict (T.active i)).map (T.graph i)

instance (γ : Measure Ω) [IsFiniteMeasure γ] : IsFiniteMeasure (T.joint γ) := by
  constructor
  rw [joint, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _

/-- The count of contributing tags as a real-valued function of the configuration. -/
def count (ω : Ω) : ℝ :=
  ∑ i, (T.active i).indicator (fun _ => (1 : ℝ)) ω

/-- The unnormalized expected number of tags. -/
def mass (γ : Measure Ω) : ℝ :=
  (T.joint γ).real Set.univ

/-- Integral against the tagged measure as a sum over active tags. -/
theorem joint_integral (γ : Measure Ω) {f : X × (Ω × Fin (n + 1)) → ℝ}
    (hf : StronglyMeasurable f)
    (hi : ∀ i, Integrable (f ∘ T.graph i) (γ.restrict (T.active i))) :
    (∫ z, f z ∂T.joint γ) =
      (∑ i, ∫ ω in T.active i, f (T.position i ω, (ω, i)) ∂γ) := by
  have hmap (i : Fin (n + 1)) : Integrable f ((γ.restrict (T.active i)).map (T.graph i)) :=
    (integrable_map_measure hf.aestronglyMeasurable (T.graph_measurable i).aemeasurable).2 (hi i)
  rw [joint, integral_sum_measure (integrable_sum_measure hmap (hasSum_fintype _).summable),
    tsum_fintype]
  exact Finset.sum_congr rfl fun i _ =>
    integral_map (T.graph_measurable i).aemeasurable hf.aestronglyMeasurable

private theorem field_integrable (γ : Measure Ω) {e : Ω → ℝ}
    (he : StronglyMeasurable e) (hei : Integrable e γ) :
    Integrable (fun z : X × (Ω × Fin (n + 1)) => e z.2.1) (T.joint γ) := by
  apply integrable_sum_measure
  · intro i
    have h : StronglyMeasurable (fun z : X × (Ω × Fin (n + 1)) => e z.2.1) :=
      he.comp_measurable (measurable_fst.comp measurable_snd)
    exact (integrable_map_measure h.aestronglyMeasurable (T.graph_measurable i).aemeasurable).2
      (hei.mono_measure Measure.restrict_le_self)
  · exact (hasSum_fintype _).summable

end LongForceTags

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Spatial vector density obtained by integrating marks over the actual tagged
configurations at each position and multiplying by the spatial marginal density. -/
def longForceDensity (η : Measure (X × Y)) [IsFiniteMeasure η]
    (ρ : X → ℝ≥0) (mark : Y → V)
    (_hm : Integrable (fun z : X × Y => mark z.2) η) (x : X) : V :=
  (ρ x : ℝ) • (∫ y, mark y ∂η.condKernel x)

omit [CompleteSpace V] in
/-- Test the force density on any measurable set of spatial positions. -/
theorem longForceDensity_pairing {η : Measure (X × Y)} [IsFiniteMeasure η] {ν : Measure X}
    {ρ : X → ℝ≥0} {mark : Y → V} (hρ : Measurable ρ)
    (hmarg : η.fst = ν.withDensity fun x => (ρ x : ℝ≥0∞))
    (hm : Integrable (fun z : X × Y => mark z.2) η) {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, longForceDensity η ρ mark hm x ∂ν) =
      (∫ z in s ×ˢ Set.univ, mark z.2 ∂η) := by
  have h := η.setIntegral_condKernel_univ_right hs hm.integrableOn
  rw [hmarg] at h
  rw [setIntegral_withDensity_eq_setIntegral_smul hρ
    (fun x => ∫ y, mark y ∂η.condKernel x) hs] at h
  exact h

/-- The data of a shell, including its physical count cap, field moment, and tagged marginal. -/
structure LongForceWindow (T : LongForceTags Ω X n) (μ : Measure Ω) (ν : Measure X)
    (V : Type*) [NormedAddCommGroup V] (B K C M : ℝ≥0) where
  gate : Ω → ℝ≥0
  gate_measurable : Measurable gate
  gate_le : ∀ ω, gate ω ≤ 1
  cap : ∀ ω, gate ω ≠ 0 → T.count ω ≤ (B : ℝ) * (K : ℝ)
  field : Ω → ℝ≥0
  field_measurable : Measurable field
  field_sq : Integrable (fun ω => (field ω : ℝ) ^ 2) (longForceGatedLaw μ gate)
  mark : Ω × Fin (n + 1) → V
  mark_measurable : StronglyMeasurable mark
  mark_le : ∀ y, ‖mark y‖ ≤ (C : ℝ) * (field y.1 : ℝ)
  density : X → ℝ≥0
  density_measurable : Measurable density
  density_le : ∀ᵐ x ∂ν, density x ≤ M
  marginal : (T.joint (longForceGatedLaw μ gate)).fst =
    ν.withDensity fun x => (density x : ℝ≥0∞)

namespace LongForceWindow

variable {T : LongForceTags Ω X n} {μ : Measure Ω} {ν : Measure X} {B K C M : ℝ≥0}
variable (W : LongForceWindow T μ ν V B K C M)

abbrev gatedLaw : Measure Ω := longForceGatedLaw μ W.gate

abbrev taggedLaw : Measure (X × (Ω × Fin (n + 1))) := T.joint W.gatedLaw

instance [IsFiniteMeasure μ] : IsFiniteMeasure W.gatedLaw :=
  isFiniteMeasure_of_le μ (longForceGatedLaw_le μ W.gate_le)

/-- The unnormalized localized neutral field energy of the window. -/
def fieldEnergy : ℝ :=
  ∫ ω, (W.field ω : ℝ) ^ 2 ∂W.gatedLaw

omit [NormedSpace ℝ V] [CompleteSpace V] in
private theorem mark_memLp : MemLp (fun z : X × (Ω × Fin (n + 1)) => W.mark z.2) 2
    W.taggedLaw := by
  have he : StronglyMeasurable (fun ω => (W.field ω : ℝ) ^ 2) :=
    (W.field_measurable.coe_nnreal_real.pow_const 2).stronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm
    (W.mark_measurable.comp_measurable measurable_snd).aestronglyMeasurable).2
  apply ((T.field_integrable W.gatedLaw he W.field_sq).const_mul ((C : ℝ) ^ 2)).mono'
  · exact ((W.mark_measurable.comp_measurable measurable_snd).norm.pow 2).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (W.mark_le z.2) 2

variable [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ]

/-- The nonconstant neutral field part of the shell force. -/
def force : X → V :=
  longForceDensity W.taggedLaw W.density W.mark (W.mark_memLp.integrable (by norm_num))

omit [CompleteSpace V] in
theorem force_pairing {s : Set X} (hs : MeasurableSet s) :
    (∫ x in s, W.force x ∂ν) = (∫ z in s ×ˢ Set.univ, W.mark z.2 ∂W.taggedLaw) :=
  longForceDensity_pairing W.density_measurable W.marginal
    (W.mark_memLp.integrable (by norm_num)) hs

end LongForceWindow

variable [StandardBorelSpace Ω] [Nonempty Ω]

namespace LongForceTags

end LongForceTags

end ThermalCrystals
