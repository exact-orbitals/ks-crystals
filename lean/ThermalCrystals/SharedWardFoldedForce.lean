import ThermalCrystals.SharedWardLongForce
import ThermalCrystals.GibbsPrimitiveDensity

/-! The joint spatial and force observation of the canonical Gibbs law, folded
with all physical tags and the inverse number of primitive cells. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.PhysicalBoundary
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "Mark" => Fin N → SectorConfig N → Phys

private def observe (mark : Mark) (i : Fin N) (x : SectorConfig N) : Cell × Phys :=
  (l • (x i).1,mark i x)

private theorem measurable_observe {mark : Mark} (hm : ∀ i, Measurable (mark i)) (i : Fin N) :
    Measurable (observe mark i) := (by fun_prop : Measurable (fun x : SectorConfig N => l • (x i).1)).prodMk (hm i)

def GibbsCell.foldedMarkLaw (B : GibbsCell M β l hl) (mark : Mark) : Measure (Cell × Phys) :=
  ENNReal.ofReal ((l:ℝ)^3)⁻¹ • Measure.sum (fun i : Fin N => B.configurationLaw.map (observe mark i))

instance (B : GibbsCell M β l hl) (mark : Mark) : IsFiniteMeasure (B.foldedMarkLaw mark) := by
  constructor
  rw [GibbsCell.foldedMarkLaw,smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _)

theorem GibbsCell.foldedMarkLaw_fst (B : GibbsCell M β l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) : (B.foldedMarkLaw mark).fst = B.primitiveMeasure := by
  unfold GibbsCell.foldedMarkLaw GibbsCell.primitiveMeasure Measure.fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable,← Measure.sum_fintype]
  congr 1
  change (Measure.sum _).fst = _
  rw [Measure.fst_sum]
  congr 1
  funext i
  exact Measure.fst_map_prodMk (by fun_prop) (hm i)

/-- Integration over the marked observations retains the original interacting
law and one copy of each actual tag. -/
theorem GibbsCell.foldedMarkLaw_observable (B : GibbsCell M β l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cell × Phys → E} (hf : StronglyMeasurable f)
    (hi : ∀ i, Integrable (fun x => f (l • (x i).1,mark i x)) B.configurationLaw) :
    Integrable f (B.foldedMarkLaw mark) ∧
      (∫ z, f z ∂B.foldedMarkLaw mark) = ((l:ℝ)^3)⁻¹ •
        ∑ i : Fin N, ∫ x, f (l • (x i).1,mark i x) ∂B.configurationLaw := by
  have hs := integrable_sum_measure (μ:=fun i : Fin N => B.configurationLaw.map (observe mark i))
    (fun i => (integrable_map_measure hf.aestronglyMeasurable (measurable_observe hm i).aemeasurable).2 (hi i))
    ((hasSum_fintype _).summable)
  refine ⟨hs.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [GibbsCell.foldedMarkLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_sum_measure hs,tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    integral_map (measurable_observe hm i).aemeasurable hf.aestronglyMeasurable)

set_option maxHeartbeats 700000 in
/-- The signed spatial force tested on any measurable patch is the marked
canonical force there. Its strong 3/2 cost is a single expectation on each
tag in physical measure, times the square root of the measured ceiling. -/
theorem GibbsCell.folded_mark_force_three_halves (B : GibbsCell M β l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) B.configurationLaw)
    (mh : ∀ i, Integrable (fun x => ‖mark i x‖^(3/2:ℝ)) B.configurationLaw)
    {H : ℝ≥0} (cap : ∀ᵐ x ∂cellMeasure Λ, B.primitiveDensity x ≤ (H:ℝ)) :
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∀ U, MeasurableSet U → (∫ x in U, F x ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedMarkLaw mark) ∧
      (∫ x, ‖F x‖^(3/2:ℝ) ∂cellMeasure Λ) ≤
        Real.sqrt H * (((l:ℝ)^3)⁻¹ * ∑ i : Fin N, ∫ x, ‖mark i x‖^(3/2:ℝ) ∂B.configurationLaw) := by
  let η := B.foldedMarkLaw mark
  let : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (B.foldedMarkLaw mark))
  let ρ (x : Cell) := (B.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := B.measurable_primitiveDensity.real_toNNReal
  have hmarg : η.fst = (cellMeasure Λ).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (B.foldedMarkLaw_fst hm).trans B.primitiveDensity_represents
  have hc : ∀ᵐ x ∂cellMeasure Λ, ρ x ≤ H := cap.mono (fun x hx => Real.toNNReal_le_iff_le_coe.mpr hx)
  have one := B.foldedMarkLaw_observable hm (f:=fun z => z.2) measurable_snd.stronglyMeasurable mi
  have pow := B.foldedMarkLaw_observable hm (f:=fun z => ‖z.2‖^(3/2:ℝ))
    ((continuous_snd.norm.rpow_const fun _ => Or.inr (by norm_num)).stronglyMeasurable) mh
  have force := SharedWard.longForceDensity_three_halves (mark:=fun v : Phys => v)
    mρ hc hmarg stronglyMeasurable_id one.1 pow.1
  refine ⟨_,force.1,fun U hU => longForceDensity_pairing mρ hmarg one.1 hU,?_⟩
  apply force.2.trans_eq
  exact congrArg ((Real.sqrt H)*·) (by simpa only [smul_eq_mul] using pow.2)

end ThermalCrystals.PhysicalBoundary
