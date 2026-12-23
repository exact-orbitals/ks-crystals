module

public import ThermalCrystals.ForceBalanceLongForce
public import ThermalCrystals.GibbsPrimitiveDensity

/-! # The force density per unit cell

Each configuration `x` carries a vector for every electron. The sum of these vectors at the
positions of the electrons, folded to the unit cell and divided by the number of unit cells, has a
density in `L^{3/2}` if the electron density is bounded. -/

@[expose] public noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace ThermalCrystals.Interacting
variable {Λ : Lattice} {M : NeutralMotif Λ} {β : ℝ} {l : ℕ} {hl : 1 ≤ l}
local notation "N" => M.q*l^3
local notation "Mark" => Fin N → SectorConfig N → Phys

def foldedObservation (mark : Mark) (i : Fin N) (x : SectorConfig N) : Cell × Phys :=
  (l • (x i).1,mark i x)

private theorem measurable_observe {mark : Mark} (hm : ∀ i, Measurable (mark i)) (i : Fin N) :
    Measurable (foldedObservation mark i) := (by fun_prop : Measurable (fun x : SectorConfig N => l • (x i).1)).prodMk (hm i)

/-- The joint distribution of the folded position of an electron and its vector `mark i x`, summed
over the electrons and divided by the number of unit cells. -/
def StateMixture.foldedForceLaw (B : StateMixture M β l hl) (mark : Mark) : Measure (Cell × Phys) :=
  ENNReal.ofReal ((l:ℝ)^3)⁻¹ • Measure.sum (fun i : Fin N => B.configurationLaw.map (foldedObservation mark i))

instance (B : StateMixture M β l hl) (mark : Mark) : IsFiniteMeasure (B.foldedForceLaw mark) := by
  constructor
  rw [StateMixture.foldedForceLaw,smul_apply,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top _ _)

/-- The distribution of the position is the electron density. -/
theorem StateMixture.foldedForceLaw_fst (B : StateMixture M β l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) : (B.foldedForceLaw mark).fst = B.primitiveMeasure := by
  unfold StateMixture.foldedForceLaw StateMixture.primitiveMeasure Measure.fst
  rw [Measure.map_smul _ measurable_fst.aemeasurable,← Measure.sum_fintype]
  congr 1
  change (Measure.sum _).fst = _
  rw [Measure.fst_sum]
  congr 1
  funext i
  exact Measure.fst_map_prodMk (by fun_prop) (hm i)

/-- Integrals with this distribution are averages over the mixture of sums over the electrons,
divided by the number of unit cells. -/
theorem StateMixture.foldedForceLaw_observable (B : StateMixture M β l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cell × Phys → E} (hf : StronglyMeasurable f)
    (hi : ∀ i, Integrable (fun x => f (l • (x i).1,mark i x)) B.configurationLaw) :
    Integrable f (B.foldedForceLaw mark) ∧
      (∫ z, f z ∂B.foldedForceLaw mark) = ((l:ℝ)^3)⁻¹ •
        ∑ i : Fin N, ∫ x, f (l • (x i).1,mark i x) ∂B.configurationLaw := by
  have hs := integrable_sum_measure (μ:=fun i : Fin N => B.configurationLaw.map (foldedObservation mark i))
    (fun i => (integrable_map_measure hf.aestronglyMeasurable (measurable_observe hm i).aemeasurable).2 (hi i))
    ((hasSum_fintype _).summable)
  refine ⟨hs.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [StateMixture.foldedForceLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_sum_measure hs,tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    integral_map (measurable_observe hm i).aemeasurable hf.aestronglyMeasurable)

set_option maxHeartbeats 700000 in
/-- If the density is at most `H`, the vectors have a density `F` in `L^{3/2}`, and the integral
of `|F|^{3/2}` is at most `√H` times the average per unit cell of the sum of `|mark i
x|^{3/2}` over the electrons. -/
theorem StateMixture.folded_mark_force_three_halves (B : StateMixture M β l hl) {mark : Mark}
    (hm : ∀ i, Measurable (mark i)) (mi : ∀ i, Integrable (mark i) B.configurationLaw)
    (mh : ∀ i, Integrable (fun x => ‖mark i x‖^(3/2:ℝ)) B.configurationLaw)
    {H : ℝ≥0} (cap : ∀ᵐ x ∂cellMeasure Λ, B.primitiveDensity x ≤ (H:ℝ)) :
    ∃ F : Cell → Phys, MemLp F (ENNReal.ofReal (3/2)) (cellMeasure Λ) ∧
      (∀ U, MeasurableSet U → (∫ x in U, F x ∂cellMeasure Λ) =
        ∫ z in U ×ˢ univ, z.2 ∂B.foldedForceLaw mark) ∧
      (∫ x, ‖F x‖^(3/2:ℝ) ∂cellMeasure Λ) ≤
        Real.sqrt H * (((l:ℝ)^3)⁻¹ * ∑ i : Fin N, ∫ x, ‖mark i x‖^(3/2:ℝ) ∂B.configurationLaw) := by
  let η := B.foldedForceLaw mark
  let : IsFiniteMeasure η := inferInstanceAs (IsFiniteMeasure (B.foldedForceLaw mark))
  let ρ (x : Cell) := (B.primitiveDensity x).toNNReal
  have mρ : Measurable ρ := B.measurable_primitiveDensity.real_toNNReal
  have hmarg : η.fst = (cellMeasure Λ).withDensity fun x => (ρ x:ℝ≥0∞) :=
    (B.foldedForceLaw_fst hm).trans B.primitiveDensity_represents
  have hc : ∀ᵐ x ∂cellMeasure Λ, ρ x ≤ H := cap.mono (fun x hx => Real.toNNReal_le_iff_le_coe.mpr hx)
  have one := B.foldedForceLaw_observable hm (f:=fun z => z.2) measurable_snd.stronglyMeasurable mi
  have pow := B.foldedForceLaw_observable hm (f:=fun z => ‖z.2‖^(3/2:ℝ))
    ((continuous_snd.norm.rpow_const fun _ => Or.inr (by norm_num)).stronglyMeasurable) mh
  have force := ForceBalance.longForceDensity_three_halves (mark:=fun v : Phys => v)
    mρ hc hmarg stronglyMeasurable_id one.1 pow.1
  refine ⟨_,force.1,fun U hU => longForceDensity_pairing mρ hmarg one.1 hU,?_⟩
  apply force.2.trans_eq
  exact congrArg ((Real.sqrt H)*·) (by simpa only [smul_eq_mul] using pow.2)

end ThermalCrystals.Interacting
