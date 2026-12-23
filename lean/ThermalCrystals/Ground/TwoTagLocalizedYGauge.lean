module

public import ThermalCrystals.Ground.TwoTagAdjointTest
public import ThermalCrystals.Ground.AngularColumn
public import ThermalCrystals.Ground.MultiplierGroundChartJet
public import ThermalCrystals.Ground.TwoTagJointFormEvaluation
public import ThermalCrystals.Ground.TwoTagFlatGraphSlices
public import ThermalCrystals.Ground.AngularGaugedFirstNorm

/-! The localized exterior energy graph for the two-tag column with the second-tag cusp removed. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Topology

namespace ThermalCrystals.Ground
open ColumnRegularity TransverseDomain LiftRegularity
local notation "vol3" => (volume : Measure Phys)
local notation "volPair" => (volume : Measure (Phys × Phys))

namespace GroundCell

open ThermalCrystals.Interacting ThermalCrystals.Ground.Transport
attribute [local instance 2200] IsScalarTower.left

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l}
variable (E : GroundCell M l hl) {c R : Phys} {δ C : ℝ} {last : ℕ}
variable {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
variable {g : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green}
variable (Q : E.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN g
  (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R)
  (((8 * δ) / (2 : ℝ)^last) / (l : ℝ)) C)

/-- The Hilbert-valued two-tag column space. -/
abbrev YGaugeColumn (_ : GroundCell M l hl) :=
  ColumnSpace' (Λ.supercell l hl) (M.q * l ^ 3 - 2)

/-- The reduced mask width at the specified depth. -/
abbrev yGaugeWidth (l last : ℕ) (δ : ℝ) : ℝ :=
  (((8 * δ) / (2 : ℝ)^last) / (l : ℝ))

/-- The exterior cutoff of the localized gauge column. -/
abbrev yGaugeMask (E : GroundCell M l hl) (c R : Phys) (δ : ℝ) (last : ℕ) :
    YGaugeColumn E →L[ℂ] YGaugeColumn E :=
  Ground.twoHoleSmoothMask (Λ.supercell l hl) (M.q * l ^ 3 - 2)
    (reducePosition (Λ.supercell l hl) c) (reducePosition (Λ.supercell l hl) R) (yGaugeWidth l last δ)

/-- The localized two-electron column times the exponential cusp gauge of the second electron. -/
def yGaugeRow (E : GroundCell M l hl) (c R : Phys) (δ : ℝ) (last : ℕ)
    (hn : 2 ≤ M.q * l ^ 3) (ζ : ℝ) (cut : FieldTagCutoffs (Λ.supercell l hl)) :
    Phys × Phys → YGaugeColumn E := fun z =>
  cuspGauge ζ z.2 • E.chartYSlice hn (yGaugeMask E c R δ last) R cut.χ cut.η E.cell.ψ (z.1 + c) z.2

set_option maxHeartbeats 4000000 in
theorem yGaugeRow_form (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ) (ζ : ℝ)
    (cut : FieldTagCutoffs (Λ.supercell l hl))
    (mf : MemLp (yGaugeRow E c R δ last hn ζ cut) 2 volPair) :
    ∃ q : Phys × Phys → Q.Carrier, MemLp q 2 volPair ∧
      (fun p => Q.evaluation (q p)) =ᵐ[volPair] yGaugeRow E c R δ last hn ζ cut := by
  let S := Λ.supercell l hl
  let width := yGaugeWidth l last δ
  let X := reducePosition S c
  let Y := reducePosition S R
  let T : YGaugeColumn E →L[ℂ] YGaugeColumn E := yGaugeMask E c R δ last
  let f : Phys × Phys → YGaugeColumn E := yGaugeRow E c R δ last hn ζ cut
  have hl' : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have width_pos : 0 < width := by dsimp [width, yGaugeWidth]; positivity
  have inj : Function.Injective (Q.evaluation : Q.Carrier →L[ℂ] YGaugeColumn E) :=
    Q.evaluation_injective
  have domain (v : YGaugeColumn E) :
      TwoHoleFormDomain X Y width v ↔ ∃ q : Q.Carrier, Q.evaluation q = v :=
    Q.mem_domain_iff v
  obtain ⟨v, hv⟩ := E.twoColumn_yGauge_supported hn X Y R width_pos ζ
    (Q := Q.Carrier) Q.evaluation inj domain cut
    (Y := Set.univ) MeasurableSet.univ (fun _ _ => Set.mem_univ _)
  let plus (z : Phys × Phys) : Phys × Phys := (z.1 + c, z.2)
  let minus (z : Phys × Phys) : Phys × Phys := (z.1 + (-c), z.2)
  have hplus : MeasurePreserving plus volPair volPair :=
    (measurePreserving_add_right vol3 c).prod (MeasurePreserving.id vol3)
  have hminus : MeasurePreserving minus volPair volPair :=
    (measurePreserving_add_right vol3 (-c)).prod (MeasurePreserving.id vol3)
  let fAbs (z : Phys × Phys) : YGaugeColumn E :=
    cuspGauge ζ z.2 • E.chartYSlice hn T R cut.χ cut.η E.cell.ψ z.1 z.2
  have fshift : f ∘ minus = fAbs := by
    funext z
    simp only [Function.comp_apply, f, yGaugeRow, minus, fAbs, T, add_assoc, neg_add_cancel, add_zero]
  have mfAbs : MemLp fAbs 2 volPair := by
    have pulled : MemLp (f ∘ minus) 2 volPair := mf.comp_measurePreserving hminus
    rw [fshift] at pulled
    exact pulled
  have hread : ∀ᵐ x ∂vol3, ⇑(graphColumnValue Q.evaluation MeasurableSet.univ v x) =ᵐ[vol3]
      fun y => fAbs (x, y) :=
    hv.mono fun _ hx => hx.1
  obtain ⟨qAbs, mqAbs, qrAbs⟩ :=
    jointForm_of_supported_yGraph Q.evaluation MeasurableSet.univ v mfAbs hread
  refine ⟨qAbs ∘ plus, mqAbs.comp_measurePreserving hplus, ?_⟩
  change (fun p : Phys × Phys => Q.evaluation (qAbs p)) ∘ plus =ᵐ[volPair] fAbs ∘ plus
  exact hplus.quasiMeasurePreserving.ae_eq_comp
    (g₁ := fun p : Phys × Phys => Q.evaluation (qAbs p)) (g₂ := fAbs) qrAbs

end GroundCell

end ThermalCrystals.Ground
