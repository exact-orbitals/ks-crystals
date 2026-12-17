import ThermalCrystals.SharedCountCalibratedBlockTransport
import ThermalCrystals.SharedCountCalibratedTrace
import ThermalCrystals.SharedCountCalibratedInsideChart

/-!
# The calibrated trial as a separable trial in block coordinates

`ExteriorMarginal.SeparableTrial` asks for the trial operator `w.op` as a separable mixture
in the block coordinates of the fermion space (`op_form`) and for the exterior marginal of
the postselected operator `w.D.T` in the same coordinates (`T_marginal`).
This file gives the concrete data and states both fields for it (`OpFormStatement`,
`TMarginalStatement`). `SharedCountCalibratedSeparableProof` proves both and assembles the
`SeparableTrial`.

* Blocks. `BlockIn`, `BlockOut`, `BlockProd` are the antisymmetric inside space, the
  antisymmetric exterior space and the product `L²` of the representative block `Jn n`
  (`RegionBlockAsym`). `RegionBlockSpec` says that a `BlockAPI` is the one of `RegionBlockAsym` on these spaces:
  `tens n` is the product and `R n = √C(N,n) · blockRestrict`. Both fields are stated for
  every such `api`.
* Index and measure. A point of `TrialPoint n` is a crowded placement `I` with `n` inside
  labels, a Gibbs level, an outcome `j` and an old inside list `y` with `p_j(y) > 0`;
  `trialMeasure n` is the sum over the index of the configuration measure of `y`.
* Vectors. `trialIn` is the prepared determinant of `(I, j, y)`, cut to the core region and
  relabelled to `Jn n`; it is a unit vector. `trialOut` is `√(c_level · p_j(y))` times the
  exterior column of the gated level at `y`, cut and relabelled.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.PhysicalBoundary
open RegionBlocks BlobBudget BlockTransport ExteriorMarginal

/-! ### Block coordinates on representative blocks -/

section Blocks
variable (S : Lattice) (U : Set Cell) {N : ℕ} (Jn : Fin (N + 1) → Finset (Fin N))

local instance (J : Finset (Fin N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

/-- The one-electron region over the spatial set `U` (any spin). -/
def spinRegion (U : Set Cell) : Set (Cell × Fin 2) := {x | x.1 ∈ U}

theorem measurableSet_spinRegion {U : Set Cell} (hU : MeasurableSet U) :
    MeasurableSet (spinRegion U) := measurable_fst hU

/-- Antisymmetric `L²` of the inside labels of the block `Jn n`, in the region. -/
abbrev BlockIn (n : Fin (N + 1)) : Type :=
  asymL2 (Ins (Jn n)) ((spaceSpinMeasure S).restrict (spinRegion U))

/-- Antisymmetric `L²` of the outside labels of the block `Jn n`, off the region. -/
abbrev BlockOut (n : Fin (N + 1)) : Type :=
  asymL2 (Out (Jn n)) ((spaceSpinMeasure S).restrict (spinRegion U)ᶜ)

/-- `L²` of the block `Jn n`. -/
abbrev BlockProd (n : Fin (N + 1)) : Type :=
  Lp ℂ 2 ((insMeasure (spaceSpinMeasure S) (spinRegion U) (Jn n)).prod
    (outMeasure (spaceSpinMeasure S) (spinRegion U) (Jn n)))

/-- **The block coordinates are those of `RegionBlockAsym`.** `tens n` is the product of an inside and an
exterior function and `R n` is `√C(N,n)` times the restriction to the block `Jn n`. -/
structure RegionBlockSpec (hU : MeasurableSet (spinRegion U))
    (api : BlockAPI (FermionSpace S N) (BlockIn S U Jn) (BlockOut S U Jn) (BlockProd S U Jn)) :
    Prop where
  tens : ∀ n (a : BlockIn S U Jn n) (b : BlockOut S U Jn n),
    api.tens n a b = ProductHilbertBasis.prodLp
      (a : Lp ℂ 2 (Measure.pi fun _ : Ins (Jn n) => (spaceSpinMeasure S).restrict (spinRegion U)))
      (b : Lp ℂ 2 (Measure.pi fun _ : Out (Jn n) => (spaceSpinMeasure S).restrict (spinRegion U)ᶜ))
  R : ∀ n (x : SpaceSpinL2 S N), api.R n x =
    (Real.sqrt ((Fintype.card (Fin N)).choose (Jn n).card) : ℂ) •
      blockRestrict (spaceSpinMeasure S) hU (Jn n) x

end Blocks

namespace CalibratedWindow
variable {Λ : Lattice} {W : ℝ} {d : CalibratedData W} {M : NeutralMotif Λ} {β : ℝ}
  (w : CalibratedWindow d M β)

/-! ### The data of one placement -/

/-- The spatial gate set of the banks: the collar ball. -/
abbrev core : Set Cell := radialCoreBall w.D.S w.D.z w.D.t

/-- The crowded placements of the trial. -/
abbrev Placement : Type := CrowdedPlacement (M.q * w.D.l ^ 3) 2

/-- The outcome probability `p_j(y)` of the chart trial of the placement `I`. -/
def outcomeWeight (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : ℝ :=
  Classical.choose (w.banks (placementChart I) d.hu d.ub) j y

/-- The occupied rows of the outcome `j` at the old list `y`. -/
def outcomeRows (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : Fin (innerCount I.val - 2 + 2) → C(Cell, ℝ) :=
  maskRows j.2 (fun i => Classical.choose (Classical.choose_spec
    (w.banks (placementChart I) d.hu d.ub)) j.1 i y)

/-- The prepared inside determinant of the outcome `j` at the old list `y`. -/
def insideWave (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : SectorConfig (innerCount I.val - 2 + 2) → ℂ :=
  fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => w.outcomeRows I j y i)) z : ℂ)

/-- The prepared ket of the chart trial is the weighted extension of the inside determinant
and the exterior column of the gated level. -/
theorem bank_ket (I : w.Placement) (level : ℕ) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    (w.banks (placementChart I) d.hu d.ub).ket w.D.gate w.D.gate_le level j y =
      preparedKet w.D.S (fun x => (Real.sqrt (w.outcomeWeight I j y) : ℂ) *
        chamberWaveExtension w.D.S (placementChart I) w.core (w.gatedKet level) y
          (w.insideWave I j y) x) := rfl

/-- The inside determinant as an `L²` vector. -/
def insideKet (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : SpaceSpinL2 w.D.S (innerCount I.val - 2 + 2) :=
  preparedKet w.D.S (w.insideWave I j y)

/-- The exterior column of the gated level at the old list `y`, as an `L²` vector. -/
def columnKet (I : w.Placement) (level : ℕ) (y : SectorConfig (innerCount I.val - 2 + 2)) :
    SpaceSpinL2 w.D.S (outerCount I.val) :=
  preparedKet w.D.S (chamberColumn w.D.S (placementChart I) w.core (w.gatedKet level) y)

theorem continuous_insideWave (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : Continuous (w.insideWave I j y) := by
  have spin : Continuous (fun z : SectorConfig (innerCount I.val - 2 + 2) => fun i => (z i).2) :=
    continuous_pi fun i => continuous_snd.comp (continuous_apply i)
  have discrete : Continuous (symmetricSpin (fun i => (y i).2)) := continuous_of_discreteTopology
  apply Complex.continuous_ofReal.comp
  apply (discrete.comp spin).mul
  unfold boxSlater
  apply continuous_const.mul
  apply Continuous.matrix_det
  exact continuous_matrix fun i j' =>
    (w.outcomeRows I j y i).continuous.comp (continuous_fst.comp (continuous_apply j'))

theorem insideWave_memLp (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    MemLp (w.insideWave I j y) 2 (fermionConfigMeasure w.D.S (innerCount I.val - 2 + 2)) :=
  (w.continuous_insideWave I j y).memLp_of_hasCompactSupport (.of_compactSpace _)

theorem insideKet_eq (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    w.insideKet I j y = (w.insideWave_memLp I j y).toLp _ :=
  preparedKet_eq_of_ae w.D.S (w.insideWave_memLp I j y).coeFn_toLp

/-- The inside determinant is antisymmetric. -/
theorem insideKet_mem_asym (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    w.insideKet I j y ∈ asymL2 (Fin (innerCount I.val - 2 + 2)) (spaceSpinMeasure w.D.S) := by
  rw [insideKet_eq]
  refine toLp_mem_asymL2 (spaceSpinMeasure w.D.S) (w.insideWave_memLp I j y) fun σ z => ?_
  change ((fixedSpinTrial _ _ (z ∘ σ) : ℝ) : ℂ) = _ * ((fixedSpinTrial _ _ z : ℝ) : ℂ)
  rw [fixedSpinTrial_antisymmetric]
  push_cast
  rfl

/-! ### Index, measure and the two vector families -/

/-- The old lists at which the outcome `j` has positive probability. -/
def activeLists (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    Set (SectorConfig (innerCount I.val - 2 + 2)) := {y | 0 < w.outcomeWeight I j y}

/-- The inside count of a placement, as a count index. -/
def count (I : w.Placement) : Fin (w.D.N + 1) :=
  ⟨innerCount I.val, Nat.lt_succ_of_le
    (by simpa using Fintype.card_subtype_le (fun k : Fin w.D.N => k ∈ I.val))⟩

/-- Index of the mixture at count `n`: a crowded placement with `n` inside labels, a Gibbs
level and an outcome. -/
abbrev TrialIndex (n : Fin (w.D.N + 1)) : Type :=
  Σ I : {I : w.Placement // w.count I = n}, ℕ × WindowOutcome (innerCount I.1.val - 2 + 2)

/-- Points of the mixture at count `n`: an index and an old inside list of positive outcome
probability. -/
abbrev TrialPoint (n : Fin (w.D.N + 1)) : Type :=
  Σ i : w.TrialIndex n, w.activeLists i.1.1 i.2.2

/-- The mixing measure at count `n`: the configuration measure of the old list, summed over
the index. -/
def trialMeasure (n : Fin (w.D.N + 1)) : Measure (w.TrialPoint n) :=
  sigmaSum fun i : w.TrialIndex n =>
    (fermionConfigMeasure w.D.S (innerCount i.1.1.val - 2 + 2)).comap
      (Subtype.val : w.activeLists i.1.1 i.2.2 → SectorConfig (innerCount i.1.1.val - 2 + 2))

theorem count_val (I : w.Placement) : (w.count I : ℕ) = I.val.card := Fintype.card_coe _

local instance (J : Finset (Fin w.D.N)) : Fintype (Ins J) := Subtype.fintype (fun i => i ∈ J)
local instance (J : Finset (Fin w.D.N)) : Fintype (Out J) := Subtype.fintype (fun i => ¬i ∈ J)

variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

/-- A relabelling of the inside slots of the chart of `I` by the inside labels of `Jn n`. -/
def relabelIn {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) :
    Fin (innerCount I.val - 2 + 2) ≃ Ins (Jn n) :=
  (Fintype.equivFinOfCardEq (by
    subst h
    rw [Fintype.card_coe, hJ]
    exact (Nat.sub_add_cancel I.property.1).symm)).symm

/-- A relabelling of the outside slots of the chart of `I` by the outside labels of `Jn n`. -/
def relabelOut {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) :
    Fin (outerCount I.val) ≃ Out (Jn n) :=
  (Fintype.equivFinOfCardEq (by
    subst h
    rw [card_not_mem, hJ, w.count_val]
    exact (card_not_mem I.val).symm)).symm

/-- **The inside vectors**: the prepared determinant of the outcome at the old list, cut to
the core region and relabelled to the block `Jn n`. -/
def trialIn (n : Fin (w.D.N + 1)) (t : w.TrialPoint n) : BlockIn w.D.S w.core Jn n :=
  ⟨cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core) (w.relabelIn Jn hJ t.1.1.1 t.1.1.2)
      (w.insideKet t.1.1.1 t.1.2.2 t.2.1),
    cutPull_mem_asymL2 _ _ _ (w.insideKet_mem_asym _ _ _)⟩

/-- **The exterior vectors**: `√(c_level · p_j(y))` times the exterior column of the gated
level at the old list `y`, cut off the core region and relabelled to the block `Jn n`. The
orthogonal projection onto the antisymmetric space is the identity for almost every `y`. -/
def trialOut (n : Fin (w.D.N + 1)) (t : w.TrialPoint n) : BlockOut w.D.S w.core Jn n :=
  (Real.sqrt (canonicalGibbs w.D.B.levels t.1.2.1 * w.outcomeWeight t.1.1.1 t.1.2.2 t.2.1) : ℂ) •
    (asymL2 (Out (Jn n))
      ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ)).orthogonalProjectionOnto
      (cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)ᶜ (w.relabelOut Jn hJ t.1.1.1 t.1.1.2)
        (w.columnKet t.1.1.1 t.1.2.1 t.2.1))

/-! ### The two statements -/

/-- **Statement of `SeparableTrial.op_form`** for the calibrated trial. -/
def OpFormStatement
    (api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn)) : Prop :=
  ∀ x ∈ FermionSpace w.D.S w.D.N, ENNReal.ofReal (inner ℂ x (w.op x)).re =
    ∑ n, ∫⁻ t, ENNReal.ofReal (‖inner ℂ
      (api.tens n (w.trialIn Jn hJ n t) (w.trialOut Jn hJ n t)) (api.R n x)‖ ^ 2) ∂w.trialMeasure n

/-- **Statement of `SeparableTrial.T_marginal`** for the calibrated
trial. -/
def TMarginalStatement
    (api : BlockAPI (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn)) : Prop :=
  ∀ (n : Fin (w.D.N + 1)) {κ : Type} [Countable κ] (ψ : HilbertBasis κ ℂ (BlockIn w.D.S w.core Jn n))
    (g : BlockOut w.D.S w.core Jn n),
    (∑' k, ENNReal.ofReal (inner ℂ (api.B n (api.tens n (ψ k) g))
      (w.D.T (api.B n (api.tens n (ψ k) g)))).re) =
      ENNReal.ofReal w.D.p⁻¹ *
        ∫⁻ t, ENNReal.ofReal (‖inner ℂ (w.trialOut Jn hJ n t) g‖ ^ 2) ∂w.trialMeasure n

end CalibratedWindow
end ThermalCrystals.PhysicalBoundary
