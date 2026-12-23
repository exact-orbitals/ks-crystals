module

public import ThermalCrystals.CountCalibratedBlockTransport
public import ThermalCrystals.CountCalibratedTrace
public import ThermalCrystals.CountCalibratedInsideChart

/-! # The trial operator in block coordinates

The antisymmetric space is written in coordinates that separate, for each count `n`, the `n`
electrons in the ball from the others: `Jn n` is one set of `n` labels, and the block component is
`√C(N,n)` times the restriction to configurations whose inside labels are `Jn n`. A term of the
trial is given by a set of at least two inside labels, a Gibbs level, an outcome `j` and an inside
list `y` with `p_j(y) > 0`. Its inside vector is the new determinant and its exterior vector is
`√(c_level p_j(y))` times the exterior column of the truncated eigenfunction at `y`.

`OpFormStatement` says that the trial operator is the mixture of these product vectors.
`TMarginalStatement` says that the postselected operator has the same exterior marginal. -/

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace ThermalCrystals.Interacting
open RegionBlocks Crowding BlockTransport ExteriorMarginal

/-! ### Block coordinates on representative blocks -/

section Blocks
variable (S : Lattice) (U : Set Cell) {N : ℕ} (Jn : Fin (N + 1) → Finset (Fin N))

/-- The one-electron positions and spins with position in `U`. -/
def spinRegion (U : Set Cell) : Set (Cell × Fin 2) := {x | x.1 ∈ U}

theorem measurableSet_spinRegion {U : Set Cell} (hU : MeasurableSet U) :
    MeasurableSet (spinRegion U) := measurable_fst hU

/-- The antisymmetric `L²` space of the inside labels of the block `Jn n`, on the region. -/
abbrev BlockIn (n : Fin (N + 1)) : Type :=
  asymL2 (Ins (Jn n)) ((spaceSpinMeasure S).restrict (spinRegion U))

/-- The antisymmetric `L²` space of the outside labels of the block `Jn n`, outside the region. -/
abbrev BlockOut (n : Fin (N + 1)) : Type :=
  asymL2 (Out (Jn n)) ((spaceSpinMeasure S).restrict (spinRegion U)ᶜ)

/-- `L²` of the block `Jn n`. -/
abbrev BlockProd (n : Fin (N + 1)) : Type :=
  Lp ℂ 2 ((insMeasure (spaceSpinMeasure S) (spinRegion U) (Jn n)).prod
    (outMeasure (spaceSpinMeasure S) (spinRegion U) (Jn n)))

/-- The block coordinates: `tens n` is the product of an inside and an exterior function, and `R
n` is `√C(N,n)` times the restriction to the block `Jn n`. -/
structure RegionBlockSpec (hU : MeasurableSet (spinRegion U))
    (api : BlockCoordinates (FermionSpace S N) (BlockIn S U Jn) (BlockOut S U Jn) (BlockProd S U Jn)) :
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

/-! ### One set of inside labels -/

/-- The ball of radius `t` outside which the electrons are not changed. -/
abbrev core : Set Cell := torusBall w.D.S w.D.z w.D.t

/-- The sets of at least two inside labels. -/
abbrev Placement : Type := CrowdedLabels (M.q * w.D.l ^ 3) 2

/-- The probability `p_j(y)` of the outcome `j` at the inside list `y`. -/
def outcomeWeight (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : ℝ :=
  Classical.choose (w.banks (placementChart I) d.hu d.ub) j y

/-- The occupied orbitals of the outcome `j` at the inside list `y`. -/
def outcomeRows (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : Fin (innerCount I.val - 2 + 2) → C(Cell, ℝ) :=
  maskRows j.2 (fun i => Classical.choose (Classical.choose_spec
    (w.banks (placementChart I) d.hu d.ub)) j.1 i y)

/-- The new inside determinant of the outcome `j` at the inside list `y`, with the spins of `y`.
-/
def insideWave (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : SectorConfig (innerCount I.val - 2 + 2) → ℂ :=
  fun z => (fixedSpinTrial (fun i => (y i).2) (boxSlater (fun i => w.outcomeRows I j y i)) z : ℂ)

/-- A trial vector is the weighted antisymmetric extension of the inside determinant and the
exterior column of the truncated eigenfunction. -/
theorem trialVector_eq (I : w.Placement) (level : ℕ) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) :
    (w.banks (placementChart I) d.hu d.ub).ket w.D.cutoff w.D.cutoff_le level j y =
      toL2 w.D.S (fun x => (Real.sqrt (w.outcomeWeight I j y) : ℂ) *
        chamberWaveExtension w.D.S (placementChart I) w.core (w.D.level level) y
          (w.insideWave I j y) x) := rfl

/-- The inside determinant as an `L²` vector. -/
def insideKet (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2))
    (y : SectorConfig (innerCount I.val - 2 + 2)) : SpaceSpinL2 w.D.S (innerCount I.val - 2 + 2) :=
  toL2 w.D.S (w.insideWave I j y)

/-- The exterior column of the truncated eigenfunction at the inside list `y`, as an `L²` vector. -/
def columnKet (I : w.Placement) (level : ℕ) (y : SectorConfig (innerCount I.val - 2 + 2)) :
    SpaceSpinL2 w.D.S (outerCount I.val) :=
  toL2 w.D.S (chamberColumn w.D.S (placementChart I) w.core (w.D.level level) y)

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
  toL2_eq_of_ae w.D.S (w.insideWave_memLp I j y).coeFn_toLp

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

/-! ### The mixing measure and the two families of vectors -/

/-- The inside lists at which the outcome `j` has positive probability. -/
def activeLists (I : w.Placement) (j : WindowOutcome (innerCount I.val - 2 + 2)) :
    Set (SectorConfig (innerCount I.val - 2 + 2)) := {y | 0 < w.outcomeWeight I j y}

/-- The number of inside labels. -/
def count (I : w.Placement) : Fin (w.D.N + 1) :=
  ⟨innerCount I.val, Nat.lt_succ_of_le
    (by simpa using Fintype.card_subtype_le (fun k : Fin w.D.N => k ∈ I.val))⟩

/-- The discrete index of the mixture at count `n`: a set of `n` inside labels, a Gibbs level and
an outcome. -/
abbrev TrialIndex (n : Fin (w.D.N + 1)) : Type :=
  Σ I : {I : w.Placement // w.count I = n}, ℕ × WindowOutcome (innerCount I.1.val - 2 + 2)

/-- A point of the mixture at count `n`: an index and an inside list at which the outcome has
positive probability. -/
abbrev TrialPoint (n : Fin (w.D.N + 1)) : Type :=
  Σ i : w.TrialIndex n, w.activeLists i.1.1 i.2.2

/-- The mixing measure at count `n`: the measure of the inside list, summed over the index. -/
def trialMeasure (n : Fin (w.D.N + 1)) : Measure (w.TrialPoint n) :=
  sigmaSum fun i : w.TrialIndex n =>
    (fermionConfigMeasure w.D.S (innerCount i.1.1.val - 2 + 2)).comap
      (Subtype.val : w.activeLists i.1.1 i.2.2 → SectorConfig (innerCount i.1.1.val - 2 + 2))

theorem count_val (I : w.Placement) : (w.count I : ℕ) = I.val.card := by
  simp only [count, innerCount]
  convert Fintype.card_coe I.val

variable (Jn : Fin (w.D.N + 1) → Finset (Fin w.D.N)) (hJ : ∀ n, (Jn n).card = n)

/-- A bijection from the inside electrons of the chart of `I` to the labels in `Jn n`. -/
def relabelIn {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) :
    Fin (innerCount I.val - 2 + 2) ≃ Ins (Jn n) :=
  (Fintype.equivFinOfCardEq (by
    subst h
    rw [Fintype.card_coe, hJ]
    exact (Nat.sub_add_cancel I.property.1).symm)).symm

/-- A bijection from the outside electrons of the chart of `I` to the labels not in `Jn n`. -/
def relabelOut {n : Fin (w.D.N + 1)} (I : w.Placement) (h : w.count I = n) :
    Fin (outerCount I.val) ≃ Out (Jn n) :=
  (Fintype.equivFinOfCardEq (by
    subst h
    rw [card_not_mem, hJ, w.count_val]
    exact (card_not_mem I.val).symm)).symm

/-- **The inside vectors**: the new determinant, restricted to the ball and relabelled to the
block `Jn n`. -/
def trialIn (n : Fin (w.D.N + 1)) (t : w.TrialPoint n) : BlockIn w.D.S w.core Jn n :=
  ⟨cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core) (w.relabelIn Jn hJ t.1.1.1 t.1.1.2)
      (w.insideKet t.1.1.1 t.1.2.2 t.2.1),
    cutPull_mem_asymL2 _ _ _ (w.insideKet_mem_asym _ _ _)⟩

/-- **The exterior vectors**: `√(c_level p_j(y))` times the exterior column of the truncated
eigenfunction at `y`, restricted to the outside of the ball and relabelled to the block `Jn n`.
The orthogonal projection onto the antisymmetric space is the identity for almost every `y`. -/
def trialOut (n : Fin (w.D.N + 1)) (t : w.TrialPoint n) : BlockOut w.D.S w.core Jn n :=
  (Real.sqrt (canonicalGibbs w.D.B.levels t.1.2.1 * w.outcomeWeight t.1.1.1 t.1.2.2 t.2.1) : ℂ) •
    (asymL2 (Out (Jn n))
      ((spaceSpinMeasure w.D.S).restrict (spinRegion w.core)ᶜ)).orthogonalProjectionOnto
      (cutPull (spaceSpinMeasure w.D.S) (spinRegion w.core)ᶜ (w.relabelOut Jn hJ t.1.1.1 t.1.1.2)
        (w.columnKet t.1.1.1 t.1.2.1 t.2.1))

/-! ### The two identities -/

/-- The quadratic form of the trial operator is the sum over `n` of the integrals of the squared
overlaps with the product vectors. -/
def OpFormStatement
    (api : BlockCoordinates (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn)) : Prop :=
  ∀ x ∈ FermionSpace w.D.S w.D.N, ENNReal.ofReal (inner ℂ x (w.op x)).re =
    ∑ n, ∫⁻ t, ENNReal.ofReal (‖inner ℂ
      (api.tens n (w.trialIn Jn hJ n t) (w.trialOut Jn hJ n t)) (api.R n x)‖ ^ 2) ∂w.trialMeasure n

/-- The exterior marginal of the postselected operator is the integral of the squared overlaps
with the exterior vectors, divided by `p`. -/
def TMarginalStatement
    (api : BlockCoordinates (FermionSpace w.D.S w.D.N) (BlockIn w.D.S w.core Jn) (BlockOut w.D.S w.core Jn)
      (BlockProd w.D.S w.core Jn)) : Prop :=
  ∀ (n : Fin (w.D.N + 1)) {κ : Type} [Countable κ] (ψ : HilbertBasis κ ℂ (BlockIn w.D.S w.core Jn n))
    (g : BlockOut w.D.S w.core Jn n),
    (∑' k, ENNReal.ofReal (inner ℂ (api.B n (api.tens n (ψ k) g))
      (w.D.T (api.B n (api.tens n (ψ k) g)))).re) =
      ENNReal.ofReal w.D.p⁻¹ *
        ∫⁻ t, ENNReal.ofReal (‖inner ℂ (w.trialOut Jn hJ n t) g‖ ^ 2) ∂w.trialMeasure n

end CalibratedWindow
end ThermalCrystals.Interacting
