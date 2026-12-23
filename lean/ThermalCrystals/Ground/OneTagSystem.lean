module

public import ThermalCrystals.Ground.OneTagEnergy
public import ThermalCrystals.Ground.OneTagPotential
public import ThermalCrystals.Ground.OneHoleJetLiftRow
public import ThermalCrystals.Ground.OneHoleJetTailWeightReps
public import ThermalCrystals.Ground.OneHoleForm
public import ThermalCrystals.Ground.OneHoleChartWeightedMass
public import ThermalCrystals.Ground.OneHoleJetTop
public import ThermalCrystals.Ground.TailSystem

/-! # The one-tag column is a two-tag system without a drift

Near a tag the column of a ground ensemble, extended by a constant in the position of a second tag,
satisfies the hypotheses of the general theorem on the tails of a column, with bounds that do not
depend on the cell (`exists_one_tag_system`). -/

@[expose] public noncomputable section
open MeasureTheory Set Metric Filter
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity ColumnRegularity

/-- A function of the first tag on a product of balls. -/
theorem SquareBound.comp_tagX {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : Phys → H} {r s C : ℝ} (hC : 0 ≤ C)
    (meas : AEStronglyMeasurable f (volume.restrict (ball (0 : Phys) r)))
    (mass : ∫⁻ x in ball (0 : Phys) r, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal C) :
    SquareBound (tagBall r s) (Real.sqrt (C * (volume (ball (0 : Phys) s)).toReal))
      fun z => f (tagX z) := by
  have chart : tagBall r s = jointTagCoords ⁻¹' (ball (0 : Phys) r ×ˢ ball (0 : Phys) s) := by
    ext z
    simp only [mem_preimage, mem_prod, mem_ball_zero_iff]
    exact Iff.rfl
  have preserving := jointTagCoords_preserving.restrict_preimage
    (measurableSet_ball.prod measurableSet_ball :
      MeasurableSet (ball (0 : Phys) r ×ˢ ball (0 : Phys) s))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← chart] at preserving
  have pair : AEStronglyMeasurable (fun p : Phys × Phys => f p.1)
    ((volume.restrict (ball (0 : Phys) r)).prod (volume.restrict (ball (0 : Phys) s))) :=
    meas.comp_fst
  refine squareBound_iff.mpr ⟨Real.sqrt_nonneg _, pair.comp_measurePreserving preserving, ?_⟩
  have total : ∫⁻ z in tagBall r s, ‖f (tagX z)‖ₑ ^ 2 =
      (∫⁻ x in ball (0 : Phys) r, ‖f x‖ₑ ^ 2) * volume (ball (0 : Phys) s) := by
    have h := lintegral_prod_mul (μ := volume.restrict (ball (0 : Phys) r))
      (ν := volume.restrict (ball (0 : Phys) s)) (f := fun x => ‖f x‖ₑ ^ 2) (g := fun _ => 1)
      (meas.eNorm.pow_const 2) aemeasurable_const
    simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] at h
    rw [← h, ← preserving.lintegral_comp_emb
      jointTagCoords.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    rfl
  rw [total, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul hC,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  exact mul_le_mul_left mass _

/-- A column of one tag as a two-tag system without a drift, for a chain of `L` masks. Under the
last mask `T` it agrees with `U`; under the first mask its square norm is at most `B`. -/
structure OneTagSystem {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (I : F →L[ℝ] H) (T : H →L[ℝ] H) (U : Phys → H) (Z : ℝ) (L N : ℕ) (r κ C₁ C B : ℝ) where
  inner : H →L[ℝ] H
  chain : ℕ → H →L[ℝ] H
  column : energyGraph 6 I
  system : TwoTagSystem I inner chain L N r r C₁ C κ 0 Z column
  last : chain L = T
  read : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
    T (energyValue I column z) = T (U (tagX z))
  mass : SquareBound (tagBall r r) B fun z => chain 0 (energyValue I column z)

/-- The data at one cell from the values of the column in the position of the first tag. -/
theorem OneTagSystem.of_column {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {I : F →L[ℝ] H} {T : H →L[ℝ] H} {U : Phys → H} {Z r κ C₁ C m : ℝ} {L N : ℕ} {inner : H →L[ℝ] H}
    {chain : ℕ → H →L[ℝ] H} {w : energyGraph 6 I}
    (system : TwoTagSystem I inner chain L N r r C₁ C κ 0 Z w) (u : Column 3 H)
    (value : ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
      energyValue I w z = u (tagX z)) (last : chain L = T)
    (read : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r → T (u x) = T (U x)) (hm : 0 ≤ m)
    (mass : ∫⁻ x in ball (0 : Phys) r, ‖chain 0 (u x)‖ₑ ^ 2 ≤ ENNReal.ofReal m) :
    Nonempty (OneTagSystem I T U Z L N r κ C₁ C
      (Real.sqrt (m * (volume (ball (0 : Phys) r)).toReal))) := by
  refine ⟨⟨inner, chain, w, system, last, ?_, ?_⟩⟩
  · filter_upwards [value, tagX_quasiMeasurePreserving.ae read] with z h₁ h₂ hz
    rw [h₁ hz, h₂ (mem_ball_zero_iff.mpr hz.1)]
  · refine (SquareBound.comp_tagX hm ((chain 0).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u).restrict) mass).congr ?_
    filter_upwards [ae_restrict_mem (isOpen_tagBall r r).measurableSet, ae_restrict_of_ae value]
      with z hz h
    rw [h hz]

namespace GroundCell

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (E : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "n" => spectators M l

section Ladder

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c : Phys) (r_obs δ : ℝ)

/-- The weighted masks of a chain of `L` steps: the width of the hole doubles and the weight loses
one power. The last mask has the power `m`. -/
def oneTagLadder (L m j : ℕ) : ColumnSpace S n →L[ℝ] ColumnSpace S n :=
  symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs (2 ^ j * δ / l) ((L : ℝ) - j + m))

theorem oneTagLadder_succ (L m j : ℕ) : E.oneTagLadder η hη c r_obs δ L m (j + 1) =
    symbolColumnMult S
      (E.oneTagWeightedMask η hη c r_obs (2 * (2 ^ j * δ) / l) ((L : ℝ) - (j + 1 : ℕ) + m)) := by
  rw [oneTagLadder, pow_succ', mul_assoc]

theorem oneTagLadder_last (L m : ℕ) : E.oneTagLadder η hη c r_obs δ L m L =
    symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs (2 ^ L * δ / l) m) := by
  rw [oneTagLadder, sub_self, zero_add]

theorem oneTagLadder_eq (L m j : ℕ) : E.oneTagLadder η hη c r_obs δ L m j =
    symbolColumnMult S
      (E.oneTagWeightedMask η hη c r_obs (2 ^ j * δ / l) ((L : ℝ) - (j + 1 : ℕ) + m + 1)) := by
  rw [oneTagLadder, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

end Ladder

section Cell

attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance] GraphTransport.graphInner

variable {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile} {c : Phys} {r_obs δ a C r : ℝ}
  {N : ℕ} {gr : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green} {shift : ℝ}
  (Q : E.OneHoleShiftedExteriorForm gr (reducePosition (Λ.supercell l hl) c) (δ / 4 / l) shift)
  {F : Phys → C(OneHoleExterior M l hl c (δ / 8), ℝ)}

/-- The masked column meets the increment of the potential only on the exterior. -/
private theorem increment_mask (hδ : 0 < δ) {x : Phys}
    (value : ∀ q, F x q = E.oneHoleIncrementRep η hη c x q.val) (v : ColumnSpace S n) :
    exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8) le_rfl) (F x)
        (oneHoleSmoothMask S n (reducePosition S c) (δ / 4 / l) v) =
      columnMult S (E.oneHoleIncrementRep η hη c x)
        (oneHoleSmoothMask S n (reducePosition S c) (δ / 4 / l) v) := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  rw [oneHoleSmoothMask_eq_columnMult, exteriorSymbolMult_apply, symbolColumnMult_apply, ← columnMult_symbol_mul,
    ← columnMult_symbol_mul]
  congr 1
  ext q
  have plateau := oneHoleSmoothRep_mul_of_scale (reducePosition S c)
    (show 0 < δ / 8 / (l : ℝ) by positivity)
    (show 2 * (δ / 8 / (l : ℝ)) ≤ δ / 4 / l by ring_nf; rfl) n q
  rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply]
  by_cases h : q ∈ OneHoleExterior M l hl c (δ / 8)
  · rw [zeroExtension_of_mem _ _ h, value ⟨q, h⟩]
    linear_combination E.oneHoleIncrementRep η hη c x q * plateau
  · rw [zeroExtension_of_notMem _ _ h, oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8)
      (show δ / 8 / (l : ℝ) ≤ δ / 4 / l by gcongr; norm_num) q h, zero_mul, mul_zero]

/-- A form vector fixed by the mask of width `δ / 2` is a test of the row. -/
private theorem test_of_fixed (hδ : 0 < δ) (f : Q.Carrier)
    (fixed : symbolColumnMult S (oneHoleSmoothRep (reducePosition S c) (δ / 2 / l) n) (Q.evaluation f) =
      Q.evaluation f) :
    OneHoleLiftTest (reducePosition S c) (δ / 2 / l) (δ / 4 / l) (Q.evaluation f) := by
  have hw : (0:ℝ) < δ / 2 / l := by
    have : (0:ℝ) < l := Nat.cast_pos.mpr hl
    positivity
  have domain : OneHoleFormDomain (reducePosition S c) (δ / 4 / l) (Q.evaluation f) := by
    have h : Q.evaluation f ∈ range Q.evaluation := mem_range_self f
    rwa [Q.range_eq] at h
  have fixed' : oneHoleSmoothMask S n (reducePosition S c) (δ / 2 / l) (Q.evaluation f) =
      Q.evaluation f := by
    rw [oneHoleSmoothMask_eq_columnMult, ← symbolColumnMult_apply, fixed]
  refine ⟨{ domain with exterior := ?_ }, Q.evaluation f, domain, by rw [fixed', fixed']⟩
  have h := oneHoleSmoothMask_exterior S n (reducePosition S c) hw (Q.evaluation f)
  rwa [fixed'] at h

/-- The row in the position of one tag gives the column equation without a drift. -/
theorem exists_oneTag_equation [TopologicalSpace.SeparableSpace (ColumnSpace S n)] (hδ : 0 < δ)
    {Z κ R : ℝ} (hr : r ≤ R) (hra : r ≤ a)
    (value : ∀ x ∈ ball (0 : Phys) a, ∀ q, F x q = E.oneHoleIncrementRep η hη c x q.val)
    (u : Column 3 Q.Carrier) (du : Fin 3 → Column 3 (ColumnSpace S n))
    (A : Column 3 (ColumnSpace S n))
    (weak : HasHilbertWeakGradientN ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u)
      fun i => du i)
    (read : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 R →
      (Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x =
        oneHoleSmoothMask S n (reducePosition S c) (δ / 4 / l) (E.chartColumn c x))
    (act : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 R → A x =
      (κ : ℂ) • (Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x -
        columnMult S (E.oneHoleIncrementRep η hη c x)
          ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x))
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ f : Q.Carrier, OneHoleLiftTest (reducePosition S c) (δ / 2 / l) (δ / 4 / l) (Q.evaluation f) →
        inner ℝ (∫ x, φ x • u x) f + (1/2:ℝ) * inner ℝ (modeKinetic φ fun i => du i)
          (Q.evaluation.restrictScalars ℝ f) = inner ℝ (∫ x, φ x • (parentPrimaryPole Z
            ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u) + A) x)
              (Q.evaluation.restrictScalars ℝ f)) :
    ∃ w : energyGraph 6 (Q.evaluation.restrictScalars ℝ),
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r →
        energyValue (Q.evaluation.restrictScalars ℝ) w z =
          (Q.evaluation.restrictScalars ℝ).compLpL 2 volume u (tagX z)) ∧
      ColumnEquation (Q.evaluation.restrictScalars ℝ)
        (symbolColumnMult S (oneHoleSmoothRep (reducePosition S c) (δ / 2 / l) n)) (tagBall r r) κ 0
        (fun z => (Z / ‖tagX z‖) • energyValue (Q.evaluation.restrictScalars ℝ) w z +
          (-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8) le_rfl))
            (F (tagX z)) (energyValue (Q.evaluation.restrictScalars ℝ) w z)) w := by
  have act' : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r → A x =
      κ • (Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x +
        (-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8) le_rfl)) (F x)
          ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x) := by
    filter_upwards [read, act] with x h₁ h₂ hx
    have hxR := ball_subset_ball hr hx
    rw [h₂ hxR, h₁ hxR, _root_.neg_apply, _root_.neg_apply,
      E.increment_mask hδ (value _ (ball_subset_ball hra hx)), ← sub_eq_add_neg]
    rfl
  exact exists_column_equation (NormingFormRealization.evaluation_injective Q) _ u du
    A _ weak act' fun φ sm cp sub f fixed => ((congrArg (fun t => _ + (1/2:ℝ) * t)
      (same_real_inner InnerProductSpace.complexToReal L2.innerProductSpace _ _)).trans
        (law φ sm cp (sub.trans (ball_subset_ball hr)) f (E.test_of_fixed Q hδ f fixed))).trans
          (same_real_inner L2.innerProductSpace InnerProductSpace.complexToReal _ _)

/-- The hypotheses on the masks and on the potential hold for the one-tag column at one cell
size. -/
def oneTagSystem (hδ : 0 < δ) (hC : 0 ≤ C) {C₁ : ℝ} (hC₁ : 1 ≤ C₁)
    (jets : E.OneTagJets η c r_obs a C N F) (hra : r ≤ a) (L m : ℕ)
    (cost : ∀ j < L, ∀ q : SectorConfig n,
      (∑ i, ∑ k, ((E.oneTagWeightedMaskFirst η hη c r_obs (2 * (2 ^ j * δ) / l)
        ((L : ℝ) - (j + 1 : ℕ) + m)).d i k q) ^ 2) ≤ C₁ ^ 2 *
          (E.oneTagWeightedMask η hη c r_obs (2 ^ j * δ / l) ((L : ℝ) - (j + 1 : ℕ) + m + 1) q) ^ 2)
    {κ Z B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ x ∈ ball (0 : Phys) a,
      ‖(-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8) le_rfl) (F x) :
        ColumnSpace S n →L[ℝ] ColumnSpace S n)‖ ≤ B)
    {w : energyGraph 6 (Q.evaluation.restrictScalars ℝ)}
    (equation : ColumnEquation (Q.evaluation.restrictScalars ℝ)
      (symbolColumnMult S (oneHoleSmoothRep (reducePosition S c) (δ / 2 / l) n)) (tagBall r r) κ 0
      (fun z => (Z / ‖tagX z‖) • energyValue (Q.evaluation.restrictScalars ℝ) w z +
        (-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8) le_rfl))
          (F (tagX z)) (energyValue (Q.evaluation.restrictScalars ℝ) w z)) w) :
    TwoTagSystem (Q.evaluation.restrictScalars ℝ)
      (symbolColumnMult S (oneHoleSmoothRep (reducePosition S c) (δ / 2 / l) n))
      (E.oneTagLadder η hη c r_obs δ L m) L N r r C₁ C κ 0 Z w :=
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have one (j : ℕ) : δ ≤ 2 ^ j * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
  have start (j : ℕ) : δ / 8 / l ≤ 2 ^ j * δ / l := by
    gcongr
    linarith [one j]
  have wide (j : ℕ) : 2 * (2 ^ j * δ / l) ≤ 2 * (2 ^ j * δ) / l := (mul_div_assoc _ _ _).ge
  have deep (j : ℕ) : 2 * (δ / 8 / l) ≤ 2 * (2 ^ j * δ) / l :=
    (mul_le_mul_of_nonneg_left (start j) zero_le_two).trans (wide j)
  have ext (j : ℕ) : δ / 8 / l ≤ 2 * (2 ^ j * δ) / l :=
    (le_mul_of_one_le_left (by positivity) one_le_two).trans (deep j)
  have near (z : Euclid 6) (hz : z ∈ tagBall r r) : tagX z ∈ ball (0 : Phys) a :=
    mem_ball_zero_iff.mpr (hz.1.trans_le hra)
  { regularField := fun z =>
      (-exteriorSymbolMult S (oneTagMask_eq_zero (M := M) c (by positivity : 0 < δ / 8) le_rfl))
        (F (tagX z))
    regularFamily := fun j b z =>
      (-exteriorSymbolMult S (E.oneTagWeightedMask_eq_zero η hη c r_obs (by positivity : 0 < δ / 8) (ext j) (-1)))
        (wordDerivative (fun i => tagX (EuclideanSpace.single i (1:ℝ))) F b.toList (tagX z))
    size := B
    size_nonneg := hB
    injective := NormingFormRealization.evaluation_injective Q
    contractive := fun f => (Q.evaluation.le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
    mask := fun j hj => by
      rw [E.oneTagLadder_succ, E.oneTagLadder_eq]
      refine E.oneTagStep η hη c r_obs Q (by positivity) ?_ (by positivity) (wide j) hC₁
        (cost j hj)
      calc 2 * (δ / 2 / (l : ℝ)) = δ / l := by ring
        _ ≤ 2 * (2 ^ j * δ) / l := by
          gcongr
          linarith [one j]
    regular := fun j _ => jets.family E hη hC (by positivity) hra (deep j)
    regular_mask := fun j _ z _ f => by
      rw [E.oneTagLadder_succ, E.oneTagLadder_eq, Multiset.toList_zero, wordDerivative]
      exact E.oneTagWeightedMask_potential hη (by positivity) (start j) (wide j) _ (ext j) _ f
    regular_cont := jets.continuousOn E (by positivity) hra
    regular_bound := fun z hz => bound _ (near z hz)
    equation := equation }

/-- The weighted chart mass bounds the squared norm under the first mask of the chain. -/
theorem enorm_oneTagLadder_zero_le (hδ : 0 < δ) {μ : ℝ} (hμ : 0 < μ) (small : 2 * μ ≤ δ) (L m : ℕ)
    (f : ColumnSpace S n) :
    ‖E.oneTagLadder η hη c r_obs δ L m 0
        (oneHoleSmoothMask S n (reducePosition S c) (δ / 4 / l) f)‖ₑ ^ 2 ≤
      ∫⁻ p, ENNReal.ofReal (E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * (L + m)) *
        oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2 * (L + m))) * ENNReal.ofReal
          (‖oneHoleSmoothMask S n (reducePosition S c) (μ / l) f p‖ ^ 2) ∂(columnMeasure S n) := by
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have move {v : ℝ} (hv : 0 < v) (h : 2 * v ≤ δ) :
      E.oneTagLadder η hη c r_obs δ L m 0 (oneHoleSmoothMask S n (reducePosition S c) (v / l) f) =
        columnMult S (E.oneTagWeightedMask η hη c r_obs (δ / l) ((L : ℝ) + m)) f := by
    have e : 2 * (v / l) ≤ δ / l := by
      rw [← mul_div_assoc]
      gcongr
    rw [oneTagLadder, symbolColumnMult_apply, oneHoleSmoothMask_eq_columnMult, ← columnMult_symbol_mul,
      ← E.oneTagWeightedMask_zero η hη c r_obs, pow_zero, one_mul, Nat.cast_zero, sub_zero,
      E.oneTagWeightedMask_mul η hη c r_obs (by positivity) e, add_zero]
  rw [move (by positivity) (by linarith), ← move hμ small, oneTagLadder, symbolColumnMult_apply,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_columnMult_sq]
  refine lintegral_mono fun p => ?_
  set A := E.oneHoleFieldFn η c r_obs fun i => (p.2.2 i).1
  set G := oneHoleCountFn M l hl c fun i => (p.2.2 i).1
  have hA : 0 ≤ A := zero_le_one.trans (E.one_le_oneHoleFieldFn η c r_obs _)
  have hG : 0 ≤ G := zero_le_one.trans (one_le_oneHoleCountFn (hl := hl) c _)
  have value : E.oneTagWeightedMask η hη c r_obs (2 ^ 0 * δ / l) ((L:ℝ) - (0:ℕ) + m) p.2.2 =
      oneHoleSmoothRep (reducePosition S c) (2 ^ 0 * δ / l) n p.2.2 * (A ^ (L + m) * G ^ (L + m)) := by
    rw [oneTagWeightedMask_apply, oneHoleWeightRep_apply, Nat.cast_zero, sub_zero, ← Nat.cast_add,
      Real.rpow_natCast, Real.rpow_natCast]
  have J0 : 0 ≤ oneHoleSmoothRep (reducePosition S c) (2 ^ 0 * δ / l) n p.2.2 :=
    oneHoleSmoothSymbol_nonneg _ _ n (0, 0, p.2.2)
  have J1 := oneHoleSmoothRep_le_one (reducePosition S c) (2 ^ 0 * δ / l) n p.2.2
  have e : (A ^ (L + m) * G ^ (L + m)) ^ 2 = A ^ (2 * (L + m)) * G ^ (2 * (L + m)) := by ring
  rw [← ENNReal.ofReal_mul (by positivity), value, mul_pow, e]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ J0 J1)) (sq_nonneg _))

/-- The one-tag column at one cell, from the row and from the bounds of the potential, of
the masks and of the starting mass. -/
private theorem nonempty_oneTagSystem [TopologicalSpace.SeparableSpace (ColumnSpace S n)]
    (hδ : 0 < δ) (hC : 0 ≤ C) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) (jets : E.OneTagJets η c r_obs a C N F)
    {κ κ₀ Z R μ B₀ W : ℝ} (hκ : κ₀ = κ) (L m : ℕ) (hW : 2 ^ L * δ = W) (hr : r ≤ R) (hra : r ≤ a)
    (value : ∀ x ∈ ball (0 : Phys) a, ∀ q, F x q = E.oneHoleIncrementRep η hη c x q.val)
    (cost : ∀ j < L, ∀ q : SectorConfig n,
      (∑ i, ∑ k, ((E.oneTagWeightedMaskFirst η hη c r_obs (2 * (2 ^ j * δ) / l)
        ((L : ℝ) - (j + 1 : ℕ) + m)).d i k q) ^ 2) ≤ C₁ ^ 2 *
          (E.oneTagWeightedMask η hη c r_obs (2 ^ j * δ / l) ((L : ℝ) - (j + 1 : ℕ) + m + 1) q) ^ 2)
    (hμ : 0 < μ) (small : 2 * μ ≤ δ) (hB₀ : 0 ≤ B₀)
    (mass : ∫⁻ x in ball (0 : Phys) r, ∫⁻ p, ENNReal.ofReal
      (E.oneHoleFieldFn η c r_obs (fun i => (p.2.2 i).1) ^ (2 * (L + m)) *
        oneHoleCountFn M l hl c (fun i => (p.2.2 i).1) ^ (2 * (L + m))) * ENNReal.ofReal
          (‖oneHoleSmoothMask S n (reducePosition S c) (μ / l) (E.chartColumn c x) p‖ ^ 2)
            ∂(columnMeasure S n) ≤ ENNReal.ofReal B₀)
    (u : Column 3 Q.Carrier) (du : Fin 3 → Column 3 (ColumnSpace S n))
    (A : Column 3 (ColumnSpace S n))
    (weak : HasHilbertWeakGradientN ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u)
      fun i => du i)
    (read : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 R →
      (Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x =
        oneHoleSmoothMask S n (reducePosition S c) (δ / 4 / l) (E.chartColumn c x))
    (act : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 R → A x =
      (κ₀ : ℂ) • (Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x -
        columnMult S (E.oneHoleIncrementRep η hη c x)
          ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x))
    (law : ∀ φ : Phys → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 R →
      ∀ f : Q.Carrier, OneHoleLiftTest (reducePosition S c) (δ / 2 / l) (δ / 4 / l) (Q.evaluation f) →
        inner ℝ (∫ x, φ x • u x) f + (1/2:ℝ) * inner ℝ (modeKinetic φ fun i => du i)
          (Q.evaluation.restrictScalars ℝ f) = inner ℝ (∫ x, φ x • (parentPrimaryPole Z
            ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u) + A) x)
              (Q.evaluation.restrictScalars ℝ f)) :
    Nonempty (OneTagSystem (Q.evaluation.restrictScalars ℝ)
      (symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs (W / l) m)) (E.chartColumn c) Z L N r κ C₁ C
        (Real.sqrt (B₀ * (volume (ball (0 : Phys) r)).toReal))) := by
  subst hκ hW
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have one : δ ≤ 2 ^ L * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
  have wide : 2 * (δ / 4 / l) ≤ 2 ^ L * δ / l := by
    calc 2 * (δ / 4 / (l : ℝ)) = δ / 2 / l := by ring
      _ ≤ 2 ^ L * δ / l := by
        gcongr
        linarith
  have last : ∀ᵐ x ∂(volume : Measure Phys), x ∈ ball 0 r →
      symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs (2 ^ L * δ / l) m)
        ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x) =
          symbolColumnMult S (E.oneTagWeightedMask η hη c r_obs (2 ^ L * δ / l) m) (E.chartColumn c x) := by
    filter_upwards [read] with x h hx
    rw [h (ball_subset_ball hr hx)]
    exact E.oneTagWeightedMask_absorb η hη c r_obs (by positivity) wide _ _
  have start : ∫⁻ x in ball (0 : Phys) r, ‖E.oneTagLadder η hη c r_obs δ L m 0
      ((Q.evaluation.restrictScalars ℝ).compLpL 2 volume u x)‖ₑ ^ 2 ≤ ENNReal.ofReal B₀ := by
    refine (setLIntegral_mono_ae' measurableSet_ball ?_).trans mass
    filter_upwards [read] with x h hx
    rw [h (ball_subset_ball hr hx)]
    exact E.enorm_oneTagLadder_zero_le hδ hμ small L m _
  exact (E.exists_oneTag_equation Q hδ hr hra value u du A weak read act law).elim fun w sol =>
    (jets.exists_bound E hη hC (by positivity)).elim fun B size => OneTagSystem.of_column
      (E.oneTagSystem Q hδ hC hC₁ jets hra L m cost size.1 size.2 sol.2) _ sol.1
        (E.oneTagLadder_last η hη c r_obs δ L m) last hB₀ start

end Cell

end GroundCell

section Uniform

attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance] GraphTransport.graphInner

theorem norm_toCoordCLM_pos (Λ : Lattice) : 0 < ‖toCoordCLM Λ‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have e : toCoord Λ (fromCoord Λ fun _ => 1) = 0 :=
    congrArg (fun f : Phys →L[ℝ] (Fin 3 → ℝ) => f (fromCoord Λ fun _ => 1)) h
  rw [toCoord_fromCoord] at e
  exact one_ne_zero (congrFun e 0)

/-- **The one-tag column is a two-tag system without a drift**, for a last mask with the weight
`(𝔐 𝔖) ^ m`. The observation data and the starting mass are given at a small width; the radius and
the bounds do not depend on the cell. -/
theorem exists_weighted_one_tag_system {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (L N m : ℕ) {η : NeutralSmear} {r_obs ρ μ : ℝ}
    (hη : GreenSmear ρ η.profile) (hr : 0 < r_obs)
    (fit : ‖toCoordCLM Λ‖ * (r_obs + 2 * ρ) < δ / 2 ^ L / 8) (clear : r_obs + 2 * ρ ≤ 4 * ρ_c)
    (hμ : 0 < μ) (small : 2 * μ ≤ δ / 2 ^ L) (moments : oneHoleChartMoments M c μ r_obs η) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ r ≤ ρ_c ∧ ∃ κ C₁ C B C_H : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ C_H ∧ ∃ L₀ : ℕ,
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
        ∃ (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (width shift : ℝ)
          (Q : E.OneHoleShiftedExteriorForm green (reducePosition (Λ.supercell l hl) c) width shift),
          0 ≤ shift ∧ shift ≤ C_H ∧ Nonempty (OneTagSystem (Q.evaluation.restrictScalars ℝ)
            (symbolColumnMult (Λ.supercell l hl) (E.oneTagWeightedMask η hη c r_obs (δ / l) m))
              (E.chartColumn c) Z L N r κ C₁ C B) := by
  set D := δ / 2 ^ L with hD
  have D0 : 0 < D := by positivity
  obtain ⟨L₁, jets⟩ := exists_oneTag_increment M c hc (by positivity : 0 < D / 8) η hη hr fit clear
  obtain ⟨C, hC, jets⟩ := jets N
  obtain ⟨R, L₂, hR, -, -, row⟩ := oneHole_lift_row_half M c hc D0 η hη hr
    (fit.trans (by linarith)) clear
  obtain ⟨C₁, hC₁, L₃, first⟩ := exists_oneTagWeightedMask_first_le M η hη r_obs ((L : ℝ) + m) D0
  set r := min (min 1 ρ_c) (min R (r_obs / 8)) with hr_def
  have r0 : 0 < r := lt_min (lt_min one_pos hc.radius_pos) (lt_min hR (by positivity))
  obtain ⟨m₀, L₄, hm₀, mass⟩ := moments (L + m) (L + m) r
  obtain ⟨B₀, hB₀, L₅, nuclear⟩ := exists_oneHoleNuclearPart_zero_bound M c hc
  obtain ⟨s₀, L₆, hs₀, form⟩ := oneHole_shifted_form_realization M c (D / 4) (by positivity)
  refine ⟨r, r0, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans
    (min_le_right _ _), s₀ + B₀, C₁, C, Real.sqrt (m₀ * (volume (ball (0 : Phys) r)).toReal),
    s₀ + 2 * B₀, by linarith, hC, by linarith, L₁ + L₂ + L₃ + L₄ + L₅ + L₆, ?_⟩
  intro l hl large E
  obtain ⟨gr, -⟩ := E.exists_greenLocalRepresentative
  have near := abs_le.mp (nuclear l hl (by omega) E.cell.green_eq gr)
  set V := oneHoleNuclearPart M l hl gr (reducePosition (Λ.supercell l hl) c) 0
  obtain ⟨Q⟩ := form l hl (by omega) E gr (s₀ + B₀ - V) (by linarith [near.2])
  obtain ⟨F, smooth, value, bound⟩ := jets l hl (by omega) E gr
  refine ⟨gr, D / 4 / l, s₀ + B₀ - V, Q, by linarith [near.2], by linarith [near.1], ?_⟩
  refine (row l hl (by omega) E gr _ Q).elim fun u h => h.elim fun du h => h.elim fun A h => ?_
  have total : 2 ^ L * D = δ := by rw [hD]; field_simp
  refine E.nonempty_oneTagSystem Q D0 hC hC₁ ⟨smooth, bound⟩ (sub_add_cancel _ _) L m total
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) value
    (fun j hj q => ?_) hμ small hm₀ (mass l hl (by omega) E) u du A h.1 h.2.1 h.2.2.1 h.2.2.2
  have hL : ((j + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hj
  refine first l (by omega) hl E c _ ?_ _ (le_mul_of_one_le_left D0.le (one_le_pow₀ one_le_two)) q
  rw [abs_of_nonneg (add_nonneg (sub_nonneg.mpr hL) (Nat.cast_nonneg _))]
  linarith [(Nat.cast_nonneg (j + 1) : (0:ℝ) ≤ _)]

/-- The one-tag column as a two-tag system with a mask without a weight. -/
theorem exists_one_tag_system {Λ : Lattice} (M : NeutralMotif Λ) (c : Phys) {ρ_c Z δ : ℝ}
    (hc : OneHoleCentre M c ρ_c Z) (hδ : 0 < δ) (L N : ℕ) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ r ≤ ρ_c ∧ ∃ κ C₁ C B C_H : ℝ, 0 ≤ C₁ ∧ 0 ≤ C ∧ 0 ≤ C_H ∧ ∃ L₀ : ℕ,
      ∀ (l : ℕ) (hl : 1 ≤ l), L₀ ≤ l → ∀ E : GroundCell M l hl,
        ∃ (green : GreenLocalRepresentative (Λ.supercell l hl) E.cell.green) (width shift : ℝ)
          (Q : E.OneHoleShiftedExteriorForm green (reducePosition (Λ.supercell l hl) c) width shift),
          0 ≤ shift ∧ shift ≤ C_H ∧ Nonempty (OneTagSystem (Q.evaluation.restrictScalars ℝ)
            ((oneHoleSmoothMask (Λ.supercell l hl) (spectators M l) (reducePosition (Λ.supercell l hl) c)
              (δ / l)).restrictScalars ℝ) (E.chartColumn c) Z L N r κ C₁ C B) := by
  have T0 := norm_toCoordCLM_pos Λ
  have μ0 : 0 < min (δ / 2 ^ L / 8) (‖toCoordCLM Λ‖ * (4 * ρ_c)) :=
    lt_min (by positivity) (mul_pos T0 (mul_pos (by norm_num) hc.radius_pos))
  obtain ⟨r_obs, ρ, η, hr, hη, fit, moments⟩ := oneHole_chart_moments M c μ0
  have small : 2 * min (δ / 2 ^ L / 8) (‖toCoordCLM Λ‖ * (4 * ρ_c)) ≤ δ / 2 ^ L := by
    have h := min_le_left (δ / 2 ^ L / 8) (‖toCoordCLM Λ‖ * (4 * ρ_c))
    have h' : 0 < δ / 2 ^ L := by positivity
    linarith
  obtain ⟨r, r0, r1, rρ, κ, C₁, C, B, C_H, h₁, h₂, h₃, L₀, system⟩ :=
    exists_weighted_one_tag_system M c hc hδ L N 0 hη hr (fit.trans_le (min_le_left _ _))
      ((mul_lt_mul_iff_right₀ T0).mp (fit.trans_le (min_le_right _ _))).le μ0 small moments
  refine ⟨r, r0, r1, rρ, κ, C₁, C, B, C_H, h₁, h₂, h₃, L₀, fun l hl large E => ?_⟩
  obtain ⟨g, w, s, Q, s₁, s₂, sys⟩ := system l hl large E
  refine ⟨g, w, s, Q, s₁, s₂, ?_⟩
  rwa [Nat.cast_zero, E.symbolColumnMult_oneTagWeightedMask_zero] at sys

end Uniform

end ThermalCrystals.Ground
