module

public import ThermalCrystals.Ground.OneHoleJetRowInterior
public import ThermalCrystals.Ground.GaugedColumn
public import ThermalCrystals.Ground.TailDerivatives

/-! # The two-tag system of the ground-state column

The gauged column of a ground ensemble near two tags satisfies the hypotheses of the general theorem
on the tails of a column. -/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section
open MeasureTheory Filter Set Metric
open ThermalCrystals.Ground.ColumnRegularity
open scoped Topology InnerProductSpace ENNReal
namespace ThermalCrystals.Ground.LiftRegularity

private theorem column_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G u : Column 6 H) (g : Euclid 6 → H)
    (same : ∀ᵐ z ∂(volume : Measure (Euclid 6)), u z = 0 ∨ G z = g z) :
    ∫ z, inner ℝ (g z) (u z) = inner ℝ G u := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [same] with z h
  rcases h with h | h
  · rw [h, inner_zero_right, inner_zero_right]
  · rw [h]

section Source

attribute [local instance] InnerProductSpace.complexToReal
attribute [local instance] GraphTransport.graphInner

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace.SeparableSpace F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {I : F →L[ℝ] H} {N : H →L[ℝ] H}
  {ρ σ κ ζ Z size : ℝ} {w : energyGraph 6 I} {V : Euclid 6 → H →L[ℝ] H}

/-- The source with a pole and a bounded potential is a square integrable column. -/
private theorem exists_source_column (hsize : 0 ≤ size) (cont : ContinuousOn V (tagBall ρ σ))
    (bound : ∀ z ∈ tagBall ρ σ, ‖V z‖ ≤ size) (κ ζ Z : ℝ) (w : energyGraph 6 I) :
    ∃ G : Column 6 H, ∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall ρ σ →
      G z = (Z / ‖tagX z‖) • energyValue I w z + V z (energyValue I w z) +
        κ • energyValue I w z - ζ • ∑ k, (tagY z k / ‖tagY z‖) •
          energyGradient I (letterY k) w z := by
  have openU := isOpen_punctured ρ σ
  obtain ⟨B, pole⟩ := exists_pole_squareBound I w Z ρ σ
  have regular : SquareBound (punctured ρ σ) (size * ‖energyValue I w‖) fun z =>
      V z (energyValue I w z) := by
    refine (Lp.squareBound (energyValue I w)).of_norm_le hsize ?_ ?_
    · exact ((Lp.locallyL2 _).field openU
        (cont.mono inter_subset_left)).aestronglyMeasurable openU
    · filter_upwards [ae_restrict_mem openU.measurableSet] with z hz
      exact (V z).le_of_opNorm_le (bound z hz.1) _
  choose e he _ using fun k : Fin 3 =>
    twoTagTail_direction_bounded (d := 0) k (energyGradient I (letterY k) w)
  refine ⟨columnOn (punctured ρ σ) (fun z => (Z / ‖tagX z‖) • energyValue I w z +
    V z (energyValue I w z)) + κ • energyValue I w - ζ • ∑ k, e k, ?_⟩
  filter_upwards [ae_coeFn_tail_combination (κ := κ) (ζ := ζ) (columnOn (punctured ρ σ) fun z =>
    (Z / ‖tagX z‖) • energyValue I w z + V z (energyValue I w z)) (energyValue I w) e,
    columnOn_eq (pole.add regular) openU.measurableSet, ae_all_iff.mpr he,
    ae_ne_zero tagX_ne_zero] with z h₁ h₂ h₃ off hz
  rw [h₁, h₂ ⟨hz, off⟩]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => h₃ k))

/-- An equation tested against an integral, with a pole and a bounded potential in the source, is a
column equation. -/
theorem ColumnEquation.of_integral (hsize : 0 ≤ size) (cont : ContinuousOn V (tagBall ρ σ))
    (bound : ∀ z ∈ tagBall ρ σ, ‖V z‖ ≤ size)
    (test : ∀ θ : energyGraph 6 I, InteriorEnergyTest I (tagBall ρ σ) θ →
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), N (energyValue I θ z) = energyValue I θ z) →
      inner ℝ w θ = ∫ z, (inner ℂ ((Z / ‖tagX z‖) • energyValue I w z +
        V z (energyValue I w z) + κ • energyValue I w z -
          ζ • ∑ k, (tagY z k / ‖tagY z‖) • energyGradient I (letterY k) w z)
            (energyValue I θ z)).re) :
    ColumnEquation I N (tagBall ρ σ) κ ζ
      (fun z => (Z / ‖tagX z‖) • energyValue I w z + V z (energyValue I w z)) w := by
  obtain ⟨G, source⟩ := exists_source_column hsize cont bound κ ζ Z w
  refine ⟨G, source, fun θ inside fixed => (test θ inside fixed).trans ?_⟩
  obtain ⟨A, -, AU, zero⟩ := inside
  refine column_inner G _ _ ?_
  filter_upwards [source, zero] with z h₁ h₂
  by_cases hz : z ∈ tagBall ρ σ
  · exact .inr (h₁ hz)
  · exact .inl (h₂ fun h => hz (AU h))

end Source

end ThermalCrystals.Ground.LiftRegularity

namespace ThermalCrystals.Ground.GroundCell
open Interacting Transport SmoothMultiplier SpectatorSymbol LiftRegularity

variable {Λ : Lattice} {M : NeutralMotif Λ} {l : ℕ} {hl : 1 ≤ l} (Γ : GroundCell M l hl)
local notation "S" => Λ.supercell l hl
local notation "nₛ" => M.q * l ^ 3 - 2

section Weights

variable (η : NeutralSmear) {ρ : ℝ} (hη : GreenSmear ρ η.profile) (c R : Phys) (r_obs δ : ℝ)

/-- The weighted mask `J_i 𝔐^p 𝔖^q` for the charges at the two centres. -/
def tagWeightedMask (p q : ℝ) (i : ℕ) : Rep (M.q * l ^ 3 - 2) :=
  Γ.twoHoleWeightedMask η hη c R (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) c))
    (twoHoleSiteCharge M l hl (reducePosition (Λ.supercell l hl) R)) r_obs p q δ i

/-- The weighted masks of a chain of `L` successors that ends in `J_i 𝔐^p 𝔖^q`. -/
def tagLadder (p q : ℝ) (i L j : ℕ) : ColumnSpace' S nₛ →L[ℝ] ColumnSpace' S nₛ :=
  symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ (p + (L - j : ℕ)) (q + (L - j : ℕ)) (i + (L - j)))

/-- Successive weighted masks in the chain satisfy the successor identity. -/
theorem tagLadder_succ (p q : ℝ) (i : ℕ) {L j : ℕ} (h : j < L) :
    Γ.tagLadder η hη c R r_obs δ p q i L j = symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ
      (p + (L - (j + 1) : ℕ) + 1) (q + (L - (j + 1) : ℕ) + 1) (i + (L - (j + 1)) + 1)) := by
  have e : L - j = L - (j + 1) + 1 := by omega
  rw [tagLadder, e, Nat.cast_add, Nat.cast_one, ← add_assoc, ← add_assoc, ← add_assoc]

/-- The weighted mask vanishes where its exterior mask vanishes. -/
theorem tagWeightedMask_eq_zero (hδ : 0 < δ) (p q : ℝ) {i m : ℕ} (him : i ≤ m) :
    ∀ x ∉ HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ m), Γ.tagWeightedMask η hη c R r_obs δ
        p q i x = 0 := by
  intro x hx
  have le : (8 * δ) / (2:ℝ) ^ m ≤ (8 * δ) / (2:ℝ) ^ i :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two him)
  rw [tagWeightedMask, weightedMask_apply, twoHoleMaskRep_eq_zero c R (by positivity) le x hx, zero_mul]

/-- The successor mask dominates the weighted mask multiplied by the potential weight. -/
theorem tagWeightedMask_mul_weight_le (i : ℕ) (x : SectorConfig (M.q * l ^ 3 - 2)) :
    |Γ.tagWeightedMask η hη c R r_obs δ (-1) (-1) i x| * Γ.tagWeight η c R r_obs x ≤ 1 := by
  set Mf := Γ.twoHoleFieldFn η c R (twoHoleSiteCharge M l hl (reducePosition S c))
    (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs fun i => (x i).1 with hM
  set Sf := twoHoleCountFn (hl := hl) c R fun i => (x i).1 with hS
  have M1 : 0 < Mf := zero_lt_one.trans_le (Γ.one_le_twoHoleFieldFn η c R _ _ r_obs _)
  have S1 : 0 < Sf := zero_lt_one.trans_le (one_le_twoHoleCountMajorant l _ _ _)
  have value : Γ.tagWeightedMask η hη c R r_obs δ (-1) (-1) i x =
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) x *
        (Mf ^ (-1 : ℝ) * Sf ^ (-1 : ℝ)) := rfl
  have J0 := twoHoleMaskRep_nonneg (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ i) x
  have weight : Γ.tagWeight η c R r_obs x = Mf * Sf := rfl
  rw [value, weight, Real.rpow_neg_one, Real.rpow_neg_one, abs_of_nonneg (by positivity)]
  refine le_trans (le_of_eq ?_) (twoHoleMaskRep_le_one (M := M) (hl := hl) c R
    ((8 * δ) / (2:ℝ) ^ i) x)
  field_simp

private theorem norm_coordinate_le (i : Fin 6) :
    ‖jointTagCoords (EuclideanSpace.single i (1:ℝ))‖ ≤ 1 := by
  set z : Euclid 6 := EuclideanSpace.single i (1:ℝ) with hz
  have unit : ∑ k : Fin (3 + 3), z k ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq z
    rw [hz, PiLp.norm_single, norm_one, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h.symm
  rw [Fin.sum_univ_add] at unit
  refine max_le ((norm_tagX z).trans_le ?_) ((norm_tagY z).trans_le ?_) <;>
    refine Real.sqrt_le_one.mpr ?_
  · exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq unit
  · exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq unit

variable {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2} {a C r : ℝ} {last K : ℕ}
  {F : Phys × Phys → C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)}

/-- The masked potentials of the steps are smooth families with one bound. -/
theorem regular_family (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F)
    (hC : 0 ≤ C) (hδ : 0 < δ) (sub : ∀ z ∈ tagBall r r, jointTagCoords z ∈ ball 0 a) {i : ℕ}
    (hi : i ≤ last) :
    SmoothFamily (tagBall r r) K C fun b z =>
      (-exteriorMult S (Γ.tagWeightedMask_eq_zero η hη c R r_obs δ hδ (-1) (-1) hi))
        (wordDerivative (fun i => jointTagCoords (EuclideanSpace.single i (1:ℝ))) F b.toList
          (jointTagCoords z)) := by
  refine SmoothFamily.of_contDiffOn (jointTagCoords : Euclid 6 →L[ℝ] Phys × Phys) _ isOpen_ball
    jets.smooth sub fun w hw z hz => ?_
  rw [_root_.neg_apply, norm_neg]
  refine norm_exteriorMult_le _ _ hC fun q => ?_
  have bound := jets.bound w.length hw _ (sub z hz) q
    fun k => jointTagCoords (EuclideanSpace.single (w.get k) (1:ℝ))
  have unit : ∏ k, ‖jointTagCoords (EuclideanSpace.single (w.get k) (1:ℝ))‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => norm_coordinate_le _
  have weight := Γ.tagWeightedMask_mul_weight_le η hη c R r_obs δ i q.val
  have W : 0 ≤ Γ.tagWeight η c R r_obs q.val :=
    mul_nonneg (zero_le_one.trans (Γ.one_le_twoHoleFieldFn η c R _ _ r_obs _))
      (zero_le_one.trans (one_le_twoHoleCountMajorant l _ _ _))
  rw [abs_mul]
  calc _ ≤ |Γ.tagWeightedMask η hη c R r_obs δ (-1) (-1) i q.val| *
        (C * Γ.tagWeight η c R r_obs q.val * 1) :=
        mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_left unit (mul_nonneg hC W)))
          (abs_nonneg _)
    _ = C * (|Γ.tagWeightedMask η hη c R r_obs δ (-1) (-1) i q.val| * Γ.tagWeight η c R r_obs q.val) := by
        ring
    _ ≤ C := mul_le_of_le_one_right hC weight

theorem exteriorMask_eq_zero (hδ : 0 < δ) {m m' : ℕ} (h : m ≤ m') :
    ∀ x ∉ HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ m'),
      twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m) x = 0 :=
  twoHoleMaskRep_eq_zero c R (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two h))

/-- A weighted mask passes through the potential, which takes one factor and leaves the
successor. -/
theorem tagWeightedMask_potential (hδ : 0 < δ) (p q : ℝ) {i m : ℕ} (him : i + 1 ≤ m) (hm : m ≤ last)
    (hi : i ≤ last) (G : C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ))
    (f : ColumnSpace' S nₛ) :
    symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i)
        ((-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) G) f) =
      (-exteriorMult S (Γ.tagWeightedMask_eq_zero η hη c R r_obs δ hδ (-1) (-1) hi)) G
        (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ (p + 1) (q + 1) (i + 1)) f) := by
  have key := symbolMult_exteriorMult (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm)
    (Γ.tagWeightedMask_eq_zero η hη c R r_obs δ hδ (-1) (-1) hi) (g := Γ.tagWeightedMask η hη c R r_obs δ p q i)
    (g' := Γ.tagWeightedMask η hη c R r_obs δ (p + 1) (q + 1) (i + 1)) (fun x _ => ?_) G f
  · rw [_root_.neg_apply, map_neg, key]
    rfl
  · have a := Γ.maskRep_mul_weightedMask η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
      (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs p q δ hδ him x
    have b := Γ.weightedMask_mul η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
      (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (-1) (-1) (p + 1) (q + 1) δ hδ
      (le_refl (i + 1)) x
    rw [neg_add_cancel_comm_assoc, neg_add_cancel_comm_assoc] at b
    exact (mul_comm _ _).trans (a.trans b.symm)

include hη in
/-- At one cell size the potential before the masks is bounded. -/
theorem exists_potential_bound
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F) (hC : 0 ≤ C)
    (hδ : 0 < δ) {m : ℕ} (hm : m ≤ last) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ ball (0 : Phys × Phys) a,
      ‖(-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F z) :
        ColumnSpace' S nₛ →L[ℝ] ColumnSpace' S nₛ)‖ ≤ B := by
  set W := Γ.twoHoleWeightRep η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
    (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs 1 1
  have hB : 0 ≤ C * ‖W‖ := mul_nonneg hC (norm_nonneg _)
  refine ⟨C * ‖W‖, hB, fun z hz => ?_⟩
  rw [norm_neg]
  refine norm_exteriorMult_le _ _ hB fun q => ?_
  have weight : Γ.tagWeight η c R r_obs q.val = W q.val :=
    (congrArg₂ (· * ·) (Real.rpow_one _) (Real.rpow_one _)).symm
  have bound := jets.bound 0 (Nat.zero_le _) z hz q Fin.elim0
  rw [iteratedFDeriv_zero_apply, Fin.prod_univ_zero, mul_one, weight] at bound
  have J := twoHoleMaskRep_le_one (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m) q.val
  rw [abs_mul, abs_of_nonneg (twoHoleMaskRep_nonneg c R _ q.val)]
  refine (mul_le_of_le_one_left (abs_nonneg _) J).trans (bound.trans ?_)
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (W.norm_coe_le_norm q.val)) hC

/-- The potential under each mask is bounded by multiplication under the successor mask. -/
theorem tagLadder_potential (hδ : 0 < δ) (p q : ℝ) {i L j : ℕ} (hj : j < L)
    (deep : i + L + 1 ≤ last) (hi : i + (L - (j + 1)) ≤ last) (z : Euclid 6)
    (f : ColumnSpace' S nₛ) :
    Γ.tagLadder η hη c R r_obs δ p q i L (j + 1)
        ((-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ deep)
          (F (jointTagCoords z))) f) =
      (-exteriorMult S (Γ.tagWeightedMask_eq_zero η hη c R r_obs δ hδ (-1) (-1) hi)) (wordDerivative
        (fun i => jointTagCoords (EuclideanSpace.single i (1:ℝ))) F (0 : Multiset (Fin 6)).toList
          (jointTagCoords z)) (Γ.tagLadder η hη c R r_obs δ p q i L j f) := by
  have zero : wordDerivative (fun i : Fin 6 => jointTagCoords (EuclideanSpace.single i (1:ℝ))) F
      (0 : Multiset (Fin 6)).toList (jointTagCoords z) = F (jointTagCoords z) := by
    rw [Multiset.toList_zero, wordDerivative]
  rw [zero, Γ.tagLadder_succ η hη c R r_obs δ p q i hj]
  exact Γ.tagWeightedMask_potential η hη c R r_obs δ hδ (p + (L - (j + 1) : ℕ)) (q + (L - (j + 1) : ℕ))
    (by omega) deep hi (F (jointTagCoords z)) f

theorem potential_continuous
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F) (hδ : 0 < δ)
    {m : ℕ} (hm : m ≤ last) (sub : ∀ z ∈ tagBall r r, jointTagCoords z ∈ ball 0 a) :
    ContinuousOn (fun z : Euclid 6 =>
      (-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ hm) (F (jointTagCoords z)) :
        ColumnSpace' S nₛ →L[ℝ] ColumnSpace' S nₛ)) (tagBall r r) :=
  ((exteriorMult S _).continuous.comp_continuousOn (jets.smooth.continuousOn.comp
    jointTagCoords.continuous.continuousOn sub)).neg

end Weights

section System

attribute [local instance] InnerProductSpace.complexToReal

variable {η : NeutralSmear} {ρ : ℝ} {hη : GreenSmear ρ η.profile} {c R : Phys}
  {r_obs δ a b C C' r c₁ : ℝ} {K last : ℕ} {hN : M.q * l ^ 3 = (M.q * l ^ 3 - 2) + 2}
  {gr : GreenLocalRepresentative (Λ.supercell l hl) Γ.cell.green}
  (Q : Γ.NormingExteriorForm (n := M.q * l ^ 3 - 2) hN gr (reducePosition (Λ.supercell l hl) c)
    (reducePosition (Λ.supercell l hl) R) (((8 * δ) / (2:ℝ) ^ last) / (l:ℝ)) C')
  {F : Phys × Phys → C(HoleExterior M l hl c R ((8 * δ) / (2:ℝ) ^ last), ℝ)}

/-- The weighted mask as a step to its successor. -/
def tagStep (hδ : 0 < δ) (hc₁ : 1 ≤ c₁) (p q : ℝ) {i m : ℕ} (him : i + 1 ≤ m)
    (first : ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs p q δ i).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + 1) (q + 1) (i + 1) x) ^ 2) :
    MaskStep (realEvaluation Q)
      (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ m)))
      (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ p q i))
      (symbolMult S (Γ.tagWeightedMask η hη c R r_obs δ (p + 1) (q + 1) (i + 1))) c₁ :=
  Γ.weightedMaskStep η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
    (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs p q δ Q hδ him hc₁ first

/-- The weighted masks of a chain are steps. -/
def ladderStep (hδ : 0 < δ) (hc₁ : 1 ≤ c₁) (p q : ℝ) {i L j : ℕ} (hj : j < L)
    (first : ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (p + (L - (j + 1) : ℕ))
          (q + (L - (j + 1) : ℕ)) δ (i + (L - (j + 1)))).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + (L - (j + 1) : ℕ) + 1)
          (q + (L - (j + 1) : ℕ) + 1) (i + (L - (j + 1)) + 1) x) ^ 2) :
    MaskStep (realEvaluation Q)
      (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + L + 1))))
      (Γ.tagLadder η hη c R r_obs δ p q i L (j + 1)) (Γ.tagLadder η hη c R r_obs δ p
          q i L j) c₁ := by
  rw [Γ.tagLadder_succ η hη c R r_obs δ p q i hj]
  exact Γ.tagStep Q hδ hc₁ _ _ (by omega) first

/-- The hypotheses on the masks and on the potential hold for the column at one cell
size. -/
def tagIncrementSystem (hδ : 0 < δ) (hC : 0 ≤ C) (hc₁ : 1 ≤ c₁)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F) (p q : ℝ)
    {i L : ℕ} (deep : i + L + 1 ≤ last)
    (first : ∀ j < L, ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (p + (L - (j + 1) : ℕ))
          (q + (L - (j + 1) : ℕ)) δ (i + (L - (j + 1)))).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + (L - (j + 1) : ℕ) + 1)
          (q + (L - (j + 1) : ℕ) + 1) (i + (L - (j + 1)) + 1) x) ^ 2)
    (near : ∀ z ∈ tagBall r r, jointTagCoords z ∈ ball 0 a) {κ ζ Z B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ z ∈ ball (0 : Phys × Phys) a,
      ‖(-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ deep) (F z) :
        ColumnSpace' S nₛ →L[ℝ] ColumnSpace' S nₛ)‖ ≤ B)
    {w : energyGraph 6 (realEvaluation Q)}
    (equation : ColumnEquation (realEvaluation Q)
      (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + L + 1))))
      (tagBall r r) κ ζ (fun z => (Z / ‖tagX z‖) • energyValue (realEvaluation Q) w z +
        (-exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ deep) (F (jointTagCoords z)))
          (energyValue (realEvaluation Q) w z)) w) :
    TwoTagSystem (realEvaluation Q)
      (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + L + 1))))
      (Γ.tagLadder η hη c R r_obs δ p q i L) L K r r c₁ C κ ζ Z w where
  regularField z := -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ deep)
    (F (jointTagCoords z))
  regularFamily j b z := (-exteriorMult S (Γ.tagWeightedMask_eq_zero η hη c R r_obs δ hδ (-1) (-1)
    (show i + (L - (j + 1)) ≤ last by omega))) (wordDerivative
      (fun i => jointTagCoords (EuclideanSpace.single i (1:ℝ))) F b.toList (jointTagCoords z))
  size := B
  size_nonneg := hB
  injective := Γ.realEvaluation_injective Q
  contractive f := (Q.evaluation.le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg _) Q.contractive)
  mask j hj := Γ.ladderStep Q hδ hc₁ p q hj (first j hj)
  regular j _ := Γ.regular_family η hη c R r_obs δ jets hC hδ near (by omega)
  regular_mask j hj z _ f := Γ.tagLadder_potential η hη c R r_obs δ hδ p q hj deep (by omega) z f
  regular_cont := Γ.potential_continuous η c R r_obs δ jets hδ deep near
  regular_bound z hz := bound _ (near z hz)
  equation := equation

/-- **The gauged column of a ground ensemble is a two-tag system.** Its regular potential is minus
the change of the potential of the two tags, on the exterior of the holes. -/
theorem exists_tagIncrementSystem (hn : 2 ≤ M.q * l ^ 3) (hδ : 0 < δ) (hC : 0 ≤ C) (hc₁ : 1 ≤ c₁)
    (jets : IncrementJets Γ hN gr η c R r_obs ((8 * δ) / (2:ℝ) ^ last) a C K F)
    (mat : JointPotentialMatrix Q b) (p q : ℝ) {i L : ℕ} (depth : i + L + 2 ≤ last)
    (first : ∀ j < L, ∀ x : SectorConfig (M.q * l ^ 3 - 2),
      (∑ s, ∑ k, ((Γ.twoHoleWeightedMaskFirst η hη c R (twoHoleSiteCharge M l hl (reducePosition S c))
        (twoHoleSiteCharge M l hl (reducePosition S R)) r_obs (p + (L - (j + 1) : ℕ))
          (q + (L - (j + 1) : ℕ)) δ (i + (L - (j + 1)))).d s k x) ^ 2) ≤
        c₁ ^ 2 * (Γ.tagWeightedMask η hη c R r_obs δ (p + (L - (j + 1) : ℕ) + 1)
          (q + (L - (j + 1) : ℕ) + 1) (i + (L - (j + 1)) + 1) x) ^ 2)
    (cut : FieldTagCutoffs (Λ.supercell l hl))
    (ix : ∀ x, x + c ∈ tsupport cut.χ → x ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    (iy : ∀ y, y + R ∈ tsupport cut.η → y ∈ ball 0 (greenInjectivityRadius (Λ.supercell l hl)))
    (near : ∀ z ∈ tagBall r r, jointTagCoords z ∈ ball 0 a ∧ ‖jointTagCoords z‖ ≤ b)
    (plateau : ∀ z ∈ tagBall r r, (cut.χ =ᶠ[𝓝 ((jointTagCoords z).1 + c)] fun _ => 1) ∧
      (cut.η =ᶠ[𝓝 ((jointTagCoords z).2 + R)] fun _ => 1)) :
    ∃ w : energyGraph 6 (realEvaluation Q),
      (∀ᵐ z ∂(volume : Measure (Euclid 6)), z ∈ tagBall r r → energyValue (realEvaluation Q) w z =
        symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ last))
          (Γ.twoHoleGaugedColumn hn c R (twoHoleSiteCharge M l hl (reducePosition S R))
            (jointTagCoords z))) ∧
      ∃ sys : TwoTagSystem (realEvaluation Q)
        (symbolMult S (twoHoleMaskRep (M := M) (hl := hl) c R ((8 * δ) / (2:ℝ) ^ (i + L + 1))))
        (Γ.tagLadder η hη c R r_obs δ p q i L) L K r r c₁ C
        (C' + twoHoleSiteCharge M l hl (reducePosition S R) ^ 2 / 2)
        (twoHoleSiteCharge M l hl (reducePosition S R)) (twoHoleSiteCharge M l hl (reducePosition S c)) w,
        ∀ z, sys.regularField z = -exteriorMult S (exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ
          (show i + L + 1 ≤ last by omega)) (F (jointTagCoords z)) := by
  have deep : i + L + 1 ≤ last := by omega
  have hJ := exteriorMask_eq_zero (M := M) (hl := hl) c R δ hδ deep
  have inside (z) (hz : z ∈ tagBall r r) := (near z hz).1
  have solution := Γ.weak_equation Q hJ F hn hδ cut ix iy depth mat
    (fun z hz => (near z hz).2) plateau (fun z hz => jets.value _ (inside z hz)) rfl
  refine (Γ.exists_potential_bound η hη c R r_obs δ jets hC hδ deep).elim fun B size =>
    solution.elim fun w sol => ⟨w, ?_, Γ.tagIncrementSystem Q hδ hC hc₁ jets p q deep first inside
      size.1 size.2 ?_, fun _ => rfl⟩
  · exact sol.1.mono fun z h hz => (h hz).trans (Γ.depthMask_eq c R δ last _)
  · exact ColumnEquation.of_integral size.1
      (Γ.potential_continuous η c R r_obs δ jets hδ deep inside)
      (fun z hz => size.2 _ (inside z hz)) sol.2

end System

end ThermalCrystals.Ground.GroundCell
